import Proofs.M4.SourceClauseArrivalParse

/-! Sum the widths of exactly the buffers in hand, on the stack and
in bodies. Allocating a body transfers two handles. Scheduling a callback
transfers one handle. Neither transition increases the sum. -/

namespace RustM4.Configured.SourceClauseArrival.Buffers

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open SourceAdmission.SourceBranches.Expansion.ParserJobs
open SourceOwnedList (fields stored buffers Owned Spare Fresh Rests State Outputs Based encloses
  Ready plain done refused then_known then_skip then_scope then_drop)
open ParserRoom.Meter (width reserve)

variable {u : Nat} {a b : raw.Tree} {s : parser.Stack} {hs ks js : List raw.Bundle}
  {xs : List Action} {i : raw.Body} {k : raw.Bundle} {p : Parser}
  {β : Type} {P : β → Prop} {x : Action}

def ids (a : raw.Tree) (hs : List raw.Bundle) (xs : List Action) :=
  (hs ++ buffers xs ++ stored a).map (·.val)

def bill (a : raw.Tree) (hs : List raw.Bundle) (xs : List Action) :=
  reserve a (ids a hs xs)

structure Held (u : Nat) (a : raw.Tree) (s : parser.Stack) (hs : List raw.Bundle)
    (xs : List Action) : Prop where
  frames : Machine.Pending s xs
  owned : Owned a hs xs
  limit : bill a hs xs ≤ u

abbrev Leaves (u : Nat) {β : Type} [State β] (hs : List raw.Bundle) (m : Result β) : Prop :=
  Returns (fun r => ∃ ys, Held u (State.tree r) (State.stack r) hs ys) m

abbrev Stays (u : Nat) {β : Type} [State β] (m : Result β) (a : raw.Tree) (s : parser.Stack) : Prop :=
  ∀ ⦃hs xs⦄, Held u a s hs xs → Leaves u hs m

structure Edit (a b : raw.Tree) : Prop extends SourceOwnedList.Edit a b where
  rows : b.bundles = a.bundles

theorem Edit.refl (a) : Edit a a := ⟨.refl _,rfl⟩
theorem Edit.trans {c} (ab : Edit a b) (bc : Edit b c) : Edit a c :=
  ⟨ab.toEdit.trans bc.toEdit,bc.rows.trans ab.rows⟩

theorem Held.edit (h : Held u a s ks xs) (step : Edit a b) : Held u b s ks xs := by
  refine ⟨h.frames,h.owned.edit step.toEdit,?_⟩
  have keep : stored b = stored a := congrArg List.flatten step.bodies
  have eq : width b = width a := by funext i; simp only [width,step.rows]
  simpa only [bill,ids,reserve,eq,keep] using h.limit

theorem Held.groups (h : Held u a s ks xs) {v} : Held u {a with groups := v} s ks xs :=
  h.edit ⟨⟨rfl,le_rfl,(SourceOwnedList.Edit.refl a).nodes⟩,rfl⟩

theorem drop : bill a (k :: ks) xs = width a k.val + bill a ks xs := rfl

theorem Held.spend (h : Held u a s (k :: ks) xs) : Held u a s ks xs ∧ Spare a ks xs k :=
  ⟨⟨h.frames,h.owned.spend.1,(Nat.le_add_left _ _).trans (drop ▸ h.limit)⟩,h.owned.spend.2⟩

theorem unique (own : Owned a ks xs) : (ids a ks xs).Nodup :=
  own.once.map (fun _ _ h => UScalar.eq_of_val_eq h)

theorem held_first (x : Action) :
    bill a ks (x :: xs) = bill a ((buffer x).toList ++ ks) xs :=
  (((prior% SourceOwnedListState SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList.held_first)
    x xs (stored a) ks).map (fun i : raw.Bundle => i.val) |>.map (width a)).sum_eq

theorem Held.bundle (h : Held u a s ks xs) (make : raw.Tree.bundle a = .ok (k,b)) :
    Held u b s (k :: ks) xs := by
  refine ⟨h.frames,h.owned.bundle make,?_⟩
  rw [raw.Tree.bundle] at make
  obtain ⟨v,push,make⟩ := returned make
  cases Result.ok_injective make
  have same : reserve {a with bundles := v} (ids a ks xs) = reserve a (ids a ks xs) := by
    apply ParserRoom.Meter.widths
    intro i mem
    obtain ⟨j,hit,rfl⟩ := List.mem_map.mp mem
    change v.val[j.val]? = _
    rw [Host.pushedAny push,List.getElem?_append_left (h.owned.known _ hit)]
  rw [drop]
  change width {a with bundles := v} (alloc.vec.Vec.len a.bundles).val +
    reserve {a with bundles := v} (ids a ks xs) ≤ _
  rw [same]
  simpa [width,bill,Host.pushedAny push] using h.limit

theorem then_bundle {f : raw.Bundle → raw.Tree → Result β} (h : Held u a s ks xs)
    (tail : ∀ k t, Held u t s (k :: ks) xs → Returns P (f k t)) :
    Returns P (Aeneas.Std.bind (raw.Tree.bundle a) (Aeneas.Std.uncurry f)) :=
  then_known (Q := fun r => Held u r.2 s (r.1 :: ks) xs)
    (fun _ step => h.bundle step) fun ⟨k,t⟩ next => tail k t next

theorem then_body {block} {f : raw.Body → raw.Tree → Result β} (h : Held u a s (k :: ks) xs)
    (tail : ∀ i t, Held u t s ks xs → Fresh t xs i → Returns P (f i t)) :
    Returns P (Aeneas.Std.bind (raw.Tree.body a k block) (Aeneas.Std.uncurry f)) := by
  refine then_known (Q := fun r => Held u r.2 s ks xs ∧ Fresh r.2 xs r.1) ?_
    fun ⟨i,t⟩ next => tail i t next.1 next.2
  rintro ⟨i,b⟩ step
  refine ⟨⟨h.frames,(h.owned.body step).1,?_⟩,(h.owned.body step).2⟩
  rw [raw.Tree.body] at step
  obtain ⟨⟨new,t⟩,make,step⟩ := returned step
  have mid := h.bundle make
  obtain ⟨v,push,step⟩ := returned step
  cases Result.ok_injective step
  rw [raw.Tree.bundle] at make
  obtain ⟨w,_,make⟩ := returned make
  cases Result.ok_injective make
  refine le_trans (le_of_eq ?_) mid.limit
  apply List.Perm.sum_eq
  apply List.Perm.map
  apply List.Perm.map
  simp only [stored,Host.pushedAny push,List.flatMap_append,List.flatMap_singleton,
    fields,←List.append_assoc]
  exact List.perm_append_comm

theorem push (h : Held u a s ks xs) (take : ks = (buffer x).toList ++ js)
    (plain : encloses x = none) (rests : Rests a x xs) :
    Returns (fun v => Held u a v js (x :: xs)) (parser.Stack.push s x) := by
  subst take
  exact fun _ call => ⟨ParserRoom.Targets.pushed h.frames call,h.owned.schedule plain rests,
    (held_first x).symm ▸ h.limit⟩

theorem enclose {what pos} (h : Held u p.tree p.stack ks xs) (new : Fresh p.tree xs i) :
    Returns (fun q => Held u q.tree q.stack ks (.Expr (.Body what i pos) :: xs))
      (Parser.expression p (.Body what i pos)) := by
  unfold Parser.expression
  refine then_known (Q := fun v => Held u p.tree v ks (.Expr (.Body what i pos) :: xs)) ?_
    fun _ next => done next
  exact fun _ call => ⟨ParserRoom.Targets.pushed h.frames call,h.owned.enclose new,h.limit⟩

end RustM4.Configured.SourceClauseArrival.Buffers
