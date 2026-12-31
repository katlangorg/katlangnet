import Proofs.M4.SourceBundlePlace

/-! An open list appends each row to one bundle. The job directly below
the list owns that bundle: either a callback that will consume the rows,
or a scope that stores them as its output. This invariant follows a
bundle from its allocation. The running step holds it, one suspended job
holds it, or one body stores it. A bundle becomes an operand only after
the last job that could write to it is gone. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b : raw.Tree} {hs : List raw.Bundle} {xs : List Action} {x : Action}
  {k out : raw.Bundle} {i : raw.Body}

/-! ## Owners -/

/-- The two bundles that a body stores. -/
def fields (s : raw.Scope) : List raw.Bundle := [s.opens,s.output]

/-- The bundles of all bodies, oldest body first. -/
def stored (a : raw.Tree) : List raw.Bundle := a.bodies.val.flatMap fields

/-- The bundles of the suspended callbacks, newest frame first. -/
def buffers (xs : List Action) : List raw.Bundle := xs.filterMap buffer

/-- The body whose closing delimiter a job awaits. -/
def encloses : Action → Option raw.Body
  | .Expr (.Body _ i _) => some i
  | _ => none

/-- The bodies that are still being written. The root comes last. -/
def unfinished (xs : List Action) : List raw.Body := xs.filterMap encloses ++ [0#usize]

/-- The bundle holds the output rows of the body. -/
def Outputs (a : raw.Tree) (i : raw.Body) (out : raw.Bundle) : Prop :=
  ∃ s, a.bodies.val[i.val]? = some s ∧ s.output = out

/-- The job that accounts for the rows of an open list. -/
def Owner (a : raw.Tree) (out : raw.Bundle) (x : Action) : Prop :=
  buffer x = some out ∨ ∃ st, x = .Body (.Scope st) ∧ Outputs a st.body out

/-- The body is the root, or the next job closes it. -/
def Based (i : raw.Body) (xs : List Action) : Prop :=
  (xs = [] ∧ i = 0#usize) ∨ ∃ what pos ys, xs = .Expr (.Body what i pos) :: ys

/-- What a job needs directly below it. -/
def Rests (a : raw.Tree) : Action → List Action → Prop
  | .Expr (.List out _), xs => ∃ y ys, xs = y :: ys ∧ Owner a out y
  | .Expr (.More out _), xs => ∃ y ys, xs = y :: ys ∧ Owner a out y
  | .Body (.Scope st), xs => Based st.body xs
  | .Body (.Target o), xs => ∃ st ys, xs = .Body (.Scope st) :: ys ∧ st.body = o.scope.body
  | .Body (.More o), xs => ∃ st ys, xs = .Body (.Scope st) :: ys ∧ st.body = o.scope.body
  | _, _ => True

/-- Every suspended job has what it needs directly below it. -/
def Stacked (a : raw.Tree) : List Action → Prop
  | [] => True
  | x :: xs => Rests a x xs ∧ Stacked a xs

/-- Nothing that can still append a row refers to the bundle. -/
structure Spare (a : raw.Tree) (hs : List raw.Bundle) (xs : List Action) (k : raw.Bundle) :
    Prop where
  known : k.val < a.bundles.val.length
  idle : k ∉ hs ++ buffers xs
  opens : ∀ s ∈ a.bodies.val, s.opens ≠ k
  output : ∀ i ∈ unfinished xs, ¬Outputs a i k

/-- The running step holds the bundles `hs`, and the jobs `xs` are suspended. -/
structure Owned (a : raw.Tree) (hs : List raw.Bundle) (xs : List Action) : Prop where
  once : (hs ++ buffers xs ++ stored a).Nodup
  known : ∀ k ∈ hs ++ buffers xs ++ stored a, k.val < a.bundles.val.length
  apart : (unfinished xs).Nodup
  inside : ∀ i ∈ unfinished xs, i.val < a.bodies.val.length
  spare : ∀ e ∈ a.nodes.val, ∀ k, operand e.form = some k → Spare a hs xs k
  stacked : Stacked a xs

/-- A new body that no job encloses yet. No expression uses its output. -/
structure Fresh (a : raw.Tree) (xs : List Action) (i : raw.Body) : Prop where
  apart : i ∉ unfinished xs
  inside : i.val < a.bodies.val.length
  unused : ∀ e ∈ a.nodes.val, ∀ k, operand e.form = some k → ¬Outputs a i k

/-! ## Bodies -/

theorem unique (h : (stored a).Nodup) {m n : Nat} {s t : raw.Scope}
    (left : a.bodies.val[m]? = some s) (right : a.bodies.val[n]? = some t)
    (mem : k ∈ fields s) (use : k ∈ fields t) : m = n := by
  obtain ⟨lo,rfl⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp right
  have pairs := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp h).2
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · exact pairs m n lo hi lt mem use
  exact pairs n m hi lo lt use mem

theorem distinct (h : (stored a).Nodup) {s : raw.Scope} (mem : s ∈ a.bodies.val) :
    s.opens ≠ s.output := by
  have pair := (List.nodup_flatMap.mp h).1 s mem
  simpa [fields] using pair

theorem Outputs.stored (h : Outputs a i k) : k ∈ stored a := by
  obtain ⟨s,get,rfl⟩ := h
  exact List.mem_flatMap.mpr ⟨s,List.mem_of_getElem? get,by simp [fields]⟩

private theorem outputs_iff :
    Outputs a i k ↔ ∃ j, (a.bodies.val.map fields)[i.val]? = some [j,k] := by
  simp only [Outputs,List.getElem?_map,Option.map_eq_some_iff,fields]
  constructor
  · rintro ⟨s,get,rfl⟩
    exact ⟨_,s,get,rfl⟩
  rintro ⟨_,s,get,eq⟩
  simp only [List.cons.injEq] at eq
  exact ⟨s,get,eq.2.1⟩

/-! ## Moves -/

private theorem Rests.grow (keep : ∀ i k, Outputs a i k → Outputs b i k) (h : Rests a x xs) :
    Rests b x xs := by
  have owner {out y} (own : Owner a out y) : Owner b out y :=
    own.imp_right fun ⟨st,eq,out⟩ => ⟨st,eq,keep _ _ out⟩
  cases x with
  | Expr e =>
    cases e <;> first
      | trivial
      | (obtain ⟨y,ys,eq,own⟩ := h; exact ⟨y,ys,eq,owner own⟩)
  | Body d => cases d <;> exact h
  | _ => trivial

private theorem Stacked.grow (keep : ∀ i k, Outputs a i k → Outputs b i k) (h : Stacked a xs) :
    Stacked b xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h.1.grow keep,ih h.2⟩

/-- Body bundles stay in place, and no operand is new. -/
structure Edit (a b : raw.Tree) : Prop where
  bodies : b.bodies.val.map fields = a.bodies.val.map fields
  bundles : a.bundles.val.length ≤ b.bundles.val.length
  nodes : ∀ e ∈ b.nodes.val, ∀ k, operand e.form = some k →
    ∃ o ∈ a.nodes.val, operand o.form = some k

theorem Edit.refl (a) : Edit a a := ⟨rfl,le_rfl,fun e mem _ use => ⟨e,mem,use⟩⟩

private theorem Edit.outputs (step : Edit a b) : Outputs b i k ↔ Outputs a i k := by
  rw [outputs_iff,outputs_iff,step.bodies]

theorem Rests.edit (h : Rests a x xs) (step : Edit a b) : Rests b x xs :=
  h.grow fun _ _ => step.outputs.mpr

theorem Edit.trans {c : raw.Tree} (f : Edit a b) (g : Edit b c) : Edit a c := by
  refine ⟨g.bodies.trans f.bodies,f.bundles.trans g.bundles,fun e mem k use => ?_⟩
  obtain ⟨o,old,same⟩ := g.nodes e mem k use
  exact f.nodes o old k same

private theorem Spare.weaken {ks : List raw.Bundle} {ys : List Action} (h : Spare a hs xs k)
    (idle : ks ++ buffers ys ⊆ hs ++ buffers xs) (open' : unfinished ys ⊆ unfinished xs) :
    Spare a ks ys k :=
  ⟨h.known,fun mem => h.idle (idle mem),h.opens,fun i mem => h.output i (open' mem)⟩

/-- Every operand of the new tree is spent. The bodies keep their bundles. -/
theorem Owned.change (h : Owned a hs xs)
    (bodies : b.bodies.val.map fields = a.bodies.val.map fields)
    (bundles : a.bundles.val.length ≤ b.bundles.val.length)
    (nodes : ∀ e ∈ b.nodes.val, ∀ k, operand e.form = some k → Spare a hs xs k) :
    Owned b hs xs := by
  have rows : stored b = stored a := congrArg List.flatten bodies
  have outs {i k} : Outputs b i k ↔ Outputs a i k := by rw [outputs_iff,outputs_iff,bodies]
  have size : b.bodies.val.length = a.bodies.val.length := by
    simpa using congrArg List.length bodies
  refine ⟨rows ▸ h.once,fun k mem => (h.known k (rows ▸ mem)).trans_le bundles,h.apart,
    fun i mem => size ▸ h.inside i mem,fun e mem k use => ?_,h.stacked.grow fun _ _ => outs.mpr⟩
  obtain ⟨known,idle,opens,output⟩ := nodes e mem k use
  refine ⟨known.trans_le bundles,idle,fun s hit => ?_,fun i low out => output i low (outs.mp out)⟩
  have old := List.mem_map_of_mem (f := fields) hit
  rw [bodies] at old
  obtain ⟨t,here,eq⟩ := List.mem_map.mp old
  simp only [fields,List.cons.injEq] at eq
  exact eq.1 ▸ opens t here

theorem Owned.edit (h : Owned a hs xs) (step : Edit a b) : Owned b hs xs := by
  refine h.change step.bodies step.bundles fun e mem k use => ?_
  obtain ⟨o,old,same⟩ := step.nodes e mem k use
  exact h.spare o old k same

/-- The caller gives up a bundle for good. -/
theorem Owned.spend (h : Owned a (k :: hs) xs) : Owned a hs xs ∧ Spare a hs xs k := by
  have once := List.nodup_cons.mp h.once
  have free (mem : k ∈ stored a) : False := once.1 (List.mem_append_right _ mem)
  refine ⟨⟨once.2,fun j mem => h.known j (.tail _ mem),h.apart,h.inside,fun e mem j use => ?_,
    h.stacked⟩,h.known k (.head _),fun mem => once.1 (List.mem_append_left _ mem),?_,
    fun _ _ out => free out.stored⟩
  · exact (h.spare e mem j use).weaken (List.subset_cons_self _ _) (List.Subset.refl _)
  rintro s mem rfl
  exact free (List.mem_flatMap.mpr ⟨s,mem,.head _⟩)

/-- Allocation puts a new bundle in the caller's hands. -/
theorem Owned.bundle (h : Owned a hs xs) (call : raw.Tree.bundle a = .ok (k,b)) :
    Owned b (k :: hs) xs := by
  rw [raw.Tree.bundle] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  have size : v.val.length = a.bundles.val.length + 1 := by simp [Host.pushedAny push]
  have fresh {j : raw.Bundle} (low : j.val < a.bundles.val.length) :
      j ≠ alloc.vec.Vec.len a.bundles := by
    rintro rfl
    simp at low
  have known {j : raw.Bundle} (low : j.val < a.bundles.val.length) : j.val < v.val.length := by
    omega
  refine ⟨List.nodup_cons.mpr ⟨fun mem => fresh (h.known _ mem) rfl,h.once⟩,?_,h.apart,h.inside,
    fun e mem j use => ?_,Stacked.grow (a := a) (fun _ _ out => out) h.stacked⟩
  · refine List.forall_mem_cons.mpr ⟨?_,fun j mem => known (h.known j mem)⟩
    simp [size]
  obtain ⟨low,idle,opens,output⟩ := h.spare e mem j use
  exact ⟨known low,fun mem => (List.mem_cons.mp mem).elim (fresh low) idle,opens,output⟩

private theorem Owned.install {new : raw.Bundle} {s : raw.Scope}
    (h : Owned a (new :: out :: hs) xs) (bodies : b.bodies.val = a.bodies.val ++ [s])
    (own : s.opens = new ∧ s.output = out) (nodes : b.nodes = a.nodes)
    (bundles : b.bundles = a.bundles) (pos : i.val = a.bodies.val.length) :
    Owned b hs xs ∧ Fresh b xs i := by
  obtain ⟨rfl,rfl⟩ := own
  have rows : stored b = stored a ++ [s.opens,s.output] := by
    rw [stored,bodies,List.flatMap_append,List.flatMap_singleton]
    rfl
  have perm : (hs ++ buffers xs ++ stored b).Perm
      (s.opens :: s.output :: hs ++ buffers xs ++ stored a) := by
    rw [rows,←List.append_assoc]
    exact List.perm_append_comm
  have old {j : raw.Body} {l} (low : j.val < a.bodies.val.length) (out : Outputs b j l) :
      Outputs a j l := by
    rwa [Outputs,bodies,List.getElem?_append_left low] at out
  have free {e} (mem : e ∈ b.nodes.val) {j} (use : operand e.form = some j) :
      Spare a (s.opens :: s.output :: hs) xs j := h.spare e (nodes ▸ mem) j use
  have size : b.bodies.val.length = a.bodies.val.length + 1 := by simp [bodies]
  refine ⟨⟨perm.nodup_iff.mpr h.once,fun j mem => bundles ▸ h.known j (perm.subset mem),h.apart,
    fun j mem => by have := h.inside j mem; omega,fun e mem j use => ?_,h.stacked.grow ?_⟩,
    fun mem => ?_,by omega,fun e mem j use out => ?_⟩
  · obtain ⟨known,idle,opens,output⟩ := free mem use
    refine ⟨bundles ▸ known,fun hit => idle (.tail _ (.tail _ hit)),fun t hit => ?_,
      fun l low out => output l low (old (h.inside l low) out)⟩
    rw [bodies] at hit
    rcases List.mem_append.mp hit with before | last
    · exact opens t before
    cases List.mem_singleton.mp last
    rintro rfl
    exact idle (.head _)
  · rintro j l ⟨t,get,eq⟩
    refine ⟨t,?_,eq⟩
    rwa [bodies,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose]
  · have := h.inside i mem
    omega
  obtain ⟨t,get,rfl⟩ := out
  rw [bodies,pos,List.getElem?_concat_length] at get
  cases get
  exact (free mem use).idle (.tail _ (.head _))

/-- A new body takes its output rows from the caller. -/
theorem Owned.body {braced : Bool} (h : Owned a (out :: hs) xs)
    (call : raw.Tree.body a out braced = .ok (i,b)) : Owned b hs xs ∧ Fresh b xs i := by
  rw [raw.Tree.body] at call
  obtain ⟨⟨new,t⟩,make,call⟩ := returned call
  have next := h.bundle make
  rw [raw.Tree.bundle] at make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  exact next.install (Host.pushedAny push) ⟨rfl,rfl⟩ rfl rfl (by simp)

/-! ## Frames -/

private theorem held_first (x : Action) (xs : List Action) (zs hs : List raw.Bundle) :
    (hs ++ buffers (x :: xs) ++ zs).Perm ((buffer x).toList ++ hs ++ buffers xs ++ zs) := by
  cases eq : buffer x with
  | none => simp [buffers,List.filterMap_cons_none eq]
  | some k => simp [buffers,List.filterMap_cons_some eq]

/-- Taking a job off the stack puts its bundle in the caller's hands. -/
theorem Owned.next (h : Owned a hs (x :: xs)) :
    Rests a x xs ∧ Owned a ((buffer x).toList ++ hs) xs := by
  have perm := held_first x xs (stored a) hs
  have low : (unfinished xs).Sublist (unfinished (x :: xs)) :=
    ((List.sublist_cons_self x xs).filterMap encloses).append_right _
  refine ⟨h.stacked.1,perm.nodup_iff.mp h.once,fun k mem => h.known k (perm.symm.subset mem),
    h.apart.sublist low,fun i mem => h.inside i (low.subset mem),
    fun e mem k use => (h.spare e mem k use).weaken ?_ low.subset,
    h.stacked.2⟩
  have same := (held_first x xs [] hs).symm.subset
  simpa using same

/-- A job takes over the bundle that it waits for. -/
theorem Owned.schedule (h : Owned a ((buffer x).toList ++ hs) xs) (plain : encloses x = none)
    (rests : Rests a x xs) : Owned a hs (x :: xs) := by
  have perm := held_first x xs (stored a) hs
  have same : unfinished (x :: xs) = unfinished xs := by
    simp [unfinished,List.filterMap_cons_none plain]
  refine ⟨perm.nodup_iff.mpr h.once,fun k mem => h.known k (perm.subset mem),same ▸ h.apart,
    fun i mem => h.inside i (same ▸ mem),
    fun e mem k use => (h.spare e mem k use).weaken ?_ (same ▸ List.Subset.refl _),
    rests,h.stacked⟩
  have same := (held_first x xs [] hs).subset
  simpa using same

/-- The closing job of a new body goes below everything written in it. -/
theorem Owned.enclose {what pos} (h : Owned a hs xs) (new : Fresh a xs i) :
    Owned a hs (.Expr (.Body what i pos) :: xs) := by
  have more : unfinished (.Expr (.Body what i pos) :: xs) = i :: unfinished xs := rfl
  refine ⟨h.once,h.known,more ▸ List.nodup_cons.mpr ⟨new.apart,h.apart⟩,
    more ▸ List.forall_mem_cons.mpr ⟨new.inside,h.inside⟩,fun e mem k use => ?_,trivial,h.stacked⟩
  obtain ⟨known,idle,opens,output⟩ := h.spare e mem k use
  exact ⟨known,idle,opens,more ▸ List.forall_mem_cons.mpr ⟨new.unused e mem k use,output⟩⟩

/-- Nothing writes to the output of a body once its closing job is off the stack. -/
theorem Owned.closed {what pos} (h : Owned a hs (.Expr (.Body what i pos) :: xs))
    (out : Outputs a i k) : Spare a hs xs k := by
  have tail := h.next.2
  have once := List.nodup_append'.mp tail.once
  have apart := List.nodup_cons.mp h.apart
  refine ⟨h.known k (List.mem_append_right _ out.stored),
    fun mem => once.2.2 mem out.stored,?_,?_⟩
  · rintro s mem rfl
    obtain ⟨t,get,eq⟩ := out
    obtain ⟨n,low⟩ := List.mem_iff_getElem?.mp mem
    cases unique once.2.1 low get (.head _) (by simp [fields,eq])
    cases low.symm.trans get
    exact distinct once.2.1 mem eq.symm
  rintro j mem ⟨t,get,eq⟩
  obtain ⟨u,here,same⟩ := out
  have pos := unique once.2.1 get here (k := k) (by simp [fields,eq]) (by simp [fields,same])
  exact apart.1 (UScalar.eq_of_val_eq pos ▸ mem)

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList
