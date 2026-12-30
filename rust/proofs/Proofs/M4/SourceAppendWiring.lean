import Proofs.M4.PatternSlotReached
import Proofs.M4.WiringOwners

/-! Appending a document preserves structural addresses even when earlier
bodies have already been tagged or marked pending by the loader. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM2 Lowering ParserRoom Configured.Absent

namespace SourceAppendWiring

-- Both tables retain their prefix and allocate one slot per raw entry.
-- Split by physical index so repeated values need no uniqueness argument.
private theorem covered {α β : Type} {before after : List α} {items : List β} {ok : α → Prop}
    (size : after.length = before.length + items.length) (kept : Keeps before after)
    (earlier : ∀ a ∈ before, ok a)
    (fresh : ∀ (i : Nat) x, items[i]? = some x → ∃ a, after[before.length+i]? = some a ∧ ok a) :
    ∀ a ∈ after, ok a := by
  intro a seen
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp seen
  by_cases old : i < before.length
  · have same := kept i _ (List.getElem?_eq_getElem old)
    cases Option.some.inj (get.symm.trans same)
    exact earlier _ (List.getElem_mem old)
  have low := (List.getElem?_eq_some_iff.mp get).choose
  have inside : i - before.length < items.length := by omega
  obtain ⟨_,slot,bound⟩ := fresh _ _ (List.getElem?_eq_getElem inside)
  rw [Nat.add_sub_of_le (Nat.le_of_not_gt old)] at slot
  cases Option.some.inj (get.symm.trans slot)
  exact bound

variable {r : lower.Region} {t : Slice U16} {d : raw.Document} {words : graph.Names}

private theorem patternEdge {entry p q} (pair : Heads.Corresponds r t d words entry p q)
    (valid : PatternSlots.Nested d.tree.patterns.val.length p) :
    Wiring.EdgeAt (r.patterns.val + d.tree.patterns.val.length) q := by
  cases p <;> simp only [Heads.Corresponds] at pair
  case Bind | Hole | Text => obtain ⟨_,_,rfl⟩ := pair; exact trivial
  case Number => obtain ⟨_,_,_,_,_,rfl⟩ := pair; exact trivial
  case Boolean => subst q; exact trivial
  case Sequence i _ | List i _ =>
    obtain ⟨j,eq,rfl⟩ := pair
    change j.val < r.patterns.val + d.tree.patterns.val.length
    rw [eq]
    exact Nat.add_lt_add_left (show i.val < _ from valid) _

private theorem translated {id pos xs ys} (placed : Heads.Placed r t d words id pos xs ys)
    (valid : ∀ p ∈ xs, PatternSlots.Nested d.tree.patterns.val.length p) :
    ∀ q ∈ ys, Wiring.EdgeAt (r.patterns.val + d.tree.patterns.val.length) q := by
  induction placed with
  | nil => simp
  | cons _ pair _ ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    exact List.forall_mem_cons.mpr ⟨patternEdge pair head,ih tail⟩

private theorem signatures {unit g h} (old : Wiring.Nested g) (valid : PatternSlots.Valid d.tree)
    (prior : Existing g h) (data : Rebased (baseOf unit g) t d h) (sizes : Sizes g h d.tree) :
    Wiring.Nested h := by
  refine covered sizes.patterns prior.heads
    (fun xs seen => (old xs seen).later (Nat.le.intro sizes.patterns.symm)) ?_
  intro i xs get
  obtain ⟨_,ys,pos,hit,pair⟩ := data.heads i xs get
  change _ = g.patterns.val.length + i at pos
  rw [pos] at hit
  refine ⟨ys,hit,?_⟩
  rw [sizes.patterns]
  exact translated pair (valid.nested _ (List.mem_of_getElem? get))

end SourceAppendWiring

open SourceAppendWiring

theorem source_append_wiring {unit : graph.Unit} {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} {g h : graph.Graph}
    (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (sound : Wiring.Sound g) (nested : Wiring.Nested g)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    Wiring.Sound h ∧ Wiring.Nested h := by
  obtain ⟨a,prior,data,_,_,_,count,_,same,shells,unused,stay,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have valid := PatternSlots.parsed read
  have placed : Wiring.Placed (baseOf unit g) d.tree a :=
    ⟨(Shells.links read).1,valid.groups,by simp [baseOf,count],by simp [baseOf,sizes.patterns]⟩
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have final := Wiring.Full.owners rest (by simp [enumerated]) pass (List.Subset.refl _) placed
  have bodies := Nat.le.intro count.symm
  have lists := Nat.le.intro sizes.patterns.symm
  have blank := sound.blank.trans_le lists
  refine ⟨final.keeps ⟨blank,?_,?_⟩,final.nested (signatures nested valid prior data sizes)⟩
  · have kept : Keeps g.bodies.val a.bodies.val := fun i _ hit =>
      (stay i (List.getElem?_eq_some_iff.mp hit).choose).trans hit
    refine covered count kept (fun x seen => (sound.bodies x seen).later bodies lists) ?_
    intro i s get
    obtain ⟨_,atSlot,kind,_,arms,params,_⟩ := unused i s get
    obtain ⟨_,atBody,_,_,_,_,parent,_⟩ := shells i s get
    change a.bodies.val[g.bodies.val.length+i]? = some _ at atBody
    cases Option.some.inj (atBody.symm.trans atSlot)
    refine ⟨_,atSlot,parent,?_,?_,?_⟩
    · simp [Wiring.Direct,kind]
    · simpa [params] using blank
    simp [arms]
  rw [same]
  exact fun m seen => (sound.members m seen).trans_le bodies

end RustM4.SourceAdmission
