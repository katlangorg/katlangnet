import Proofs.M4.AssignmentCost

/-! A target vector is reserved while its assignment callback is
pending and stays reserved after the declaration is attached. Pattern
callbacks may write other vectors. The numeric IDs here are raw
pattern-list positions, independent of the bound names. -/

namespace RustM4.ParserRoom.Targets

open Aeneas.Std katlang_kernel RustM3 parser

def binding : raw.Pattern → Prop
  | .Bind _ => True
  | _ => False

def Names (a : raw.Tree) (i : Nat) : Prop :=
  ∃ v, a.patterns.val[i]? = some v ∧ ∀ x ∈ v.val, binding x

variable {a b c : raw.Tree} {i j : Nat}

theorem Names.bound (h : Names a i) : i < a.patterns.val.length := by
  obtain ⟨_,get,_⟩ := h
  exact (List.getElem?_eq_some_iff.mp get).choose

theorem Names.flat {t d} (h : Names a i) (ok : Entries t d a) :
    ∃ v, a.patterns.val[i]? = some v ∧ ∀ x ∈ v.val, Lowering.Flat t x := by
  obtain ⟨v,get,all⟩ := h
  refine ⟨v,get,?_⟩
  intro x mem
  have inside := ok.patterns _ (List.mem_of_getElem? get) x mem
  have named := all x mem
  cases x
  case Bind => exact inside
  all_goals contradiction

def hold : Action → List Nat
  | .Body (.Assignment assn) => [assn.targets.val]
  | _ => []

def destination : patterns.Task → raw.Patterns
  | .Atom i | .More i | .Meta i .. | .Close i .. => i

def uses : Action → List Nat
  | .Pattern task => [(destination task).val]
  | _ => []

def reserved (a : raw.Tree) (xs : List Action) := xs.flatMap hold ++ written a

def Writable (a : raw.Tree) (xs : List Action) (i : Nat) :=
  i < a.patterns.val.length ∧ i ∉ reserved a xs

structure Guarded (a : raw.Tree) (xs : List Action) : Prop where
  distinct : (reserved a xs).Nodup
  assigned : ∀ i ∈ reserved a xs, Names a i
  editable : ∀ i ∈ xs.flatMap uses, Writable a xs i

private theorem guard_iff {a : raw.Tree} {xs : List Action} : Guarded a xs ↔
    (reserved a xs).Nodup ∧ (∀ i ∈ reserved a xs, Names a i) ∧
      (∀ i ∈ xs.flatMap uses, Writable a xs i) :=
  ⟨fun h => ⟨h.distinct,h.assigned,h.editable⟩,fun h => ⟨h.1,h.2.1,h.2.2⟩⟩

def Protected (p : Parser) : Prop :=
  ∃ xs, Machine.Pending p.stack xs ∧ Guarded p.tree xs

structure Keeps (a b : raw.Tree) : Prop where
  written : Targets.written b = Targets.written a
  size : a.patterns.val.length ≤ b.patterns.val.length
  names : ∀ i, Names a i → Names b i

theorem Keeps.refl (a : raw.Tree) : Keeps a a := ⟨rfl,Nat.le_refl _,fun _ h => h⟩

theorem Keeps.same (saved : Targets.written b = Targets.written a)
    (lists : b.patterns = a.patterns) : Keeps a b := by
  refine ⟨saved,by rw [lists],?_⟩
  intro i h
  unfold Names
  rw [lists]
  exact h

theorem Keeps.trans (ab : Keeps a b) (bc : Keeps b c) : Keeps a c :=
  ⟨bc.written.trans ab.written,ab.size.trans bc.size,fun i h => bc.names i (ab.names i h)⟩

variable {xs : List Action} {x : Action}

theorem Writable.keep (h : Writable a xs i) (step : Keeps a b) : Writable b xs i :=
  ⟨h.1.trans_le step.size,by simpa only [reserved,step.written] using h.2⟩

theorem Guarded.keep (h : Guarded a xs) (step : Keeps a b) : Guarded b xs := by
  constructor
  · simpa only [reserved,step.written] using h.distinct
  · intro j mem
    exact step.names j (h.assigned j (by simpa only [reserved,step.written] using mem))
  · exact fun j m => (h.editable j m).keep step

theorem Guarded.idle (empty : hold x = []) (passive : uses x = []) :
    Guarded a (x :: xs) ↔ Guarded a xs := by
  simp only [guard_iff,Writable,reserved,List.flatMap_cons,empty,passive,List.nil_append]

theorem Guarded.pattern {task} : Guarded a (.Pattern task :: xs) ↔
    Guarded a xs ∧ Writable a xs (destination task).val := by
  simp only [guard_iff,Writable,reserved,List.flatMap_cons,hold,uses,List.nil_append,
    List.singleton_append,List.forall_mem_cons]
  exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.2⟩,h.2.2.1⟩,
    fun h => ⟨h.1.1,h.1.2.1,h.2,h.1.2.2⟩⟩

theorem Guarded.fresh (h : Guarded a xs) (i : Nat) (later : a.patterns.val.length ≤ i) :
    i ∉ reserved a xs := fun mem => Nat.not_lt_of_ge later (h.assigned i mem).bound

theorem Guarded.cost {d : raw.Document} (h : Guarded d.tree xs) :
    Lowering.allocationCount d ≤ TablesUsed d.tree + 13 * Lowering.headCount d +
      4 * declarations d.tree := by
  apply allowance
  · exact (List.nodup_append.mp h.distinct).2.1
  intro i mem
  exact (h.assigned i (List.mem_append_right _ mem)).bound

end RustM4.ParserRoom.Targets
