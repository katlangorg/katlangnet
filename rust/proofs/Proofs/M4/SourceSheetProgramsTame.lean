import Proofs.M4.SourceSheetProgramsScene
import Proofs.M4.SourceSheetProgramsHeld

/-! The expressions below the rows of a worksheet: constants, names,
calls of the one clause and spreads of these. The scan for modules
reaches nothing else, so it finds no directive. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2

variable {g h : graph.Graph} {k : graph.Name} {n : graph.Node} {B : graph.Instance → Prop}

inductive Flat : graph.Term → Prop where
  | empty : Flat .Empty
  | boolean (b : Bool) : Flat (.Boolean b)
  | read (k : graph.Name) : Flat (.Read k)

inductive Tame (g : graph.Graph) (k : graph.Name) : graph.Node → Prop where
  | leaf {n : graph.Node} {x} : g.nodes.val[n.val]? = some x → Flat x.term → Tame g k n
  | call {n : graph.Node} {x f r ns} : g.nodes.val[n.val]? = some x → x.term = .Call f r →
      Reads g f k → Bundle g r ns → (∀ m ∈ ns, Tame g k m) → Tame g k n
  | spread {n : graph.Node} {x c s} : g.nodes.val[n.val]? = some x → x.term = .Spread c s →
      Tame g k c → Tame g k n

theorem Reads.tame {f j} (h : Reads g f j) : Tame g k f := by
  obtain ⟨x,get,eq⟩ := h
  exact .leaf get (eq ▸ .read j)

theorem flat_atom {x v} (h : Atom x v) : Flat x := by
  cases h <;> constructor

theorem Inner.tame {w} (h : Inner g k n w) : Tame g k n := by
  cases h with
  | constant get a _ => exact .leaf get (flat_atom a)
  | nested get eq _ f r => exact .call get eq f r (by simp)

theorem Slot.tame {w} (h : Slot g k n w) : Tame g k n := by
  cases h with
  | plain e => exact e.tame
  | spread get eq e => exact .spread get eq e.tame

theorem Item.tame {t ps w} (h : Item t g ps n w) : Tame g k n := by
  cases h with
  | constant get a _ => exact .leaf get (flat_atom a)
  | read get eq _ _ _ _ _ => exact .leaf get (eq ▸ .read _)

theorem Call.tame {row f args ns w} (h : Call g k row f args ns w) : Tame g k row := by
  obtain ⟨⟨_,get,eq,_⟩,callee,rows,each⟩ := h
  refine .call get eq callee rows ?_
  clear get eq rows
  generalize w.arguments.val = ws at each
  induction each with
  | nil => simp
  | cons one _ ih =>
    intro m mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact one.tame
    exact ih m mem

/-- Algorithms that only name each other and hold tame rows. -/
def Calm (g : graph.Graph) (k : graph.Name) (B : graph.Instance → Prop) : Prop :=
  ∀ i, B i → ∃ x, g.bodies.val[i.val]? = some x ∧ x.pending = false ∧
    (x.kind = .Inferred ∨ x.kind = .Written) ∧ Bundle g x.opens [] ∧
    (∃ ns, Bundle g x.output ns ∧ ∀ m ∈ ns, Tame g k m) ∧
    (∀ m ∈ x.properties.val, ∃ p, g.members.val[m.val]? = some p ∧ B p.body) ∧
    ∀ y ∈ x.arms.val, B y.body

/-- The algorithms of a scene: its root and the clause. -/
def Cast.holds (c : Option Cast) (root i : graph.Instance) : Prop :=
  i = root ∨ ∃ d, c = some d ∧ i = d.prop.body

def Cast.key (c : Option Cast) (other : graph.Name) : graph.Name :=
  (c.map fun d => d.prop.name).getD other

theorem Scene.calm {t : Text} {i x row c w j} (s : Scene t g i x row c w) :
    Calm g (Cast.key c j) (Cast.holds c i) := by
  intro b hit
  cases s with
  | literal at_ main node atom =>
    rcases hit with rfl|⟨_,no,_⟩
    · refine ⟨x,at_,main.pending,.inl main.kind,main.opens,⟨_,main.output,?_⟩,?_,?_⟩
      · intro m mem
        cases List.mem_singleton.mp mem
        exact .leaf node (flat_atom atom)
      · simp [main.members]
      · simp [main.arms]
    contradiction
  | @call d _ at_ main clause =>
    rcases hit with rfl|⟨_,eq,rfl⟩
    · refine ⟨x,at_,main.pending,.inl main.kind,main.opens,⟨_,main.output,?_⟩,?_,?_⟩
      · intro m mem
        cases List.mem_singleton.mp mem
        exact clause.call.tame
      · intro m mem
        rw [main.members] at mem
        cases List.mem_singleton.mp mem
        exact ⟨_,clause.member,.inr ⟨d,rfl,rfl⟩⟩
      · simp [main.arms]
    cases Option.some.inj eq
    obtain ⟨y,arms,self,_⟩ := clause.proc.arm
    refine ⟨d.proc,clause.body,clause.proc.pending,.inr clause.proc.kind,clause.proc.opens,
      ⟨_,clause.proc.output,?_⟩,?_,?_⟩
    · intro m mem
      cases List.mem_singleton.mp mem
      exact clause.item.tame
    · simp [clause.proc.members]
    · intro z mem
      rw [arms] at mem
      cases List.mem_singleton.mp mem
      exact .inr ⟨d,rfl,self⟩

end RustM4.Sheet.SourceSheetPrograms
