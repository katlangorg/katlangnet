import Proofs.M4.SourceScheduledChecksChildren
import Proofs.M4.SourceScheduledChecksDepth

/-! The depth and head of a written target, and the names stored along its
path. These facts apply before a lookup charges a reader edge. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}

theorem Deep.weaken {h : Nat} {x : graph.Node} (d : Deep g h x) :
    ∀ {l : Nat}, h ≤ l → Deep g l x := by
  induction d with
  | intro read list _ ih =>
    intro l le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_right_comm]
    exact .intro read list fun x hit => ih x hit (Nat.le_add_right _ _)

theorem Deep.low {h : Nat} {x : graph.Node} (d : Deep g h x) : x.val < g.nodes.val.length := by
  cases d with
  | intro read _ _ => exact (List.getElem?_eq_some_iff.mp read).choose

/-- Every written part of a term with a read has a smaller bound. -/
theorem Deep.parts {h : Nat} {x : graph.Node} {e : graph.Expression} (d : Deep g h x)
    (read : g.nodes.val[x.val]? = some e) :
    ∃ l, l + 1 = h ∧ ∃ xs, children g e.term = some xs ∧ ∀ y ∈ xs, Deep g l y.1 := by
  cases d with
  | @intro l _ _ xs here list next =>
    cases Option.some.inj (here.symm.trans read)
    exact ⟨l,rfl,xs,list,next⟩

theorem Deep.receiver {h : Nat} {x r b : graph.Node} {e : graph.Expression} {q o a}
    (d : Deep g h x) (read : g.nodes.val[x.val]? = some e) (eq : e.term = .Dot r q o a b) :
    ∃ l, l + 1 = h ∧ Deep g l r := by
  obtain ⟨l,same,xs,list,next⟩ := d.parts read
  refine ⟨l,same,?_⟩
  rw [eq] at list
  cases a with
  | none =>
    cases Option.some.inj list
    exact next (tagged .Receiver r) List.mem_cons_self
  | some a =>
    obtain ⟨ys,_,rfl⟩ := Option.map_eq_some_iff.mp list
    exact next (tagged .Receiver r) List.mem_cons_self

private theorem plain_steps (h : Nat) : ∀ {x : graph.Node}, Deep g h x →
    «structure».plain_loop g x ⦃ y => Deep g h y ⦄ := by
  induction h with
  | zero => intro x d; cases d
  | succ h ih =>
    intro x d
    rw [«structure».plain_loop.eq_def]
    go stored_runs d.low as e read
    obtain ⟨l,same,xs,list,next⟩ := d.parts read
    cases Nat.succ.inj same
    cases eq : e.term
    case Grace m a b =>
      rw [eq] at list
      cases Option.some.inj list
      dsimp only
      obtain ⟨y,run,ok⟩ := finishes (ih (next (tagged .Grace m) List.mem_cons_self))
      exact returns run (ok.weaken (Nat.le_succ _))
    all_goals exact returns rfl d

theorem plain_deep {h : Nat} {x : graph.Node} (d : Deep g h x) :
    «structure».plain g x ⦃ y => Deep g h y ⦄ := plain_steps h d

/-- A name of the graph. -/
def Named (g : graph.Graph) (x : graph.Name) : Prop := x.val < g.names.words.val.length

private theorem split_steps (h : View p g s f) (l : Nat) : ∀ {x : graph.Node} {m : Nat}
    {w : walk.Pending graph.Name}, Deep g l x → l + m ≤ 1024 →
      SourceScheduledSettlement.Stack (Named g) (m+1) w →
        exposure.refused.split_loop g w x ⦃ y z => Deep g 1024 y ∧
          SourceScheduledSettlement.Stack (Named g) 1025 z ⦄ := by
  have room := SourceScheduledSettlement.small_max
  induction l with
  | zero => intro x m w d; cases d
  | succ l ih =>
    intro x m w d fits stack
    rw [exposure.refused.split_loop.eq_def]
    go stored_runs d.low as e read
    have done : (Result.ok (x,w) : Result (graph.Node × walk.Pending graph.Name))
        ⦃ y z => Deep g 1024 y ∧ SourceScheduledSettlement.Stack (Named g) 1025 z ⦄ :=
      returns rfl ⟨d.weaken (by omega),stack.weaken (by omega)⟩
    cases eq : e.term
    case Dot r q o a b =>
      have term := h.terms e (List.mem_of_getElem? read)
      rw [eq] at term
      have word : q.val < g.names.words.val.length := by
        cases term with | ordinary t => exact t.2.1
      cases a with
      | some a => exact done
      | none =>
        dsimp only
        obtain ⟨j,same,down⟩ := d.receiver read eq
        cases Nat.succ.inj same
        go push_runs stack (by omega) (y := q) word as z next
        go plain_deep down as y ok
        exact ih ok (by omega) next
    all_goals exact done

/-- A written path has its head and at most 1025 names. -/
theorem View.split_runs (h : View p g s f) {l : Nat} (le : l ≤ 1024) {x : graph.Node}
    (d : Deep g l x) {q : graph.Name} (word : q.val < g.names.words.val.length) :
    exposure.refused.split g x q ⦃ y z => Deep g 1024 y ∧
      SourceScheduledSettlement.Stack (Named g) 1025 z ⦄ := by
  have room := SourceScheduledSettlement.small_max
  unfold exposure.refused.split
  go stack_new (Named g) as w none
  go push_runs none (by omega) (y := q) word as w one
  go plain_deep d as y ok
  exact split_steps h l ok (m := 0) (by omega) one

/-- An open target of the final program. Its depth is bounded, and a head
that stands in the text is written. -/
structure Aim (p g : graph.Graph) (map : overlay.Map) (x : graph.Node) : Prop where
  deep : Deep g 1024 x
  written : ∀ m q raw, Heads g x m → map.places.val[m.val]? = some q →
    q.origin = .Written raw → Written p raw

end RustM4.Configured.SourceScheduledChecks
