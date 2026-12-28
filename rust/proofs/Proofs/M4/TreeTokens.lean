import Proofs.M4.CoreTokens
import Proofs.M4.TreePlaces

/-! The canonical tree of a submission carries the identities of its own
parts. So it passes the incoming check and the token check, and the
identification returns it as it is. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open KatLang (Algorithm Expr PropDef ScopeCtx)
open CoreTree (Item places Prepared Told Stamped described)
open Structural ParentGraph Admit.Walk

variable {g : graph.Graph} {acc : List host.Access} {word : graph.Name → String}
  {d : Network} {root : preflight.Part}

theorem members_stamped {ids : List graph.Member} {ds : List PropDef}
    (view : View g acc word (.members ids) (.members ds)) : ∀ p ∈ ds, Stamped p.identity := by
  induction ids generalizing ds with
  | nil => cases view; simp
  | cons m ids ih =>
    cases view with
    | members_cons _ _ _ _ rest =>
      intro p mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨m.val,rfl⟩
      · exact ih rest p mem

theorem twin_prepared {p : preflight.Part} {x : Item} (twin : Twin g acc word p x) : Prepared x := by
  cases twin with
  | expr | rows | head | patterns => trivial
  | body view =>
    cases view with
    | ordinary _ _ _ _ _ props => exact ⟨⟨_,rfl⟩,members_stamped props⟩
    | family => exact ⟨⟨_,rfl⟩,fun p mem => by cases mem⟩
    | «alias» _ _ _ props => exact ⟨⟨_,rfl⟩,members_stamped props⟩
    | native => trivial
  | level view =>
    cases view with
    | level _ _ _ _ _ _ _ _ _ props => exact ⟨rfl,rfl,rfl,⟨_,rfl⟩,members_stamped props⟩

/-- A token has one description, because a supplied level has one form. -/
theorem descriptions (g : graph.Graph) (acc : List host.Access) (word : graph.Name → String) :
    ∃ D : Nat → String, ∀ q s, View g acc word (.parent (some q)) (.parent (some s)) →
      described s = D q.val := by
  have one : ∀ n : Nat, ∃ t : String, ∀ (q : graph.Parent) (s : ScopeCtx), q.val = n →
      View g acc word (.parent (some q)) (.parent (some s)) → described s = t := by
    intro n
    by_cases h : ∃ (q : graph.Parent) (s : ScopeCtx), q.val = n ∧
        View g acc word (.parent (some q)) (.parent (some s))
    · obtain ⟨q,s,rfl,view⟩ := h
      refine ⟨described s,fun q' s' eq view' => ?_⟩
      cases UScalar.eq_of_val_eq eq
      cases view_one view view'
      rfl
    · exact ⟨"",fun q s eq view => (h ⟨q,s,eq,view⟩).elim⟩
  choose D h using one
  exact ⟨D,fun q s view => h _ q s rfl view⟩

theorem twin_told {D : Nat → String}
    (known : ∀ q s, View g acc word (.parent (some q)) (.parent (some s)) → described s = D q.val)
    {p : preflight.Part} {x : Item} (twin : Twin g acc word p x) : Told D x := by
  cases twin with
  | expr | rows | head | patterns | body => trivial
  | @level q s view =>
    have eq := known q s view
    cases view
    intro n same
    cases same
    exact eq

/-- The submitted expression of a stage is the program, or a block of the
algorithm. -/
theorem submitted_places (table : Table g d) {e : host.Entry} (here : Admit.start e ∈ d.nodes)
    {stage : Admit.Stage} (prog : Program g acc word e stage) {P : Item → Prop}
    (free : ∀ e, P (.expr e))
    (each : ∀ p x, Reached d (Admit.start e) p → Twin g acc word p x → P x) :
    ∀ y ∈ places (.expr (Admit.submitted stage)), P y := by
  cases prog with
  | expression view =>
    intro y mem
    obtain ⟨q,reach,_,twin⟩ := places_twin table here (.expr view) y mem
    exact each q y reach twin
  | @algorithm i a view =>
    intro y mem
    rw [CoreTree.places_eq] at mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact free _
    · obtain ⟨z,below',mem⟩ := List.mem_flatMap.mp mem
      cases List.mem_singleton.mp (show z ∈ [Item.body a] from below')
      obtain ⟨q,reach,_,twin⟩ := places_twin table here (.body view) y mem
      exact each q y reach twin

theorem submitted_tokens (table : Table g d) {e : host.Entry} (here : Admit.start e ∈ d.nodes)
    {stage : Admit.Stage} (prog : Program g acc word e stage) :
    KatLang.checkIncomingProgram (Admit.submitted stage) = .ok () ∧
      (KatLang.identifyPropertyExpr (Admit.submitted stage)).run' 0 = Admit.submitted stage ∧
      KatLang.hostTokenViolation? (Admit.submitted stage) = none := by
  obtain ⟨D,known⟩ := descriptions g acc word
  have all := submitted_places (P := fun x => Prepared x ∧ Told D x) table here prog
    (fun _ => ⟨trivial,trivial⟩) fun _ _ _ twin => ⟨twin_prepared twin,twin_told known twin⟩
  have one : ∀ y ∈ places (.expr (Admit.submitted stage)), Prepared y := fun y mem => (all y mem).1
  exact ⟨CoreTree.incoming_ok one,CoreTree.identified_same one,CoreTree.tokens_ok all⟩

end RustM4.HostTree
