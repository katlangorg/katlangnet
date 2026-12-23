import Proofs.Production

/-! None of the written terms or argument slots can introduce a
declaration. All five live traversals agree about their content. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution

structure Ground (e : Expr) : Prop where
  clean : e.holdsActivatedHostLevel = false
  identify : identifyPropertyExpr e = pure e
  scan : scanHostProvenanceExpr e = pure ()
  declarations : declarationOccurrencesExpr e = []
  validate : ∀ chain fuel, validateExprTree e chain fuel = .ok ()

theorem atom_ground (l : syntax.Literal) : Ground (atomExpr l) := by
  cases l <;> constructor <;> intros <;>
    simp [atomExpr,Expr.holdsActivatedHostLevel,identifyPropertyExpr,
      scanHostProvenanceExpr,declarationOccurrencesExpr,validateExprTree] <;> rfl

theorem term_ground (t : Text) (term : syntax.Term) : Ground (termExpr t term) := by
  cases term with
  | Literal l => exact atom_ground l
  | _ =>
    constructor <;> intros <;>
      simp [termExpr,Expr.holdsActivatedHostLevel,identifyPropertyExpr,
        scanHostProvenanceExpr,declarationOccurrencesExpr,validateExprTree]
    rfl

theorem slot_ground (t : Text) (a : syntax.Argument) : Ground (slotExpr t a) := by
  have g := term_ground t a.expression.term
  unfold slotExpr
  split
  · constructor <;> intros <;>
      simp [Expr.holdsActivatedHostLevel,identifyPropertyExpr,scanHostProvenanceExpr,
        declarationOccurrencesExpr,validateExprTree,g.clean,g.identify,g.scan,g.declarations,g.validate]
  exact g

theorem visit_pure {α : Type} {m : Type → Type} [Monad m] [LawfulMonad m] {xs : List α}
    {f : α → m Unit} (h : ∀ a ∈ xs, f a = pure ()) :
    xs.forM f = pure () := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp [List.forM,h a (by simp),ih (fun x mem => h x (by simp [mem]))]

theorem call_ground (n : String) (es : List Expr) (h : ∀ e ∈ es, Ground e) :
    Ground (.call (.resolve n) es) := by
  constructor
  · simp only [Expr.holdsActivatedHostLevel,Bool.false_or]
    apply List.any_eq_false.mpr
    intro b mem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    simp [(h e he).clean]
  · have eq : es.mapM identifyPropertyExpr = pure es := by
      induction es with
      | nil => simp
      | cons e es ih =>
        rw [List.mapM_cons,(h e (by simp)).identify,ih (fun x mem => h x (by simp [mem]))]
        simp
    rw [identifyPropertyExpr,identifyPropertyExpr,eq]
    simp
  · simp only [scanHostProvenanceExpr,pure_bind]
    exact visit_pure (fun e _ => (h e.val e.property).scan)
  · simp only [declarationOccurrencesExpr,List.nil_append]
    exact List.flatMap_eq_nil_iff.mpr (fun e _ => (h e.val e.property).declarations)
  · intro chain fuel
    rw [validateExprTree,validateExprTree,pure_bind]
    exact visit_pure (fun e _ => (h e.val e.property).validate _ _)

theorem row_ground (t : Text) (a : syntax.Application) :
    Ground (.call (.resolve (ident t a.callee)) (a.arguments.val.map (slotExpr t))) := by
  apply call_ground
  intro e mem
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
  exact slot_ground _ _

end Execution
end RustM2
