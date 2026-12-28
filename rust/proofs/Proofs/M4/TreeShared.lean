import Proofs.M4.CoreSame
import Proofs.M4.TreeTokens
import Proofs.M4.TreeNames

/-! When every stored algorithm of a submission has an identity of its own,
one identity names one canonical algorithm. So no two occurrences differ,
and the one declaration rule accepts the tree. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open KatLang (Algorithm Expr DeclarationOccurrence)
open CoreTree (Item places occurs mine Single)
open Structural ParentGraph Admit.Walk

variable {g : graph.Graph} {acc : List host.Access} {word : graph.Name → String}
  {d : Network} {root : preflight.Part}

/-- An occurrence with a shared identity is a stored body with that identity. -/
theorem named_body {p : preflight.Part} {y : Item} (twin : Twin g acc word p y)
    {o : DeclarationOccurrence} (at' : mine y = some o) {i : KatLang.PropertyIdentity}
    (known : o.identity? = some i) :
    ∃ (k : graph.Instance) (x : graph.Algorithm) (a : Algorithm), p = .Body k ∧
      View g acc word (.body k) (.body a) ∧ o = ⟨a.declarationId,some a,a.opens,a.props⟩ ∧
      written g p = some (k,x.identity) ∧ i = .shared x.identity.val := by
  cases twin with
  | expr | rows | head | patterns => cases at'
  | level view =>
    cases view
    cases at'
    cases known
  | @body k a view =>
    have keep := view
    cases view with
    | native => cases at'
    | @ordinary _ x w v ps os ds es s whole kind =>
      cases at'
      cases known
      refine ⟨k,x,_,rfl,keep,rfl,?_,rfl⟩
      simp only [Admit.Walk.written,whole.stored]
      cases shape : x.kind <;> simp [HostRules.signed,shape] at kind ⊢
    | @family _ x os bs s whole kind =>
      cases at'
      cases known
      exact ⟨k,x,_,rfl,keep,rfl,by simp [Admit.Walk.written,whole.stored,kind],rfl⟩
    | @«alias» _ x t r b os ds e s whole kind =>
      cases at'
      cases known
      exact ⟨k,x,_,rfl,keep,rfl,by simp [Admit.Walk.written,whole.stored,kind],rfl⟩

/-- Two occurrences of one identity are the same occurrence. -/
theorem single_places {xs : List preflight.Part} (distinct : (stamps g xs).Nodup) {x : Item}
    (each : ∀ y ∈ places x, ∃ p, p ∈ xs ∧ Twin g acc word p y ∨ mine y = none)
    (bare : ∀ y ∈ places x, CoreTree.Bare y) : Single (occurs x) := by
  rw [CoreTree.occurs_places x bare]
  intro o one o' two i known known'
  obtain ⟨y,there,at'⟩ := List.mem_filterMap.mp one
  obtain ⟨y',there',at''⟩ := List.mem_filterMap.mp two
  obtain ⟨p,⟨inside,twin⟩|empty⟩ := each y there
  swap
  · rw [empty] at at'; cases at'
  obtain ⟨p',⟨inside',twin'⟩|empty⟩ := each y' there'
  swap
  · rw [empty] at at''; cases at''
  obtain ⟨k,b,a,rfl,view,rfl,mark,rfl⟩ := named_body twin at' known
  obtain ⟨k',b',a',rfl,view',rfl,mark',eq⟩ := named_body twin' at'' known'
  have same : b.identity = b'.identity := UScalar.eq_of_val_eq (KatLang.PropertyIdentity.shared.inj eq)
  have pair : (k,b.identity) = (k',b'.identity) :=
    List.inj_on_of_nodup_map distinct (List.mem_filterMap.mpr ⟨_,inside,mark⟩)
      (List.mem_filterMap.mpr ⟨_,inside',mark'⟩) same
  cases congrArg Prod.fst pair
  cases view_one view view'
  rfl

theorem submitted_declared (table : Table g d) {e : host.Entry} (here : Admit.start e ∈ d.nodes)
    {stage : Admit.Stage} (prog : Program g acc word e stage) {xs : List preflight.Part}
    (t : Tour d [] [Admit.start e] xs) (distinct : (stamps g xs).Nodup) :
    KatLang.declarationViolation? (Admit.submitted stage) = none := by
  refine CoreTree.declared_ok (single_places (acc := acc) (word := word) distinct ?_ ?_)
  · intro y mem
    exact submitted_places (P := fun y => ∃ p, p ∈ xs ∧ Twin g acc word p y ∨ mine y = none)
      table here prog (fun _ => ⟨Admit.start e,.inr rfl⟩)
      (fun p x reach twin => ⟨p,.inl ⟨(t.exact p).mpr reach,twin⟩⟩) y mem
  · intro y mem
    refine submitted_places (P := CoreTree.Bare) table here prog (fun _ => trivial) ?_ y mem
    intro p x _ twin
    cases twin with
    | level view => cases view; exact ⟨rfl,rfl⟩
    | _ => trivial

end RustM4.HostTree
