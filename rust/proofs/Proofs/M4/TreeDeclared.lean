import Proofs.M4.TreeOrder

/-! The verdict of the declaration check. Without a conflict in the kernel
the canonical rule accepts the tree. A conflict in the kernel is the one
that the canonical rule reports, with the same part and the same targets. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open KatLang (Algorithm DeclarationOccurrence DeclarationField PropertyIdentity)
open CoreTree (Item places occurs mine)
open Structural ParentGraph Admit.Walk
open Written (Occurrence Reports)
open Written.Keys (Labels Faithful)

variable {g : graph.Graph} {acc : Slice host.Access} {l : Admit.Labels}
  {d : Network} {root : preflight.Part} {xs : List preflight.Part} {lab : Labels} {P : Prop}

/-- Two algorithms that are not both aliases report their own lists first. -/
theorem lists_first {one two : Bool} {w : Option DeclarationField} {f : DeclarationField}
    (h : (if !one then some .declarations else if !two then some .opens else w) = some f) :
    f = .declarations ∨ f = .opens ∨ w = some f := by
  cases one <;> cases two <;> simp_all

/-- Two aliases report their targets, kinds, `open` lists and declarations. -/
theorem alias_first {one two three four : Bool} {p q r s f : DeclarationField}
    (h : (if !one then some p else if two then some q else if !three then some r
      else if !four then some s else none) = some f) : f = p ∨ f = q ∨ f = r ∨ f = s := by
  cases one <;> cases two <;> cases three <;> cases four <;> simp_all

/-- The report of a difference names the same part and the same targets. -/
theorem reports (renders : Renders g acc.val l) {o o' : Occurrence} {c c' : DeclarationOccurrence}
    (one : Stands g acc l.word d root lab o c) (two : Stands g acc l.word d root lab o' c')
    {f : DeclarationField} (diff : KatLang.declarationDifference? c c' = some f) :
    Reports l g ⟨o.id,o'.id,Admit.key f⟩ f := by
  cases one with
  | @intro i x a r get user view =>
    cases two with
    | @intro j y b r' get' user' view' =>
      refine ⟨?_,rfl⟩
      suffices same : Admit.field l x.kind y.kind (Admit.key f) = f by
        simp [Admit.means,occurrence,get,get',same]
      rcases user_form view get user with ⟨s,ps,os,ds,es,v,rfl,none',none'',_,_,_,_⟩|
          ⟨s,os,bs,rfl,kind,_⟩|⟨s,os,ds,e,n,ref,bare',rfl,kind,row⟩ <;>
        rcases user_form view' get' user' with ⟨s',ps',os',ds',es',v',rfl,none₁,none₂,_,_,_,_⟩|
          ⟨s',os',bs',rfl,kind',_⟩|⟨s',os',ds',e',n',ref',bare₂,rfl,kind',row'⟩ <;>
        simp only [KatLang.declarationDifference?,level,KatLang.declarationBodyDifference?] at diff
      · rcases lists_first diff with rfl|rfl|diff
        · rfl
        · rfl
        · split at diff
          · cases diff
            rfl
          · split at diff <;> cases diff
            rfl
      · rcases lists_first diff with rfl|rfl|diff
        · rfl
        · rfl
        · cases diff
          simp only [Admit.key,Admit.field,kind',Admit.variant,
            Algorithm.declarationVariant]
      · rcases lists_first diff with rfl|rfl|diff
        · rfl
        · rfl
        · cases diff
          simp only [Admit.key,Admit.field,kind',Admit.variant,
            Algorithm.declarationVariant]
      · rcases lists_first diff with rfl|rfl|diff
        · rfl
        · rfl
        · cases diff
          simp only [Admit.key,Admit.field,kind,Admit.variant,
            Algorithm.declarationVariant]
      · rcases lists_first diff with rfl|rfl|diff
        · rfl
        · rfl
        · split at diff <;> cases diff
          rfl
      · rcases lists_first diff with rfl|rfl|diff
        · rfl
        · rfl
        · cases diff
          simp only [Admit.key,Admit.field,kind,kind',Admit.variant,Algorithm.declarationVariant]
      · rcases lists_first diff with rfl|rfl|diff
        · rfl
        · rfl
        · cases diff
          simp only [Admit.key,Admit.field,kind,Admit.variant,
            Algorithm.declarationVariant]
      · rcases lists_first diff with rfl|rfl|diff
        · rfl
        · rfl
        · cases diff
          simp only [Admit.key,Admit.field,kind,kind',Admit.variant,Algorithm.declarationVariant]
      · have first := renders.short _ _ row
        have second := renders.short _ _ row'
        rcases alias_first diff with rfl|rfl|rfl|rfl
        · simp only [Admit.key,Admit.field,Admit.field.target,kind,kind',first,second]
        · simp only [Admit.key,Admit.field,Admit.field.target,Admit.field.reference,kind,kind',
            second]
        · simp only [Admit.key,Admit.field,Admit.field.target,kind',second]
        · simp only [Admit.key,Admit.field,Admit.field.target,kind',second]

/-- Every canonical occurrence with an identity is an algorithm. -/
theorem solid {word : graph.Name → String} (table : Table g d) (here : root ∈ d.nodes) {x : Item}
    (twin : Twin g acc.val word root x) :
    ∀ c ∈ (places x).filterMap mine, c.identity? ≠ none → c.algorithm.isNone = false := by
  intro c mem known
  obtain ⟨y,there,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨p,reach,_,twin'⟩ := places_twin table here twin y there
  rcases meets (lab := fun _ _ => 0#usize) reach twin' with ⟨_,two⟩|⟨_,c',_,two,stands,_⟩
  · rw [eq] at two
    exact (known two).elim
  · rw [eq] at two
    cases two
    cases stands
    rfl

/-- One occurrence: both sides find the same difference from the first one. -/
theorem against_related (table : Table g d) (here : root ∈ d.nodes) {x : Item}
    (twin : Twin g acc.val l.word root x) (t : Tour d [] [root] xs)
    (faithful : Faithful g acc xs lab) (names : Words.Identifies g.names) (plain : P → Plain g)
    (printed : P → Printed) (renders : Renders g acc.val l) (p : P) {o : Occurrence}
    {c : DeclarationOccurrence} (stands : Stands g acc l.word d root lab o c)
    (ident : c.identity? = some (.shared o.identity.val)) :
    Option.Rel (Reports l g) (Written.compareWith (xs.filterMap (listed g lab)) o)
      (against ((places x).filterMap mine) c) := by
  have first := reference_related (lab := lab) table here twin t o.identity
  rw [Written.compareWith,against,ident]
  simp only [Option.bind_eq_bind,Option.bind_some]
  generalize Written.reference _ _ = u at first ⊢
  generalize List.find? _ _ = v at first ⊢
  cases first with
  | none => exact .none
  | @some o₀ c₀ stands₀ =>
    have law := Written.law
      ((stands_compared table here t faithful names plain printed stands₀ stands).shared p)
    simp only [Option.bind_some,law]
    cases eq : KatLang.declarationDifference? c₀ c with
    | none => exact .none
    | some f => exact .some (reports renders stands₀ stands eq)

theorem rank_filter {u : Option admission.Conflict} {v : Option DeclarationField}
    (h : Option.Rel (Reports l g) u v) (k : Nat) :
    Option.Rel (Reports l g) (u.filter fun c => Written.rank c.field == k)
      (v.filter fun f => f.rank == k) := by
  cases h with
  | none => exact .none
  | @some c f r =>
    have same : Written.rank c.field = f.rank := by rw [r.2,Written.priority]
    simp only [Option.filter,same]
    split
    · exact .some r
    · exact .none

theorem conflict_related (table : Table g d) (here : root ∈ d.nodes) {x : Item}
    (twin : Twin g acc.val l.word root x) (t : Tour d [] [root] xs)
    (faithful : Faithful g acc xs lab) (names : Words.Identifies g.names) (plain : P → Plain g)
    (printed : P → Printed) (renders : Renders g acc.val l) (p : P) :
    Option.Rel (Reports l g)
      (Written.selected (Written.differences [] (xs.filterMap (listed g lab))))
      ([0,1,2,3,4].findSome? fun k =>
        (KatLang.declarationDifferencesIn ((places x).filterMap mine)).find? (·.rank == k)) := by
  rw [differences_from,List.nil_append,canonical_all (solid table here twin)]
  refine findSome_rel fun k _ => ?_
  rw [find_filter,find_filter]
  refine first_related table here twin t (fun c none' => by simp [against,none']) ?_
  intro o c stands ident
  exact rank_filter
    (against_related table here twin t faithful names plain printed renders p stands ident) k

theorem none_selected {us : List admission.Conflict} (h : Written.selected us = none) : us = [] := by
  cases us with
  | nil => rfl
  | cons c us =>
    have bound : Written.rank c.field ∈ [0,1,2,3,4] := by cases c.field <;> decide
    have := List.findSome?_eq_none_iff.mp h _ bound
    simp at this

/-- Without a conflict in the kernel no two canonical occurrences differ. -/
theorem quiet_tree {word : graph.Name → String} (table : Table g d) (here : root ∈ d.nodes) {x : Item}
    (twin : Twin g acc.val word root x) (t : Tour d [] [root] xs)
    (faithful : Faithful g acc xs lab) (names : Words.Identifies g.names)
    (none' : Written.selected (Written.differences [] (xs.filterMap (listed g lab))) = none) :
    KatLang.declarationDifferencesIn ((places x).filterMap mine) = [] := by
  have empty := none_selected none'
  rw [differences_from,List.nil_append] at empty
  rw [canonical_all (solid table here twin)]
  refine List.filterMap_eq_nil_iff.mpr fun c mem => ?_
  obtain ⟨y,there,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨p,reach,_,twin'⟩ := places_twin table here twin y there
  rcases meets (lab := lab) reach twin' with ⟨_,two⟩|⟨o,c',one,two,stands,ident⟩
  · rw [eq,Option.bind_some] at two
    simp [against,two]
  rw [eq] at two
  cases two
  have clean := List.filterMap_eq_nil_iff.mp empty o
    (List.mem_filterMap.mpr ⟨p,(t.exact p).mpr reach,one⟩)
  have first := reference_related (lab := lab) table here twin t o.identity
  rw [Written.compareWith] at clean
  rw [against,ident]
  simp only [Option.bind_eq_bind,Option.bind_some] at clean ⊢
  generalize Written.reference _ _ = u at first clean
  generalize List.find? _ _ = v at first ⊢
  cases first with
  | none => rfl
  | @some o₀ c₀ stands₀ =>
    refine (stands_compared (P := False) table here t faithful names False.elim False.elim stands₀
      stands).quiet ?_
    cases eq : Written.difference o₀ o with
    | none => rfl
    | some k => simp [eq] at clean

/-- The verdict of the kernel's declaration check is the canonical one. -/
theorem declared_follows (table : Table g d) (here : root ∈ d.nodes) {x : Item}
    (twin : Twin g acc.val l.word root x) (names : Words.Identifies g.names)
    (renders : Renders g acc.val l) {first : Option admission.Conflict}
    (run : Written.Keys.FirstConflict g acc d root first) {e : KatLang.Expr}
    (same : KatLang.declarationOccurrencesExpr e = occurs x) :
    (first = none → KatLang.declarationViolation? e = none) ∧
      ∀ c, first = some c → Plain g → Printed → ∃ w, KatLang.declarationViolation? e = some w ∧
        Admit.means l g (.Declaration c) = some w := by
  obtain ⟨xs,os,t,⟨lab,faithful,items⟩,rfl⟩ := run
  have rows : os = xs.filterMap (listed g lab) := by
    rw [inventory_listed items,List.filterMap_filterMap]
    rfl
  subst rows
  have tree : KatLang.declarationConflict? e = [0,1,2,3,4].findSome? fun k =>
      (KatLang.declarationDifferencesIn ((places x).filterMap mine)).find? (·.rank == k) := by
    rw [KatLang.declarationConflict?,KatLang.declarationDifferences,same,
      CoreTree.occurs_places x (places_bare table here twin)]
  constructor
  · intro none'
    rw [KatLang.declarationViolation?,tree,quiet_tree table here twin t faithful names none']
    rfl
  · intro c eq plain printed
    have h := conflict_related (P := True) table here twin t faithful names (fun _ => plain)
      (fun _ => printed) renders trivial
    rw [eq,←tree] at h
    cases hit : KatLang.declarationConflict? e with
    | none =>
      rw [hit] at h
      cases h
    | some f =>
      rw [hit] at h
      cases h with
      | some r => exact ⟨_,by rw [KatLang.declarationViolation?,hit]; rfl,r.1⟩

end RustM4.HostTree
