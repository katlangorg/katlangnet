import Proofs.M4.TreeCompared
import Proofs.M4.Ranking
import Relations.M4.WrittenInventory

/-! The declaration rule in both orders. The kernel lists a stored
algorithm once, at its first place. The canonical rule lists it at every
place. Both compare an occurrence with the first one of its identity, so
both find the same first difference of each rank. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open KatLang (Algorithm DeclarationOccurrence DeclarationField PropertyIdentity)
open CoreTree (Item places occurs mine)
open Structural ParentGraph Admit.Walk
open Written (Occurrence)
open Written.Keys (Labels Faithful)

variable {g : graph.Graph} {acc : Slice host.Access} {word : graph.Name → String}
  {d : Network} {root : preflight.Part} {xs : List preflight.Part} {lab : Labels} {P : Prop}

/-! Lists. -/

theorem find_filter {α β : Type} (f : α → Option β) (q : β → Bool) (us : List α) :
    (us.filterMap f).find? q = us.findSome? fun x => (f x).filter q := by
  induction us with
  | nil => rfl
  | cons x us ih =>
    rw [List.filterMap_cons,List.findSome?_cons]
    cases f x with
    | none => exact ih
    | some b => cases hit : q b <;> simp [hit,ih,Option.filter]

theorem findSome_rel {α β γ : Type} {R : β → γ → Prop} {f : α → Option β} {h : α → Option γ}
    {us : List α} (each : ∀ x ∈ us, Option.Rel R (f x) (h x)) :
    Option.Rel R (us.findSome? f) (us.findSome? h) := by
  induction us with
  | nil => exact .none
  | cons x us ih =>
    rw [List.findSome?_cons,List.findSome?_cons]
    have first := each x List.mem_cons_self
    generalize f x = u at first ⊢
    generalize h x = v at first ⊢
    cases first with
    | none => exact ih fun y mem => each y (List.mem_cons_of_mem _ mem)
    | some r => exact .some r

/-! The kernel compares a later occurrence with the first one. -/

theorem difference_refl (o : Occurrence) : Written.difference o o = none := by
  unfold Written.difference
  cases o.form <;> simp [Written.bodyDifference]

theorem differences_from (seen os : List Occurrence) :
    Written.differences seen os = os.filterMap (Written.compareWith (seen ++ os)) := by
  induction os generalizing seen with
  | nil => rfl
  | cons b bs ih =>
    rw [Written.differences,ih,List.append_assoc,List.singleton_append,List.filterMap_cons]
    have first : Written.compareWith (seen ++ b::bs) b = Written.compareWith seen b := by
      unfold Written.compareWith Written.reference
      rw [List.find?_append]
      cases eq : seen.find? fun o => o.identity == b.identity with
      | some a => rfl
      | none => simp [difference_refl]
    rw [first]
    cases Written.compareWith seen b <;> rfl

/-! So does the canonical rule. -/

theorem same_identity {a b : PropertyIdentity} : (a == b) = true ↔ a = b :=
  ⟨CoreTree.identity_eq,fun h => h ▸ CoreTree.identity_self a⟩

/-- This occurrence has the identity `i`. -/
def carries (i : PropertyIdentity) (o : DeclarationOccurrence) : Bool :=
  decide (o.identity? = some i)

/-- The canonical comparison with the first occurrence of an identity. -/
def against (os : List DeclarationOccurrence) (b : DeclarationOccurrence) : Option DeclarationField :=
  b.identity?.bind fun i => (os.find? (carries i)).bind fun a => KatLang.declarationDifference? a b

theorem go_from (rest : List DeclarationOccurrence) : ∀ (seen : List DeclarationOccurrence)
    (refs : List (PropertyIdentity × DeclarationOccurrence)),
    (∀ i, refs.find? (fun r => r.1 == i) = (seen.find? (carries i)).map fun a => (i,a)) →
    (∀ o ∈ seen ++ rest, o.identity? ≠ none → o.algorithm.isNone = false) →
    KatLang.declarationDifferencesIn.go refs rest = rest.filterMap (against (seen ++ rest)) := by
  induction rest with
  | nil => intros; rfl
  | cons b rest ih =>
    intro seen refs held solid
    have split : seen ++ b::rest = (seen ++ [b]) ++ rest := by simp
    rw [KatLang.declarationDifferencesIn.go,List.filterMap_cons]
    cases known : b.identity? with
    | none =>
      have quiet : against (seen ++ b::rest) b = none := by simp [against,known]
      simp only [quiet]
      rw [split]
      refine ih (seen ++ [b]) refs ?_ (split ▸ solid)
      intro i
      rw [held i,List.find?_append]
      simp [carries,known]
    | some i =>
      simp only
      rw [held i]
      cases first : seen.find? (carries i) with
      | none =>
        have quiet : against (seen ++ b::rest) b = none := by
          simp [against,known,List.find?_append,first,carries,CoreTree.difference_self]
        simp only [quiet,Option.map_none]
        rw [split]
        refine ih (seen ++ [b]) ((i,b)::refs) ?_ (split ▸ solid)
        intro j
        rw [List.find?_cons,List.find?_append]
        by_cases same : i = j
        · subst same
          simp [CoreTree.identity_self,first,known,carries]
        · have no : (i == j) = false := by
            rw [Bool.eq_false_iff]
            exact fun yes => same (same_identity.mp yes)
          simp [no,held j,known,carries,same]
      | some a =>
        have here := List.mem_of_find?_eq_some first
        have ident : a.identity? = some i := by simpa [carries] using List.find?_some first
        have body : a.algorithm.isNone = false :=
          solid a (List.mem_append_left _ here) (by simp [ident])
        have self : against (seen ++ b::rest) b = KatLang.declarationDifference? a b := by
          simp [against,known,List.find?_append,first]
        have next := ih (seen ++ [b]) refs (by
          intro j
          rw [held j,List.find?_append]
          by_cases same : i = j
          · subst same
            simp [first]
          · simp [known,carries,same]) (split ▸ solid)
        rw [←split] at next
        simp only [Option.map_some,body,self,Bool.false_and,Bool.false_eq_true,ite_false,next]
        cases KatLang.declarationDifference? a b <;> rfl

theorem canonical_all {os : List DeclarationOccurrence}
    (solid : ∀ o ∈ os, o.identity? ≠ none → o.algorithm.isNone = false) :
    KatLang.declarationDifferencesIn os = os.filterMap (against os) :=
  go_from os [] [] (fun _ => rfl) solid

/-! Observations of the canonical tree. -/

/-- An observation of items gives one of parts. -/
theorem watched {α : Type} (see : Item → Option α) (leaf : see .leaf = none) :
    ∃ look : preflight.Part → Option α, Watch g acc.val word d look see := by
  classical
  refine ⟨fun p => if h : ∃ y, Twin g acc.val word p y then see h.choose else none,?_,?_⟩
  · intro p x _ twin
    have h : ∃ y, Twin g acc.val word p y := ⟨x,twin⟩
    rw [dite_eq_left h,twin_one h.choose_spec twin]
  · intro p quiet
    split
    · next h =>
      have := h.choose_spec
      generalize h.choose = y at this ⊢
      cases this with
      | head | patterns => exact leaf
      | expr | rows | body | level => cases quiet
    · rfl

/-- What the kernel lists for a part. -/
def listed (g : graph.Graph) (lab : Labels) (p : preflight.Part) : Option Occurrence :=
  (Admit.Walk.written g p).bind fun id => (g.bodies.val[id.1.val]?).map fun x =>
    ⟨id.1,id.2,lab 3#usize id.1,lab 1#usize x.opens,Written.Keys.format lab id.1 x⟩

theorem inventory_listed {ids : List Admit.Walk.Step} {os : List Occurrence}
    (h : List.Forall₂ (Written.Keys.Item g lab) ids os) :
    os = ids.filterMap fun id => (g.bodies.val[id.1.val]?).map fun x =>
      ⟨id.1,id.2,lab 3#usize id.1,lab 1#usize x.opens,Written.Keys.format lab id.1 x⟩ := by
  induction h with
  | nil => rfl
  | cons first _ ih =>
    obtain ⟨a,get,_,rfl⟩ := first
    rw [List.filterMap_cons,get,Option.map_some,←ih]

/-- One stored algorithm, as the kernel and the canonical model list it. -/
inductive Stands (g : graph.Graph) (acc : Slice host.Access) (word : graph.Name → String)
    (d : Network) (root : preflight.Part) (lab : Labels) :
    Occurrence → DeclarationOccurrence → Prop where
  | intro {i : graph.Instance} {x : graph.Algorithm} {a : Algorithm} :
      Reached d root (.Body i) → g.bodies.val[i.val]? = some x →
      Admit.Walk.written g (.Body i) ≠ none → View g acc.val word (.body i) (.body a) →
      Stands g acc word d root lab (occurrence lab i x) (level a)

/-- A part and its item list the same algorithm or none that has an identity. -/
theorem meets {p : preflight.Part} {y : Item} (reach : Reached d root p)
    (twin : Twin g acc.val word p y) :
    (listed g lab p = none ∧ (mine y).bind (·.identity?) = none) ∨
      ∃ o c, listed g lab p = some o ∧ mine y = some c ∧ Stands g acc word d root lab o c ∧
        c.identity? = some (.shared o.identity.val) := by
  cases twin with
  | expr | rows | head | patterns => exact .inl ⟨rfl,rfl⟩
  | level view =>
    cases view
    exact .inl ⟨rfl,rfl⟩
  | @body i a view =>
    have keep := view
    cases view with
    | native whole kind => exact .inl ⟨by simp [listed,Admit.Walk.written,whole.stored,kind],rfl⟩
    | @ordinary _ x w v ps os ds es s whole kind =>
      have mark : Admit.Walk.written g (.Body i) = some (i,x.identity) := by
        simp only [Admit.Walk.written,whole.stored]
        cases shape : x.kind <;> simp [HostRules.signed,shape] at kind ⊢
      exact .inr ⟨occurrence lab i x,_,by simp [listed,mark,whole.stored,occurrence],rfl,
        .intro reach whole.stored (by simp [mark]) keep,rfl⟩
    | @family _ x os bs s whole kind =>
      have mark : Admit.Walk.written g (.Body i) = some (i,x.identity) := by
        simp [Admit.Walk.written,whole.stored,kind]
      exact .inr ⟨occurrence lab i x,_,by simp [listed,mark,whole.stored,occurrence],rfl,
        .intro reach whole.stored (by simp [mark]) keep,rfl⟩
    | @«alias» _ x t r b os ds e s whole kind =>
      have mark : Admit.Walk.written g (.Body i) = some (i,x.identity) := by
        simp [Admit.Walk.written,whole.stored,kind]
      exact .inr ⟨occurrence lab i x,_,by simp [listed,mark,whole.stored,occurrence],rfl,
        .intro reach whole.stored (by simp [mark]) keep,rfl⟩

theorem silent_listed {p : preflight.Part} (quiet : Silent p) : listed g lab p = none := by
  cases p <;> first | rfl | cases quiet

theorem find_first {β : Type} (q : β → Bool) (us : List β) :
    us.find? q = us.findSome? fun b => if q b then some b else none := by
  induction us with
  | nil => rfl
  | cons b us ih =>
    rw [List.find?_cons,List.findSome?_cons,ih]
    cases q b <;> rfl

/-- Two observations that agree on every algorithm give related first answers
in the order of the kernel and in the order of the tree. -/
theorem first_related {α β : Type} {R : α → β → Prop} (table : Table g d) (here : root ∈ d.nodes)
    {x : Item} (twin : Twin g acc.val word root x) (t : Tour d [] [root] xs)
    {f : Occurrence → Option α} {h : DeclarationOccurrence → Option β}
    (bare : ∀ c, c.identity? = none → h c = none)
    (each : ∀ o c, Stands g acc word d root lab o c →
      c.identity? = some (.shared o.identity.val) → Option.Rel R (f o) (h c)) :
    Option.Rel R ((xs.filterMap (listed g lab)).findSome? f)
      (((places x).filterMap mine).findSome? h) := by
  rw [filter_first,filter_first]
  obtain ⟨look,watch⟩ := watched (g := g) (acc := acc) (word := word) (d := d)
    (fun y => (mine y).bind h) rfl
  rw [←tour_first table watch here twin t]
  refine findSome_rel fun p mem => ?_
  have reach := (t.exact p).mp mem
  by_cases quiet : Silent p
  · rw [silent_listed quiet,watch.quiet quiet]
    exact .none
  obtain ⟨y,_,twin'⟩ := reached_place table here twin reach quiet
  rw [watch.agree (arrived table here reach) twin']
  rcases meets (lab := lab) reach twin' with ⟨one,two⟩|⟨o,c,one,two,stands,ident⟩
  · have three : (mine y).bind h = none := by
      cases eq : mine y with
      | none => rfl
      | some c =>
        rw [eq] at two
        exact bare c two
    rw [one,three]
    exact .none
  · rw [one,two]
    exact each o c stands ident

/-- The first occurrence of an identity is the same algorithm in both orders. -/
theorem reference_related (table : Table g d) (here : root ∈ d.nodes) {x : Item}
    (twin : Twin g acc.val word root x) (t : Tour d [] [root] xs) (n : graph.Identity) :
    Option.Rel (Stands g acc word d root lab) (Written.reference (xs.filterMap (listed g lab)) n)
      (((places x).filterMap mine).find? (carries (.shared n.val))) := by
  rw [Written.reference,find_first,find_first]
  refine first_related table here twin t (fun c none' => by simp [carries,none']) ?_
  intro o c stands ident
  have same : (o.identity == n) = carries (.shared n.val) c := by
    rw [carries,ident,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff]
    constructor
    · rintro rfl
      rfl
    · intro eq
      exact UScalar.eq_of_val_eq (PropertyIdentity.shared.inj (Option.some.inj eq))
  rw [same]
  split
  · exact .some stands
  · exact .none

theorem stands_compared (table : Table g d) (here : root ∈ d.nodes) (t : Tour d [] [root] xs)
    (faithful : Faithful g acc xs lab) (names : Words.Identifies g.names) (plain : P → Plain g)
    (printed : P → Printed) {o o' : Occurrence} {c c' : DeclarationOccurrence}
    (one : Stands g acc word d root lab o c) (two : Stands g acc word d root lab o' c') :
    Compared P o o' c c' := by
  cases one with
  | intro r get user view =>
    cases two with
    | intro r' get' user' view' =>
      exact compared table here t faithful names plain printed r r' get get' view view' user user'

end RustM4.HostTree
