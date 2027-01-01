import Proofs.M4.SourceAnsweringBase

/-! An open head that has found a property keeps it. The solver adds an
input only at a level from which the name finds nothing, the loading
directive, or an input of this level. Such an input hides no property
from the head of an open target. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root

variable {s t : scope.Scopes} {w : graph.Name} {c : scope.Chain}

/-- A walk up the levels from `cur`, which ends with the answer `r`. -/
inductive Found (s : scope.Scopes) (w : graph.Name) (c : scope.Chain) :
    Option graph.Instance → Option scope.Declaration → Prop
  | top : Found s w c none none
  | up {i l r} (miss : scope.Scopes.here s i w c = .ok none)
      (level : scope.Scopes.level s i = .ok l) (rest : Found s w c l.parent r) :
      Found s w c (some i) r
  | parameter {i p} (hit : scope.Scopes.here s i w c = .ok (some (.Parameter p))) :
      Found s w c (some i) (some (.Parameter i p))
  | property {i m} (hit : scope.Scopes.here s i w c = .ok (some (.Property m))) :
      Found s w c (some i) (some (.Property i m))

private theorem walked (s : scope.Scopes) (w : graph.Name) (c : scope.Chain) :
    ∀ cur, Returns (Found s w c cur) (scope.Scopes.select_loop cur s w c) := by
  apply scope.Scopes.select_loop.fixpoint_induct s w c
    (motive := fun loop => ∀ cur, Returns (Found s w c cur) (loop cur))
  · frame_admissible
  intro loop ih cur r run
  dsimp only at run
  cases cur with
  | none => cases Result.ok_injective run; exact .top
  | some i =>
    obtain ⟨o,here,run⟩ := returned run
    cases o with
    | none =>
      obtain ⟨l,level,run⟩ := returned run
      exact .up here level (ih _ _ run)
    | some a => cases a <;> cases Result.ok_injective run <;> first
        | exact .parameter here
        | exact .property here

theorem found_iff {cur r} : scope.Scopes.select_loop cur s w c = .ok r ↔ Found s w c cur r := by
  refine ⟨walked s w c cur r,fun h => ?_⟩
  induction h with
  | top => rw [scope.Scopes.select_loop.eq_def]
  | up miss level _ ih =>
    rw [scope.Scopes.select_loop.eq_def]
    dsimp only
    rw [miss,bind_ok]
    dsimp only
    rw [level,bind_ok,ih]
  | parameter hit | property hit =>
    rw [scope.Scopes.select_loop.eq_def]
    dsimp only
    rw [hit,bind_ok]

/-- The input found at a level is the one which this level answers. -/
private theorem Found.input {cur b p} (h : Found s w c cur (some (.Parameter b p))) :
    scope.Scopes.here s b w c = .ok (some (.Parameter p)) := by
  generalize eq : some (scope.Declaration.Parameter b p) = r at h
  induction h with
  | top => cases eq
  | up _ _ _ ih => exact ih eq
  | parameter hit => cases eq; exact hit
  | property => cases eq

/-- What a level offers to the head of an open target, beside its ordinary answer. -/
private theorem here_open {i o} (h : scope.Scopes.here s i w .OpenHead = .ok o) :
    (∃ l, scope.Scopes.level s i = .ok l ∧ l.ingress = some .Root) ∨
      scope.Scopes.here s i w .Lexical = .ok o := by
  unfold scope.Scopes.here at h
  rw [bind_ok] at h
  simp only [↓reduceIte] at h
  obtain ⟨a,first,h⟩ := returned h
  obtain ⟨l,level,first⟩ := returned first
  obtain ⟨b,root,first⟩ := returned first
  cases b with
  | true =>
    left
    refine ⟨l,level,?_⟩
    cases o : l.ingress with
    | none => simp [o] at root
    | some v => cases v <;> simp_all
  | false =>
    right
    simp only [Bool.false_eq_true,↓reduceIte] at first
    unfold scope.Scopes.here
    rw [bind_ok]
    simp only [Bool.false_eq_true,↓reduceIte]
    rw [first,bind_ok]
    exact h

private theorem here_level {i o} (h : scope.Scopes.here s i w .OpenHead = .ok o) :
    ∃ l, scope.Scopes.level s i = .ok l := by
  unfold scope.Scopes.here at h
  rw [bind_ok] at h
  simp only [↓reduceIte] at h
  obtain ⟨_,first,_⟩ := returned h
  obtain ⟨l,level,_⟩ := returned first
  exact ⟨l,level⟩

/-- Where the head of a target finds a property, the other names find it too,
unless an input comes first. -/
private theorem Found.agree {cur o m r} (h : Found s w .OpenHead cur (some (.Property o m)))
    (k : Found s w .Lexical cur r) :
    r = some (.Property o m) ∨ ∃ b p, r = some (.Parameter b p) := by
  generalize eq : some (scope.Declaration.Property o m) = x at h
  induction h generalizing r with
  | top => cases eq
  | parameter => cases eq
  | property hit =>
    cases eq
    obtain ⟨l,level,root⟩ | same := here_open hit
    · cases k with
      | up miss _ _ =>
        exfalso
        unfold scope.Scopes.here at hit miss
        rw [bind_ok] at hit miss
        simp only [↓reduceIte,Bool.false_eq_true,level,bind_ok,root] at hit miss
        obtain ⟨a,_,miss⟩ := returned miss
        obtain ⟨b,member,miss⟩ := returned miss
        rw [member,bind_ok] at hit
        cases a <;> cases b <;> simp [scope.choose] at hit miss
      | parameter => exact .inr ⟨_,_,rfl⟩
      | property other =>
        left
        unfold scope.Scopes.here at hit other
        rw [bind_ok] at hit other
        simp only [↓reduceIte,Bool.false_eq_true,level,bind_ok,root] at hit other
        obtain ⟨a,_,other⟩ := returned other
        obtain ⟨b,member,other⟩ := returned other
        rw [member,bind_ok] at hit
        cases a <;> cases b <;> simp_all [scope.choose]
    · cases k with
      | up miss _ _ => rw [same] at miss; cases Result.ok_injective miss
      | parameter => exact .inr ⟨_,_,rfl⟩
      | property other =>
        rw [same] at other
        cases Result.ok_injective other
        exact .inl rfl
  | up miss level _ ih =>
    cases k with
    | up _ at_ rest =>
      cases Result.ok_injective (at_.symm.trans level)
      exact ih rest eq
    | parameter => exact .inr ⟨_,_,rfl⟩
    | property other =>
      exfalso
      obtain ⟨l,at_,root⟩ | same := here_open miss
      · unfold scope.Scopes.here at miss other
        rw [bind_ok] at miss other
        simp only [↓reduceIte,Bool.false_eq_true,at_,bind_ok,root] at miss other
        obtain ⟨a,_,other⟩ := returned other
        obtain ⟨b,member,other⟩ := returned other
        rw [member,bind_ok] at miss
        cases a <;> cases b <;> simp [scope.choose] at miss other
      · rw [same] at other
        cases Result.ok_injective other

/-- The head of an open target finds this property. -/
def Sees (s : scope.Scopes) (i : graph.Instance) (w : graph.Name) (m : graph.Member) : Prop :=
  ∃ o, Found s w .OpenHead (some i) (some (.Property o m))

/-- A name of a body may become its input: it finds nothing, the directive, or this input. -/
def Grows (d : graph.Member) (s : scope.Scopes) (i : graph.Instance) (w : graph.Name) : Prop :=
  ∃ r, Found s w .Lexical (some i) r ∧
    (r = none ∨ (∃ o, r = some (.Property o d)) ∨ ∃ p, r = some (.Parameter i p))

/-- Both scopes differ in one input. -/
structure Grown (s t : scope.Scopes) (i : graph.Instance) (w : graph.Name) (v : scope.Binding) :
    Prop where
  levels : t.levels = s.levels
  captures : t.captures = s.captures
  properties : t.properties = s.properties
  inferred : ∀ a b, scope.Index.get t.inferred a b =
    if a = i ∧ b = w then .ok (some v) else scope.Index.get s.inferred a b

variable {i : graph.Instance} {v : scope.Binding}

private theorem Grown.other (h : Grown s t i w v) {j : graph.Instance} {x : graph.Name}
    (apart : ¬(j = i ∧ x = w)) (c) : scope.Scopes.here t j x c = scope.Scopes.here s j x c := by
  have get := h.inferred j x
  rw [ite_eq_right apart] at get
  have bound : scope.Scopes.binding t j x = scope.Scopes.binding s j x := by
    unfold scope.Scopes.binding scope.Scopes.level
    rw [h.levels,h.captures,get]
  unfold scope.Scopes.here
  rw [bound]
  unfold scope.Scopes.level scope.Scopes.member
  rw [h.levels,h.properties]

private theorem Grown.root (h : Grown s t i w v) {l} (level : scope.Scopes.level s i = .ok l)
    (root : l.ingress = some .Root) (x : graph.Name) :
    scope.Scopes.here t i x .OpenHead = scope.Scopes.here s i x .OpenHead := by
  have at_ : scope.Scopes.level t i = .ok l := by
    unfold scope.Scopes.level at level ⊢
    rw [h.levels]
    exact level
  unfold scope.Scopes.here
  simp only [bind_ok,↓reduceIte,level,at_,root]
  unfold scope.Scopes.member
  rw [h.properties]

/-- A body that is no root answers its own input first. -/
private theorem Grown.own (h : Grown s t i w v) {l} (level : scope.Scopes.level s i = .ok l)
    (inner : l.ingress ≠ some .Root) {c o} (run : scope.Scopes.here t i w c = .ok o) :
    ∃ p, o = some (.Parameter p) := by
  have at_ : scope.Scopes.level t i = .ok l := by
    unfold scope.Scopes.level at level ⊢
    rw [h.levels]
    exact level
  have get := h.inferred i w
  rw [ite_eq_left ⟨rfl,rfl⟩] at get
  have bound : Returns (fun o => ∃ p, o = some p) (scope.Scopes.binding t i w) := by
    intro o found
    unfold scope.Scopes.binding at found
    rw [at_,bind_ok] at found
    dsimp only at found
    obtain ⟨o',_,found⟩ := returned found
    cases o' with
    | some p => cases Result.ok_injective found; exact ⟨p,rfl⟩
    | none =>
      dsimp only at found
      rw [get,bind_ok] at found
      cases Result.ok_injective found
      exact ⟨v,rfl⟩
  have last : ∀ {a : Option scope.Binding} {b : Option graph.Member}, (∃ p, a = some p) →
      scope.choose a b = .ok o → ∃ p, o = some (.Parameter p) := by
    rintro a b ⟨p,rfl⟩ found
    cases Result.ok_injective found
    exact ⟨p,rfl⟩
  unfold scope.Scopes.here at run
  cases c with
  | Lexical =>
    simp only [bind_ok,Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨_,first,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact last (bound _ first) run
  | OpenHead =>
    simp only [bind_ok,↓reduceIte,at_] at run
    obtain ⟨a,first,run⟩ := returned run
    obtain ⟨b,flag,first⟩ := returned first
    have no : b = false := by
      cases o : l.ingress with
      | none => simpa [o] using flag.symm
      | some g => cases g <;> simp_all
    subst no
    simp only [Bool.false_eq_true,↓reduceIte] at first
    obtain ⟨_,_,run⟩ := returned run
    exact last (bound _ first) run

/-- No open head loses or gains a property by a new input. -/
theorem Grown.sees {d : graph.Member} (h : Grown s t i w v) (may : Grows d s i w)
    {j : graph.Instance} {x : graph.Name} {m : graph.Member} (other : m ≠ d) :
    Sees t j x m ↔ Sees s j x m := by
  have level : ∀ k, scope.Scopes.level t k = scope.Scopes.level s k := by
    intro k
    unfold scope.Scopes.level
    rw [h.levels]
  constructor
  · rintro ⟨o,walk⟩
    refine ⟨o,?_⟩
    generalize some j = cur at walk ⊢
    generalize eq : some (scope.Declaration.Property o m) = r at walk ⊢
    induction walk with
    | top => cases eq
    | parameter => cases eq
    | @property k m' hit =>
      cases eq
      obtain ⟨l,at_⟩ := here_level hit
      rw [level] at at_
      by_cases here : o = i ∧ x = w
      · obtain ⟨rfl,rfl⟩ := here
        by_cases root : l.ingress = some .Root
        · rw [h.root at_ root] at hit
          exact .property hit
        · obtain ⟨p,bad⟩ := h.own at_ root hit
          cases bad
      · rw [h.other here] at hit
        exact .property hit
    | @up k l r miss at_ rest ih =>
      have back := ih eq
      rw [level] at at_
      by_cases here : k = i ∧ x = w
      · obtain ⟨rfl,rfl⟩ := here
        by_cases root : l.ingress = some .Root
        · rw [h.root at_ root] at miss
          exact .up miss at_ back
        · obtain ⟨p,bad⟩ := h.own at_ root miss
          cases bad
      · rw [h.other here] at miss
        exact .up miss at_ back
  · rintro ⟨o,walk⟩
    refine ⟨o,?_⟩
    -- At the level of the new input no property can have been found.
    have never : x = w → ∀ {l}, scope.Scopes.level s i = .ok l → l.ingress ≠ some .Root →
        ¬Found s x .OpenHead (some i) (some (.Property o m)) := by
      rintro rfl l at_ inner found
      obtain ⟨r,lexical,kind⟩ := may
      have same := found.agree lexical
      rcases kind with rfl | ⟨b,rfl⟩ | ⟨p,rfl⟩
      · simp at same
      · rcases same with same | ⟨_,_,same⟩ <;> cases same
        exact other rfl
      · have own := lexical.input
        have step : scope.Scopes.here s i x .OpenHead = .ok (some (.Parameter p)) := by
          unfold scope.Scopes.here at own ⊢
          simp only [bind_ok,Bool.false_eq_true,↓reduceIte] at own
          simp only [bind_ok,↓reduceIte,at_]
          cases o : l.ingress with
          | none => simpa using own
          | some g => cases g <;> first | exact absurd o inner | simpa using own
        cases found with
        | up miss _ _ => rw [step] at miss; cases Result.ok_injective miss
        | property hit => rw [step] at hit; cases Result.ok_injective hit
    generalize some j = cur at walk ⊢
    generalize eq : some (scope.Declaration.Property o m) = r at walk ⊢
    induction walk with
    | top => cases eq
    | parameter => cases eq
    | @property k m' hit =>
      cases eq
      obtain ⟨l,at_⟩ := here_level hit
      by_cases here : o = i ∧ x = w
      · obtain ⟨rfl,rfl⟩ := here
        by_cases root : l.ingress = some .Root
        · exact .property (by rw [h.root at_ root]; exact hit)
        · exact absurd (.property hit) (never rfl at_ root)
      · exact .property (by rw [h.other here]; exact hit)
    | @up k l r miss at_ rest ih =>
      have on := ih eq
      by_cases here : k = i ∧ x = w
      · obtain ⟨rfl,rfl⟩ := here
        by_cases root : l.ingress = some .Root
        · exact .up (by rw [h.root at_ root]; exact miss) (by rw [level]; exact at_) on
        · subst eq
          exact absurd (.up miss at_ rest) (never rfl at_ root)
      · exact .up (by rw [h.other here]; exact miss) (by rw [level]; exact at_) on

/-- A name that may become an input may still become one later. -/
theorem Grown.again {d : graph.Member} (h : Grown s t i w v) {x : graph.Name}
    (may : Grows d s i x) : Grows d t i x := by
  have level : ∀ k, scope.Scopes.level t k = scope.Scopes.level s k := by
    intro k
    unfold scope.Scopes.level
    rw [h.levels]
  obtain ⟨r,walk,kind⟩ := may
  by_cases same : x = w
  · subst same
    have start : ∃ o, scope.Scopes.here s i x .Lexical = .ok o := by
      cases walk <;> exact ⟨_,by assumption⟩
    obtain ⟨o,first⟩ := start
    have now : ∃ p, scope.Scopes.here t i x .Lexical = .ok (some (.Parameter p)) := by
      have get := h.inferred i x
      rw [ite_eq_left ⟨rfl,rfl⟩] at get
      unfold scope.Scopes.here at first ⊢
      simp only [bind_ok,Bool.false_eq_true,↓reduceIte] at first ⊢
      unfold scope.Scopes.binding at first ⊢
      obtain ⟨a,bound,first⟩ := returned first
      obtain ⟨b,member,first⟩ := returned first
      obtain ⟨l,at_,bound⟩ := returned bound
      obtain ⟨c,captured,bound⟩ := returned bound
      have same : scope.Scopes.member t i x = scope.Scopes.member s i x := by
        unfold scope.Scopes.member
        rw [h.properties]
      rw [level,at_,bind_ok,h.captures]
      dsimp only
      rw [captured,bind_ok,same,member]
      cases c with
      | some p => exact ⟨p,by simp [scope.choose]⟩
      | none =>
        dsimp only
        rw [get,bind_ok]
        exact ⟨v,by simp [scope.choose]⟩
    obtain ⟨p,now⟩ := now
    exact ⟨_,.parameter now,.inr (.inr ⟨p,rfl⟩)⟩
  · refine ⟨r,?_,kind⟩
    clear kind
    generalize some i = cur at walk ⊢
    induction walk with
    | top => exact .top
    | up miss at_ _ ih =>
      exact .up (by rw [h.other (fun e => same e.2)]; exact miss) (by rw [level]; exact at_) ih
    | parameter hit => exact .parameter (by rw [h.other (fun e => same e.2)]; exact hit)
    | property hit => exact .property (by rw [h.other (fun e => same e.2)]; exact hit)

/-- The step of the solver which adds an input. -/
theorem grown (aligned : Aligned s.inferred) (run : scope.Scopes.promote s i v = .ok t) :
    Grown s t i v.capture.name v ∧ Aligned t.inferred := by
  unfold scope.Scopes.promote at run
  obtain ⟨x,put,run⟩ := returned run
  cases Result.ok_injective run
  exact ⟨⟨rfl,rfl,rfl,get_replaced aligned put⟩,aligned.replaced put⟩

end RustM4.Configured.SourceAnswering
