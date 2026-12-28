import Proofs.M4.AliasRest
import Relations.M4.ExternalHeads

/-! A reused validation must preserve every successful chain under the
shared part. Agreement to depth k observes k more lexical lookups. We
prove it for every k, including when both paths enter the same owner
again through one of its members. No bound on a chain is a premise. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Structural

abbrev Uses := Part → graph.Name → Prop

/-- An incoming lookup can stop locally, be reset at a module, or escape. -/
def Protected (g : graph.Graph) (keep : graph.Instance → Bool) (free : Uses)
    (i : graph.Instance) (n : graph.Name) : Prop :=
  rooted g i = true ∨ (keep i = true ∧ declared g i n ≠ none) ∨ free (.Body i) n

/-- The properties of the computed name lists needed for reuse. -/
structure Reach (g : graph.Graph) (keep : graph.Instance → Bool) (V : Part → Prop)
    (free : Uses) : Prop where
  closed : ∀ {f cs c}, V f.part → Below g keep f cs → c ∈ cs → V c.part
  own : ∀ {i t n}, V (.Body i) → target g i = some t → Leads g t n →
    Regions.Needs g t n → Protected g keep free i n
  member : ∀ {i m j}, V (.Body i) → declared g i m = some j →
    V (.Body j) ∧ ∀ n, free (.Body j) n → Protected g keep free i n
  block : ∀ {i t h ns e j}, V (.Body i) → target g i = some t → Spine g t h ns →
    g.nodes.val[h.val]? = some e → e.term = .Block j →
    V (.Body j) ∧ ∀ n, free (.Body j) n → Protected g keep free i n
  under : ∀ {i p title cs c n}, V (.Body i) → Below g keep ⟨.Body i,p,title⟩ cs →
    c ∈ cs → free c.part n → Protected g keep free i n
  up : ∀ {f cs c n}, V f.part → Below g keep f cs → c ∈ cs →
    (∀ i, f.part ≠ .Body i) → (∀ j, f.part ≠ .Level j) → free c.part n → free f.part n

variable {g : graph.Graph} {keep : graph.Instance → Bool} {V : Part → Prop} {free : Uses}
  {p q : Path} {i : graph.Instance} {part : Part} {x y : Option Place}

def Correspond (V : Part → Prop) (R : Part → Path → Path → Prop) :
    Option Place → Option Place → Prop
  | none, none => True
  | some a, some b => a.id = b.id ∧ (a.path = b.path ∨ V (.Body a.id) ∧ R (.Body a.id) a.path b.path)
  | _, _ => False

theorem Correspond.refl {R : Part → Path → Path → Prop} (x : Option Place) : Correspond V R x x := by
  cases x with
  | none => exact trivial
  | some => exact ⟨rfl,.inl rfl⟩

def AtDepth (g : graph.Graph) (V : Part → Prop) (free : Uses) :
    Nat → Part → Path → Path → Prop
  | 0, _, _, _ => True
  | Nat.succ k, a, p, q => ∀ n, free a n →
    Correspond V (AtDepth g V free k) (lexical g n p) (lexical g n q)

def Agree (g : graph.Graph) (V : Part → Prop) (free : Uses) (a : Part) (p q : Path) : Prop :=
  ∀ k, AtDepth g V free k a p q

theorem Agree.byName (h : ∀ n, free part n → lexical g n p = lexical g n q) :
    Agree g V free part p q := by
  intro k
  cases k with
  | zero => exact trivial
  | succ k =>
    intro n used
    rw [h n used]
    exact .refl _

theorem Agree.refl (p : Path) : Agree g V free part p p := by
  exact byName fun _ _ => rfl

theorem Agree.restrict {a : Part} (h : Agree g V free part p q)
    (use : ∀ n, free a n → free part n) : Agree g V free a p q := by
  intro k
  cases k with
  | zero => exact trivial
  | succ k => exact fun n m => h (k+1) n (use n m)

theorem Agree.reset (h : Agree g V free (.Body i) p q) :
    Agree g V free (.Body i) (outside g i p) (outside g i q) := by
  unfold outside
  split
  · exact .refl _
  exact h

theorem Agree.inner (r : Reach g keep V free) (here : V (.Body i))
    (h : Agree g V free (.Body i) p q) :
    ∀ k n, Protected g keep free i n →
      Correspond V (AtDepth g V free k)
        (lexical g n (inside g keep i p)) (lexical g n (inside g keep i q)) := by
  by_cases root : rooted g i = true
  · intro k n _
    have same : inside g keep i p = inside g keep i q := by simp [inside,outside,root]
    rw [same]
    exact .refl _
  intro k
  induction k with
  | zero =>
    intro n use
    by_cases active : keep i = true
    · simp only [inside,outside,active,root,↓reduceIte,lexical]
      cases get : declared g i n with
      | some j => exact ⟨rfl,.inr ⟨(r.member here get).1,trivial⟩⟩
      | none =>
        have outer : free (.Body i) n := by simpa [Protected,root,get] using use
        exact h 1 n outer
    have outer : free (.Body i) n := by simpa [Protected,root,active] using use
    simpa [inside,outside,active,root] using h 1 n outer
  | succ k ih =>
    intro n use
    by_cases active : keep i = true
    · simp only [inside,outside,active,root,↓reduceIte,lexical]
      cases get : declared g i n with
      | some j =>
        obtain ⟨known,uses⟩ := r.member here get
        refine ⟨rfl,.inr ⟨known,?_⟩⟩
        intro m mem
        simpa [inside,outside,active,root] using ih m (uses m mem)
      | none =>
        have outer : free (.Body i) n := by simpa [Protected,root,get] using use
        exact h (k+2) n outer
    have outer : free (.Body i) n := by simpa [Protected,root,active] using use
    simpa [inside,outside,active,root] using h (k+2) n outer

theorem Agree.child (r : Reach g keep V free) (here : V (.Body i))
    (h : Agree g V free (.Body i) p q) (uses : ∀ n, free part n → Protected g keep free i n) :
    Agree g V free part (inside g keep i p) (inside g keep i q) := by
  intro k
  cases k with
  | zero => exact trivial
  | succ k => exact fun n m => h.inner r here k n (uses n m)

theorem Correspond.allDepths (h : ∀ k, Correspond V (AtDepth g V free k) x y) :
    Correspond V (Agree g V free) x y := by
  cases x with
  | none => cases y <;> exact h 0
  | some a =>
    cases y with
    | none => exact h 0
    | some b =>
      simp only [Correspond] at h ⊢
      by_cases same : a.path = b.path
      · exact ⟨(h 0).1,.inl same⟩
      exact ⟨(h 0).1,.inr ⟨((h 0).2.resolve_left same).1,fun k =>
        ((h k).2.resolve_left same).2⟩⟩

end RustM4.HostRules
