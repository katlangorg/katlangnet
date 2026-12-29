import Proofs.M4.RankOrder
import Relations.M4.Levels

/-! Physical and lexical levels differ at hoisted deconstructions.
Insert each holder one step after its writer. A block in a hoisted
right hand side has the same lexical parent as before but now follows
that extra step. Modules keep their original parent. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {s : scope.Scopes} {ls : List Level}

theorem Forest.of_decreasing (d : Nat → Nat)
    (next : ∀ (i : Nat) x, ls[i]? = some x → ∀ p : graph.Instance,
      x.parent = some p → p.val < ls.length ∧ d p.val < d i) : Forest ls := by
  refine ⟨fun i x get p up => (next i x get p up).1,?_⟩
  have shorter {i j} (path : Ancestor ls i j) : d j < d i := by
    induction path with
    | immediate read up => exact (next _ _ read _ up).2
    | further read up _ ih => exact lt_trans ih (next _ _ read _ up).2
  exact fun _ loop => (Nat.lt_irrefl _) (shorter loop)

namespace Placement

def Holder (g : graph.Graph) (i : Nat) : Prop :=
  ∃ k, (g.bodies.val[i]?.bind (·.assignment)) = some (.Holder k)

def Writer (g : graph.Graph) (i : Nat) (p : graph.Instance) : Prop :=
  Holder g i ∧ ∃ m ∈ g.members.val, m.body.val = i ∧ m.owner = p

/-- Conditions solely on graph members, occurrence sites and the lexical
table. There is no assumption on parent chains in the access table. -/
structure Hoisting (g : graph.Graph) (s : scope.Scopes) : Prop where
  owner : ∀ i p, Writer g i p → p.val < g.bodies.val.length ∧ ¬ Holder g p.val ∧
    ∀ q, Writer g i q → q = p
  unused : ∀ (i : Nat) l, s.levels.val[i]? = some l → Holder g i → l.ingress = none ∧ l.parent = none
  outside : ∀ (i : Nat) l, s.levels.val[i]? = some l → ∀ p, l.parent = some p → ¬ Holder g p.val
  block : ∀ (i : Nat) b l j site, g.bodies.val[i]? = some b → s.levels.val[i]? = some l →
    b.module = none → l.ingress = some (.Block j) → s.sites.val[j.val]?.join = some site →
    l.parent = some site.container ∨ ∃ p, l.parent = some p ∧ Writer g site.container.val p

private noncomputable def steps (g : graph.Graph) (h : Nat → Nat) (i : Nat) : Nat := by
  classical
  exact if present : ∃ p, Writer g i p then 2 * h present.choose.val + 1 else 2 * h i

private theorem ordinary (h : Nat → Nat) {i : Nat} (free : ¬Holder g i) :
    steps g h i = 2 * h i := by
  have absent : ¬ ∃ p, Writer g i p := fun ⟨_,w⟩ => free w.1
  simp [steps,absent]

private theorem between (form : Hoisting g s) (h : Nat → Nat) {i : Nat} {p : graph.Instance}
    (here : Writer g i p) : steps g h i = 2 * h p.val + 1 := by
  have hit : ∃ q, Writer g i q := ⟨p,here⟩
  rw [steps,dite_eq_left hit,(form.owner i p here).2.2 _ hit.choose_spec]

private theorem parent {i : Nat} {x : Level} {p : graph.Instance} (form : Hoisting g s) (h : Nat → Nat)
    (rank : ∀ (j : Nat) l, s.levels.val[j]? = some l → ∀ k, l.parent = some k →
      k.val < g.bodies.val.length ∧ h k.val < h j)
    (read : (specified g s)[i]? = some x) (edge : x.parent = some p) :
    p.val < g.bodies.val.length ∧ steps g h p.val < steps g h i := by
  rw [specified,List.getElem?_zipWith] at read
  cases b : g.bodies.val[i]? with
  | none => simp [b] at read
  | some body =>
    cases l : s.levels.val[i]? with
    | none => simp [l] at read
    | some level =>
      simp only [b,l,Option.some.injEq] at read
      subst x
      have free : ¬Holder g i := by
        intro held
        obtain ⟨off,missing⟩ := form.unused _ _ l held
        simp [placed,lexicalParent,off,missing] at edge
      rw [ordinary h free]
      have simple (up : level.parent = some p) :
          p.val < g.bodies.val.length ∧ steps g h p.val < 2 * h i := by
        obtain ⟨length,lt⟩ := rank i level l p up
        rw [ordinary h (form.outside _ _ l p up)]
        exact ⟨length,by omega⟩
      cases mod : body.module with
      | some => exact simple (by simpa [placed,mod] using edge)
      | none =>
        simp only [placed,mod,Option.isSome_none,Bool.false_eq_true,ite_false,lexicalParent] at edge
        split at edge
        · rename_i node origin
          cases site : s.sites.val[node.val]?.join with
          | none => exact simple (by simpa [site] using edge)
          | some q =>
            simp only [site,Option.some.injEq] at edge
            subst p
            rcases form.block i body level node q b l mod origin site with direct | ⟨k,up,w⟩
            · exact simple direct
            obtain ⟨_,lt⟩ := rank _ _ l _ up
            obtain ⟨_,held⟩ := w.1
            have size : q.container.val < g.bodies.val.length := by
              obtain ⟨_,get,_⟩ := Option.bind_eq_some_iff.mp held
              exact (List.getElem?_eq_some_iff.mp get).choose
            rw [between form h w]
            exact ⟨size,by omega⟩
        · exact simple edge

private theorem replaced {ms : List graph.Property} {i : Nat} {x : Level}
    (inside : ∀ p ∈ ms, p ∈ g.members.val)
    (read : (ms.foldl (owned g) ls)[i]? = some x) :
    ls[i]? = some x ∨ ∃ p, x.parent = some p ∧ Writer g i p := by
  induction ms generalizing ls with
  | nil => exact .inl read
  | cons m ms ih =>
    rcases ih (ls := owned g ls m) (fun p hit => inside p (List.mem_cons_of_mem _ hit)) read with
      eq | prior
    · rw [owned] at eq
      split at eq
      · rename_i k prev held hit
        by_cases index : m.body.val = i
        · subst i
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose] at eq
          cases Option.some.inj eq
          exact .inr ⟨m.owner,rfl,⟨k,held⟩,m,inside m (by simp),rfl,rfl⟩
        exact .inl (by simpa [index] using eq)
      exact .inl eq
    exact .inr prior

/-- A rank on lexical owners induces a forest even when a writer
contains multiple assignments and a holder contains nested blocks. -/
theorem forest (layout : Layout g s) (form : Hoisting g s) {h : Nat → Nat}
    (rank : ∀ (j : Nat) l, s.levels.val[j]? = some l → ∀ k, l.parent = some k →
      k.val < g.bodies.val.length ∧ h k.val < h j) : Forest (physical g s) := by
  obtain ⟨_,_,stored,size⟩ := construct layout
  apply Forest.of_decreasing (steps g h)
  intro i x read p edge
  rw [←stored,size]
  rcases replaced (ms := g.members.val) (ls := specified g s) (g := g)
      (fun _ hit => hit) read with original | ⟨q,up,ownedBy⟩
  · exact parent form h rank original edge
  cases Option.some.inj (up.symm.trans edge)
  obtain ⟨inside,plain,_⟩ := form.owner _ _ ownedBy
  rw [ordinary h plain,between form h ownedBy]
  exact ⟨inside,by omega⟩

theorem lexical (layout : Layout g s) (form : Hoisting g s)
    (size : s.levels.val.length = g.bodies.val.length)
    {h : graph.Instance → Nat} (rank : Ownership.Ranked s h) : Forest (physical g s) := by
  let index (i : Nat) (small : i < Usize.max) := Usize.ofNatCore i
    (by simp [Usize.max,Usize.numBits] at small ⊢; omega)
  let d (i : Nat) := if small : i < Usize.max then h (index i small) else 0
  apply forest layout form (h := d)
  intro j l read k edge
  have bound : j < s.levels.val.length := (List.getElem?_eq_some_iff.mp read).choose
  have avail : s.levels.val.length ≤ Usize.max := by simp
  have ok : j < Usize.max := by omega
  obtain ⟨lt,less⟩ := rank.link (index j ok) l read k edge
  rw [size] at lt
  have fits : k.val < Usize.max := by omega
  simp only [d,dite_eq_left ok,dite_eq_left fits]
  have eq : index k.val fits = k := UScalar.eq_of_val_eq rfl
  rw [eq]
  exact ⟨lt,less⟩

end Placement
end RustM4.Access
