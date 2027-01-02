import Proofs.M4.SourceClauseArrivalSettlement

/-! Each successful equation pays for its own answer at the key that requested it. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open signature.rounds

abbrev Credit := Nat → signature.Answer → Prop

structure Ledger (g : graph.Graph) where
  rate : Nat → Nat
  fee : Nat → Nat
  valid : Rates g rate []
  fit : ∀ keys : List Nat, keys.Nodup → total fee keys ≤ mass g

def Ledger.allows (x : Ledger g) (j : Nat) (ans : signature.Answer) : Prop :=
  let n := ans.patterns.val
  Flat g n ∨ (n < g.patterns.val.length ∧ x.rate n ≤ x.fee j)

def Ledger.Extends (x : Ledger g) (y : Ledger h) :=
  (∀ i, Flat g i → Flat h i) ∧ (∀ j a, x.allows j a → y.allows j a)

theorem Ledger.refl (x : Ledger g) : x.Extends x := ⟨fun _ => id,fun _ _ => id⟩

theorem Ledger.Extends.trans {x : Ledger a} {y : Ledger g} {z : Ledger h}
    (one : x.Extends y) (two : y.Extends z) : x.Extends z :=
  ⟨fun i p => two.1 i (one.1 i p),fun j a p => two.2 j a (one.2 j a p)⟩

def Bare (g : graph.Graph) (y : signature.System) :=
  ∀ e ∈ y.equations.val, Flat g e.own.val

theorem Ledger.Extends.bare {x : Ledger g} {z : Ledger h} {y : signature.System}
    (keep : x.Extends z) (old : Bare g y) : Bare h y := fun _ hit => keep.1 _ (old _ hit)

theorem Ledger.add (x : Ledger g) {eq : signature.Equation} {ls ans} (k : signature.Key)
    (flat : Flat g eq.own.val)
    (run : signature.shapes.compose g s eq ls = .ok (ans,h)) :
    ∃ z : Ledger h, x.Extends z ∧ z.allows k.val ans := by
  obtain ⟨u,r,step,bound⟩ := x.valid.priceAnswer run
  let f := fun i => x.fee i + if i = k.val then mass h - mass g else 0
  have fit : ∀ keys, List.Nodup keys → total f keys ≤ mass h := by
    intro keys once
    have old := x.fit keys once
    have keep : ∀ j, j ≠ k.val → f j = x.fee j := fun j ne => by simp [f,ne]
    have plus : f k.val = x.fee k.val + (mass h - mass g) := by simp [f]
    have all := (prior% SourceClauseArrivalStacks Configured.SourceClauseArrival.Nesting.update)
      keys once plus keep
    have := step.mass
    omega
  let z : Ledger h := ⟨u,f,r,fit⟩
  refine ⟨z,⟨step.flat,?_⟩,?_⟩
  · intro j a ok
    rcases ok with plain | ⟨low,small⟩
    · exact .inl (step.flat _ plain)
    exact .inr ⟨low.trans_le step.length,by
      change u _ ≤ f j
      rw [step.prior _ low]
      exact small.trans (Nat.le_add_right _ _)⟩
  obtain ⟨v,read,none⟩ := flat
  rcases bound v read none with old | ⟨low,earned⟩
  · exact .inl (by rw [old]; exact step.flat _ ⟨v,read,none⟩)
  exact .inr ⟨low,by change u _ ≤ f k.val; simp only [f,ite_true]; omega⟩

theorem Ledger.read (x : Ledger g) {r : Reading} {sys k m ans u} (valid : Bare g sys)
    (run : Reading.equation r g s sys k m = .ok (ans,h,u)) :
    ∃ z : Ledger h, x.Extends z ∧ ∀ a, ans = some a → z.allows k.val a := by
  unfold Reading.equation at run
  obtain ⟨e,at_,run⟩ := returned run
  have own := valid e (List.mem_of_getElem?
    ((prior% SourceFinalPlansChosen Configured.SourceFinalPlans.equation_read) at_))
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  swap
  · cases Result.ok_injective run
    exact ⟨x,x.refl,fun _ e => nomatch e⟩
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨x,x.refl,fun _ e => nomatch e⟩
  | some =>
    obtain ⟨⟨_,_⟩,made,run⟩ := returned run
    obtain ⟨next,more,ok⟩ := x.add k own made
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · cases Result.ok_injective run
      exact ⟨next,more,fun _ eq => by cases eq; exact ok⟩
    cases Result.ok_injective run
    exact ⟨next,more,fun _ e => nomatch e⟩

def Listed (P : Credit) (values : List (Option signature.Answer)) :=
  ∀ i a, values[i]? = some (some a) → P i a

theorem Ledger.invoice {c : signature.Selection} (x : Ledger g)
    (walks : SourceFinalSurvey.Heads c g) (ok : Listed x.allows c.answers.val) :
    Invoice g c := by
  let keys := List.range c.answers.val.length
  let f := fun j => if j ∈ keys then x.fee j else 0
  refine ⟨f,keys,?_,fun i hi => ite_eq_right hi,?_⟩
  · intro i a hit
    obtain ⟨ps,walk⟩ := walks.answers a (List.mem_of_getElem? hit)
    have h : i ∈ keys := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).choose
    have cost : ps.length = x.rate a.patterns.val := by
      obtain ⟨v,read,tree⟩ := walk.located
      have sized : Sized g (fun _ => ps.length) a.patterns.val := ⟨v,ps,read,tree,rfl⟩
      obtain ⟨_,path,eq⟩ := visits_of (ids := [a.patterns.val]) (fun i mem => by
        cases List.mem_singleton.mp mem; exact sized)
      rw [← x.valid.exact path] at eq
      simpa [total] using eq
    refine ⟨ps,walk,?_⟩
    rw [cost,show f i = x.fee i from ite_eq_left h]
    rcases ok i a hit with ⟨v,read,nil⟩ | ⟨_,paid⟩
    · exact (x.valid.flat List.prefix_rfl read nil).trans (Nat.le_add_right _ _)
    exact paid.trans (Nat.le_add_left _ _)
  rw [total,List.map_congr_left (f := f) (g := x.fee) (fun _ mem => ite_eq_left mem)]
  exact x.fit keys List.nodup_range

end RustM4.Configured.SourceClauseArrival.Nesting
