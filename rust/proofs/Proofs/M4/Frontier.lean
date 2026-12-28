import Proofs.M4.Force
import Proofs.M4.Stack

namespace RustM4.Support

open Aeneas.Std katlang_kernel

abbrev Frontier := signature.search.Frontier

def Distinct (xs : List Assignment) : Prop :=
  xs.Pairwise fun a b => ∀ v, Extends a.values.val v → ¬ Extends b.values.val v

def Exact (xs : List Assignment) (prior : Assignment) (p : Marking → Prop) : Prop :=
  Distinct xs ∧
  ∀ v, (∃ x ∈ xs, Extends x.values.val v) ↔ Extends prior.values.val v ∧ p v

def Advances (a : Assignment) (pending : List Assignment) (answer : Option Assignment)
    (p : Marking → Prop) : Prop :=
  Exact (answer.toList ++ pending) a p ∧ (∀ b ∈ pending, holes b.values.val < holes a.values.val) ∧
    ∀ b, answer = some b → Complete b.values.val ∧ pending = []

variable {a b : Assignment} {s : Reading} {t : Frontier} {links : Slice Key}
variable {todo : List Assignment} {p : Marking → Prop}

theorem exclude (never : ∀ v, Extends a.values.val v → ¬ p v) :
    Advances a [] none p := by
  refine ⟨⟨by simp [Distinct],?_⟩,by simp,by simp⟩
  intro v
  constructor
  · simp
  exact fun ⟨fit,legal⟩ => False.elim (never v fit legal)

theorem one_more (same : ∀ v, Extends b.values.val v ↔ Extends a.values.val v ∧ p v) :
    Exact [b] a p := by
  refine ⟨by simp [Distinct],?_⟩
  simpa using same

theorem two {l r : Assignment} {i : Nat} (both : Partition a l r i)
    (all : ∀ v, Extends a.values.val v → p v) :
    Exact [l,r] a p := by
  constructor
  · simp [Distinct]
    intro v left right
    obtain ⟨low,high⟩ := both.2.2 v
    exact Bool.false_ne_true (((low.mp left).2).symm.trans (high.mp right).2)
  intro v
  obtain ⟨low,high⟩ := both.2.2 v
  have yes : Extends a.values.val v ∧ p v ↔ Extends a.values.val v :=
    ⟨And.left,fun fit => ⟨fit,all v fit⟩⟩
  rw [yes]
  cases bit : v i <;> simp [low,high,bit]

theorem pop (stack : Stack t.stack (a::todo)) :
    ∃ next, signature.search.Frontier.pop t = .ok (some a,next) ∧
      next.before = t.before ∧ Stack next.stack todo := by
  obtain ⟨v,read,tail⟩ := Stack.pop stack
  exact ⟨{t with stack := v},by simp [signature.search.Frontier.pop,read,copied],rfl,tail⟩

/-- The order on the concrete pending stack is false branch before true
branch. Popping the current node leaves every unrelated alternative intact.
The new alternatives strictly decrease the number of open questions. -/
theorem frontier (stack : Stack t.stack todo) (size : links.val.length = a.values.val.length)
    (room : ∀ k ∈ links.val, k.val < s.cells.val.length)
    (space : todo.length + 2 ≤ Usize.max)
    (live : ∀ b, t.before = some b →
      signature.search.Assignment.refuted a links s b = .ok false) :
    ∃ answer u work, signature.search.Frontier.decide t links s a = .ok (answer,u) ∧
      u.before = t.before ∧ Stack u.stack (work ++ todo) ∧
      (∀ b, answer = some b → b = a) ∧ work.length ≤ 2 ∧
      (∀ b ∈ answer.toList ++ work, b.values.val.length = a.values.val.length) ∧
      Advances a work answer (Satisfies 0 links.val s t.before.isSome a.values.val) := by
  obtain ⟨action,b,forced,width,ok⟩ := prune size room t.before.isSome
  have approve (x : Assignment) (h : t.before = some x) := live x h
  cases action with
  | Reject =>
    refine ⟨none,t,[],?_,rfl,stack,by simp,by simp,by simp,exclude ok⟩
    cases h : t.before with
    | none => simp [h] at forced; simp [signature.search.Frontier.decide,h,forced]
    | some x => simp [h] at forced; simp [signature.search.Frontier.decide,h,approve x h,forced]
  | Complete =>
    obtain ⟨same,closed,legal⟩ := ok
    subst b
    refine ⟨some a,t,[],?_,rfl,stack,by simp,by simp,by simp,one_more ?_,by simp,by simp [closed]⟩
    · cases h : t.before with
      | none => simp [h] at forced; simp [signature.search.Frontier.decide,h,forced]
      | some x => simp [h] at forced; simp [signature.search.Frontier.decide,h,approve x h,forced]
    exact fun v => ⟨fun fit => ⟨fit,legal v fit⟩,And.left⟩
  | Again =>
    obtain ⟨lt,fit⟩ := ok
    obtain ⟨u,add,more⟩ := Stack.push stack b (by omega)
    refine ⟨none,{t with stack := u},[b],?_,rfl,more,by simp,by simp,by simp [width],one_more fit,by simpa using lt,by simp⟩
    cases h : t.before with
    | none => simp [h] at forced; simp [signature.search.Frontier.decide,h,forced,add]
    | some x => simp [h] at forced; simp [signature.search.Frontier.decide,h,approve x h,forced,add]
  | Split i =>
    obtain ⟨same,first,all⟩ := ok
    subst b
    obtain ⟨j,choose,blank⟩ := choose_position links s.consulted first
    have low := fewer blank false
    have high := fewer blank true
    obtain ⟨r,l,make,partition⟩ := split_at blank
    have lengths : holes l.values.val < holes a.values.val ∧ holes r.values.val < holes a.values.val := by
      have inside := (List.getElem?_eq_some_iff.mp blank).choose
      rw [signature.search.Assignment.split,copied,bind_ok,assigned inside,bind_ok,assigned inside,
        bind_ok] at make
      cases Result.ok_injective make
      simp only [RustM3.write_val]
      omega
    obtain ⟨u,add,more⟩ := Stack.push stack r (by omega)
    obtain ⟨v,push,ready⟩ := Stack.push more l (by simp;omega)
    refine ⟨none,{t with stack := v},[l,r],?_,rfl,ready,by simp,by simp,
      by simp [partition.1,partition.2.1],two partition all,by simpa using lengths,by simp⟩
    cases h : t.before with
    | none => simp [h] at forced; simp [signature.search.Frontier.decide,h,forced,choose,make,add,push]
    | some x => simp [h] at forced; simp [signature.search.Frontier.decide,h,approve x h,forced,choose,make,add,push]

end RustM4.Support
