import Generated.KatlangKernel
import Proofs.Primitives

/-! The kernel cannot run the extracted functions, because `Result` is a
coinductive type and the loops are fixpoints. This file fixes a second
reading of every primitive that the kernel can run. Numbers become natural
numbers, vectors become trees and `Result` becomes `Option`, where `none`
claims nothing. Each primitive has one lemma that relates both readings. -/

namespace RustM4.SourceRuns

open Aeneas Aeneas.Std

/-! ## Relations -/

/-- A finished copy proves that the original finishes with a related value. -/
def Runs {α' α : Type} (R : α' → α → Prop) (r' : Option α') (r : Result α) : Prop :=
  ∀ a', r' = some a' → ∃ a, r = .ok a ∧ R a' a

/-- A pure value whose copy may be stuck. -/
def Part {α' α : Type} (R : α' → α → Prop) (r' : Option α') (a : α) : Prop :=
  ∀ a', r' = some a' → R a' a

/-- Functions are related pointwise. -/
def Maps {α' α β' β : Type} (R : α' → α → Prop) (S : β' → β → Prop)
    (f' : α' → β') (f : α → β) : Prop :=
  ∀ a' a, R a' a → S (f' a') (f a)

/-- A scalar is copied by its value. -/
def Num {ty : UScalarTy} (n : Nat) (x : UScalar ty) : Prop := x.val = n

inductive Opt {α' α : Type} (R : α' → α → Prop) : Option α' → Option α → Prop
  | none : Opt R none none
  | some (a' : α') (a : α) (h : R a' a) : Opt R (some a') (some a)

inductive Pair {α' α : Type} (R : α' → α → Prop) {β' β : Type} (S : β' → β → Prop) :
    α' × β' → α × β → Prop
  | mk (a' : α') (a : α) (h : R a' a) (b' : β') (b : β) (k : S b' b) : Pair R S (a',b') (a,b)

inductive Sum {α' α : Type} (R : α' → α → Prop) {β' β : Type} (S : β' → β → Prop) :
    core.result.Result α' β' → core.result.Result α β → Prop
  | Ok (a' : α') (a : α) (h : R a' a) : Sum R S (.Ok a') (.Ok a)
  | Err (b' : β') (b : β) (h : S b' b) : Sum R S (.Err b') (.Err b)

inductive Span {α' α : Type} (R : α' → α → Prop) :
    core.ops.range.Range α' → core.ops.range.Range α → Prop
  | mk (a' : α') (a : α) (h : R a' a) (b' : α') (b : α) (k : R b' b) : Span R ⟨a',b'⟩ ⟨a,b⟩

inductive Items {α' α : Type} (R : α' → α → Prop) : List α' → List α → Prop
  | nil : Items R [] []
  | cons (a' : α') (a : α) (h : R a' a) (l' : List α') (l : List α) (t : Items R l' l) :
      Items R (a' :: l') (a :: l)

/-! ## Trees -/

/-- A sequence. A node stores the size of its left side. -/
inductive Tree (α : Type) where
  | nil
  | leaf (x : α)
  | node (h : Nat) (l r : Tree α)

/-- The copy of a vector, a slice and an array. -/
structure Vect (α : Type) where
  len : Nat
  root : Tree α

section

variable {α β : Type}

noncomputable def Tree.get (t : Tree α) : Nat → Option α :=
  @Tree.rec α (fun _ => Nat → Option α) (fun _ => none) (fun x _ => some x)
    (fun h _ _ gl gr i => @Bool.rec (fun _ => Option α) (gl i) (gr (Nat.sub i h)) (Nat.ble h i)) t

noncomputable def Tree.setK (t : Tree α) : Nat → α → (Tree α → β) → β :=
  @Tree.rec α (fun _ => Nat → α → (Tree α → β) → β) (fun _ _ k => k .nil) (fun _ _ x k => k (.leaf x))
    (fun h l r sl sr i x k => @Bool.rec (fun _ => β) (sl i x (fun n => k (.node h n r)))
      (sr (Nat.sub i h) x (fun n => k (.node h l n))) (Nat.ble h i)) t

noncomputable def Tree.pushK (t : Tree α) : Nat → α → (Tree α → β) → β :=
  @Tree.rec α (fun _ => Nat → α → (Tree α → β) → β) (fun _ x k => k (.leaf x))
    (fun y _ x k => k (.node 1 (.leaf y) (.leaf x)))
    (fun h l r _ pr n x k => @Bool.rec (fun _ => β) (pr (Nat.sub n h) x (fun m => k (.node h l m)))
      (k (.node n (.node h l r) (.leaf x))) (Nat.beq n (Nat.add h h))) t

noncomputable def Tree.flat (t : Tree α) : List α → List α :=
  @Tree.rec α (fun _ => List α → List α) (fun k => k) (fun x k => x :: k)
    (fun _ _ _ fl fr k => fl (fr k)) t

noncomputable def Vect.empty : Vect α := ⟨0,.nil⟩

noncomputable def Vect.get (v : Vect α) (i : Nat) : Option α :=
  @Vect.rec α (fun _ => Option α) (fun len root =>
    @Bool.rec (fun _ => Option α) none (root.get i) (Nat.ble (Nat.succ i) len)) v

noncomputable def Vect.set (v : Vect α) (i : Nat) (o : Option α) : Vect α :=
  @Option.rec α (fun _ => Vect α) v (fun x => @Vect.rec α (fun _ => Vect α) (fun len root =>
    @Bool.rec (fun _ => Vect α) ⟨len,root⟩ (root.setK i x (fun t => ⟨len,t⟩))
      (Nat.ble (Nat.succ i) len)) v) o

noncomputable def Vect.push (v : Vect α) (x : α) : Option (Vect α) :=
  @Vect.rec α (fun _ => Option (Vect α)) (fun len root =>
    @Bool.rec (fun _ => Option (Vect α)) none (root.pushK len x (fun t => some ⟨Nat.succ len,t⟩))
      (Nat.ble (Nat.succ len) 4294967295)) v

noncomputable def Vect.items (v : Vect α) : List α := v.root.flat []

/-- Build a vector from a list by pushing in order. -/
noncomputable def Tree.fill (l : List α) : Nat → Tree α → (Nat → Tree α → β) → β :=
  @List.rec α (fun _ => Nat → Tree α → (Nat → Tree α → β) → β) (fun n t k => k n t)
    (fun x _ go n t k => t.pushK n x (fun s => go (Nat.succ n) s k)) l

noncomputable def Vect.of (l : List α) : Vect α := Tree.fill l 0 .nil Vect.mk

end

/-! ## Trees hold lists -/

inductive Holds {α : Type} : Tree α → List α → Prop
  | nil : Holds .nil []
  | leaf (x : α) : Holds (.leaf x) [x]
  | node (l r : Tree α) (a b : List α) (hl : Holds l a) (hr : Holds r b) :
      Holds (.node a.length l r) (a ++ b)

section

variable {α β : Type}

theorem Holds.get {t : Tree α} {l : List α} (h : Holds t l) :
    ∀ i, i < l.length → t.get i = l[i]? := by
  induction h with
  | nil => intro i hi; exact absurd hi (by simp)
  | leaf x => intro i hi; have : i = 0 := by simpa using hi
              subst this; rfl
  | node l r a b _ _ ia ib =>
    intro i hi
    change @Bool.rec (fun _ => Option α) (l.get i) (r.get (i - a.length)) (Nat.ble a.length i) = _
    cases c : Nat.ble a.length i with
    | false =>
      have lt : i < a.length := by
        have := Nat.ble_eq (x := a.length) (y := i); simp only [c] at this; simpa using this
      simpa [List.getElem?_append, lt] using ia i lt
    | true =>
      have le : a.length ≤ i := Nat.le_of_ble_eq_true c
      have := ib (i - a.length) (by simp at hi; omega)
      simpa [List.getElem?_append, Nat.not_lt.mpr le] using this

theorem Holds.setK {t : Tree α} {l : List α} (h : Holds t l) :
    ∀ i x (k : Tree α → β), i < l.length → ∃ s, t.setK i x k = k s ∧ Holds s (l.set i x) := by
  induction h with
  | nil => intro i x k hi; exact absurd hi (by simp)
  | leaf y => intro i x k hi; have : i = 0 := by simpa using hi
              subst this; exact ⟨_,rfl,.leaf x⟩
  | node l r a b hl hr ia ib =>
    intro i x k hi
    change ∃ s, @Bool.rec (fun _ => β) (l.setK i x (fun n => k (.node a.length n r)))
      (r.setK (i - a.length) x (fun n => k (.node a.length l n))) (Nat.ble a.length i) = _ ∧ _
    cases c : Nat.ble a.length i with
    | false =>
      have lt : i < a.length := by
        have := Nat.ble_eq (x := a.length) (y := i); simp only [c] at this; simpa using this
      obtain ⟨s,e,hs⟩ := ia i x (fun n => k (.node a.length n r)) lt
      refine ⟨_,e,?_⟩
      have := Holds.node s r _ b hs hr
      rw [List.length_set] at this
      rwa [List.set_append_left _ _ lt]
    | true =>
      have le : a.length ≤ i := Nat.le_of_ble_eq_true c
      obtain ⟨s,e,hs⟩ := ib (i - a.length) x (fun n => k (.node a.length l n)) (by simp at hi; omega)
      refine ⟨_,e,?_⟩
      rw [List.set_append_right _ _ le]
      exact .node l s a _ hl hs

theorem Holds.pushK {t : Tree α} {l : List α} (h : Holds t l) :
    ∀ x (k : Tree α → β), ∃ s, t.pushK l.length x k = k s ∧ Holds s (l ++ [x]) := by
  induction h with
  | nil => intro x k; exact ⟨_,rfl,.leaf x⟩
  | leaf y => intro x k; exact ⟨_,rfl,.node (.leaf y) (.leaf x) [y] [x] (.leaf y) (.leaf x)⟩
  | node l r a b hl hr _ ib =>
    intro x k
    change ∃ s, @Bool.rec (fun _ => β)
      (r.pushK ((a ++ b).length - a.length) x (fun m => k (.node a.length l m)))
      (k (.node (a ++ b).length (.node a.length l r) (.leaf x)))
      (Nat.beq (a ++ b).length (a.length + a.length)) = _ ∧ _
    cases Nat.beq (a ++ b).length (a.length + a.length) with
    | false =>
      have e : (a ++ b).length - a.length = b.length := by simp
      rw [e]
      obtain ⟨s,e,hs⟩ := ib x (fun m => k (.node a.length l m))
      refine ⟨_,e,?_⟩
      rw [List.append_assoc]
      exact .node l s a _ hl hs
    | true => exact ⟨_,rfl,.node _ _ _ [x] (.node l r a b hl hr) (.leaf x)⟩

theorem Holds.flat {t : Tree α} {l : List α} (h : Holds t l) : ∀ k, t.flat k = l ++ k := by
  induction h with
  | nil => intro k; rfl
  | leaf x => intro k; rfl
  | node l r a b _ _ ia ib =>
    intro k
    change l.flat (r.flat k) = _
    rw [ib,ia,List.append_assoc]

theorem Holds.fill (l : List α) : ∀ {t : Tree α} {a : List α}, Holds t a →
    ∀ k : Nat → Tree α → β, ∃ s, Tree.fill l a.length t k = k (a ++ l).length s ∧ Holds s (a ++ l) := by
  induction l with
  | nil => intro t a h k; exact ⟨t,by rw [List.append_nil]; rfl,by rwa [List.append_nil]⟩
  | cons x l ih =>
    intro t a h k
    change ∃ s, t.pushK a.length x (fun s => Tree.fill l (Nat.succ a.length) s k) = _ ∧ _
    obtain ⟨s,e,hs⟩ := h.pushK x (fun s => Tree.fill l (Nat.succ a.length) s k)
    have := ih hs k
    rw [List.length_append,List.append_assoc] at this
    rw [e]
    exact this

end

/-! ## Vectors -/

/-- The tree holds related items, and the stored length is right. -/
def Lists {α' α : Type} (R : α' → α → Prop) (v' : Vect α') (l : List α) : Prop :=
  ∃ l', Holds v'.root l' ∧ v'.len = l'.length ∧ Items R l' l

def Vec {α' α : Type} (R : α' → α → Prop) (v' : Vect α') (v : alloc.vec.Vec α) : Prop :=
  Lists R v' v.val

def Slc {α' α : Type} (R : α' → α → Prop) (v' : Vect α') (v : Slice α) : Prop :=
  Lists R v' v.val

def Arr {α' α : Type} (R : α' → α → Prop) {n : Usize} (v' : Vect α') (v : Array α n) : Prop :=
  Lists R v' v.val

/-- An iterator is copied by the items that are still to come. -/
def Rest {α' α : Type} (R : α' → α → Prop) (l' : List α') (it : core.slice.iter.Iter α) : Prop :=
  Items R l' (it.slice.val.drop it.i)

inductive Counted {ι' ι : Type} (R : ι' → ι → Prop) :
    ι' × Nat → core.iter.adapters.enumerate.Enumerate ι → Prop
  | mk (i' : ι') (i : ι) (h : R i' i) (n : Nat) (c : Usize) (k : c.val = n) : Counted R (i',n) ⟨i,c⟩

section

variable {α' α : Type} {R : α' → α → Prop}

theorem Items.length {l' : List α'} {l : List α} (h : Items R l' l) : l'.length = l.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => simp [ih]

theorem Items.get {l' : List α'} {l : List α} (h : Items R l' l) :
    ∀ i : Nat, Opt R l'[i]? l[i]? := by
  induction h with
  | nil => intro i; simpa using Opt.none
  | cons a' a h l' l _ ih =>
    intro i
    cases i with
    | zero => simpa using Opt.some a' a h
    | succ i => simpa using ih i

theorem Items.set {l' : List α'} {l : List α} (h : Items R l' l) {x' : α'} {x : α} (hx : R x' x) :
    ∀ i : Nat, Items R (l'.set i x') (l.set i x) := by
  induction h with
  | nil => intro i; simpa using Items.nil
  | cons a' a h l' l t ih =>
    intro i
    cases i with
    | zero => exact .cons _ _ hx _ _ t
    | succ i => exact .cons _ _ h _ _ (ih i)

theorem Items.append {l' : List α'} {l : List α} (h : Items R l' l) {m' : List α'} {m : List α}
    (k : Items R m' m) : Items R (l' ++ m') (l ++ m) := by
  induction h with
  | nil => exact k
  | cons a' a h l' l _ ih => exact .cons _ _ h _ _ ih

theorem Items.drop {l' : List α'} {l : List α} (h : Items R l' l) :
    ∀ i : Nat, Items R (l'.drop i) (l.drop i) := by
  induction h with
  | nil => intro i; simpa using Items.nil
  | cons a' a h l' l t ih =>
    intro i
    cases i with
    | zero => exact .cons _ _ h _ _ t
    | succ i => exact ih i

theorem Items.take {l' : List α'} {l : List α} (h : Items R l' l) :
    ∀ i : Nat, Items R (l'.take i) (l.take i) := by
  induction h with
  | nil => intro i; simpa using Items.nil
  | cons a' a h l' l t ih =>
    intro i
    cases i with
    | zero => exact .nil
    | succ i => exact .cons _ _ h _ _ (ih i)

theorem Lists.length {v' : Vect α'} {l : List α} (h : Lists R v' l) : l.length = v'.len := by
  obtain ⟨l',_,e,i⟩ := h
  rw [e,i.length]

theorem Lists.empty : Lists R (Vect.empty : Vect α') ([] : List α) := ⟨[],.nil,rfl,.nil⟩

theorem Lists.items {v' : Vect α'} {l : List α} (h : Lists R v' l) : Items R v'.items l := by
  obtain ⟨l',a,_,i⟩ := h
  unfold Vect.items
  rw [a.flat,List.append_nil]
  exact i

theorem Lists.of {l' : List α'} {l : List α} (h : Items R l' l) : Lists R (Vect.of l') l := by
  obtain ⟨s,e,hs⟩ := Holds.fill (β := Vect α') l' (t := .nil) (a := []) .nil Vect.mk
  have e' : Vect.of l' = ⟨l'.length,s⟩ := by unfold Vect.of; simpa using e
  rw [e']
  exact ⟨l',by simpa using hs,rfl,h⟩

theorem Lists.get {v' : Vect α'} {l : List α} (h : Lists R v' l) (i : Nat) : Opt R (v'.get i) l[i]? := by
  obtain ⟨len,root⟩ := v'
  obtain ⟨l',a,e,t⟩ := h
  change Opt R (@Bool.rec (fun _ => Option α') none (root.get i) (Nat.ble (i + 1) len)) _
  simp only at a e
  cases c : Nat.ble (i + 1) len with
  | false =>
    have : ¬ i + 1 ≤ len := by intro h; rw [Nat.ble_eq_true_of_le h] at c; cases c
    have : l[i]? = none := by rw [List.getElem?_eq_none_iff,← t.length]; omega
    rw [this]; exact .none
  | true =>
    have : i + 1 ≤ len := Nat.le_of_ble_eq_true c
    have := a.get i (by omega)
    change Opt R (root.get i) _
    rw [this]
    exact t.get i

theorem Lists.set {v' : Vect α'} {l : List α} (h : Lists R v' l) (i : Nat) {x' : α'} {x : α}
    (hx : R x' x) : Lists R (v'.set i (some x')) (l.set i x) := by
  obtain ⟨len,root⟩ := v'
  obtain ⟨l',a,e,t⟩ := h
  change Lists R (@Bool.rec (fun _ => Vect α') ⟨len,root⟩ (root.setK i x' (fun t => ⟨len,t⟩))
    (Nat.ble (i + 1) len)) _
  simp only at a e
  cases c : Nat.ble (i + 1) len with
  | false =>
    have : ¬ i + 1 ≤ len := by intro h; rw [Nat.ble_eq_true_of_le h] at c; cases c
    have : l.set i x = l := List.set_eq_of_length_le (by rw [← t.length]; omega)
    rw [this]; exact ⟨l',a,e,t⟩
  | true =>
    have : i + 1 ≤ len := Nat.le_of_ble_eq_true c
    obtain ⟨s,q,hs⟩ := a.setK i x' (fun t => (⟨len,t⟩ : Vect α')) (by omega)
    change Lists R (root.setK i x' (fun t => ⟨len,t⟩)) _
    rw [q]
    exact ⟨_,hs,by simp [e],t.set hx i⟩

theorem Lists.push {v' w : Vect α'} {l : List α} (h : Lists R v' l) {x' : α'} {x : α} (hx : R x' x)
    (e : v'.push x' = some w) : l.length + 1 ≤ 4294967295 ∧ Lists R w (l ++ [x]) := by
  obtain ⟨len,root⟩ := v'
  obtain ⟨l',a,q,t⟩ := h
  change @Bool.rec (fun _ => Option (Vect α')) none
    (root.pushK len x' (fun t => some ⟨Nat.succ len,t⟩)) (Nat.ble (len + 1) 4294967295) = _ at e
  simp only at a q
  cases c : Nat.ble (len + 1) 4294967295 with
  | false => rw [c] at e; cases e
  | true =>
    have le : len + 1 ≤ 4294967295 := Nat.le_of_ble_eq_true c
    rw [c] at e
    obtain ⟨s,r,hs⟩ := a.pushK x' (fun t => some (⟨Nat.succ len,t⟩ : Vect α'))
    rw [← q] at r
    have e := r.symm.trans e
    cases e
    exact ⟨by rw [← t.length]; omega,_,hs,by simp [q],t.append (.cons _ _ hx _ _ .nil)⟩

end

/-! ## Steps of `Result` -/

section

variable {α' α β' β γ' γ : Type} {R : α' → α → Prop} {S : β' → β → Prop} {T : γ' → γ → Prop}

theorem runs_ok (R : α' → α → Prop) (a' : α') (a : α) (h : R a' a) : Runs R (some a') (.ok a) := by
  intro b e; cases e; exact ⟨a,rfl,h⟩

theorem runs_lift (R : α' → α → Prop) (a' : α') (a : α) (h : R a' a) :
    Runs R (some a') (lift a) := runs_ok R a' a h

theorem runs_none (R : α' → α → Prop) (r : Result α) : Runs R none r := by
  intro b e; cases e

theorem runs_bind (R : α' → α → Prop) (S : β' → β → Prop) (m' : Option α') (m : Result α)
    (h : Runs R m' m) (k' : α' → Option β') (k : α → Result β) (t : Maps R (Runs S) k' k) :
    Runs S (@Option.rec α' (fun _ => Option β') none k' m') (Std.bind m k) := by
  intro b e
  cases m' with
  | none => cases e
  | some a' =>
    obtain ⟨a,q,r⟩ := h a' rfl
    obtain ⟨b1,q1,r1⟩ := t a' a r b e
    exact ⟨b1,by rw [q,bind_ok,q1],r1⟩

/-- A stuck pure value stops the copy only. -/
theorem runs_let (R : α' → α → Prop) (S : β' → β → Prop) (m' : Option α') (a : α)
    (h : Part R m' a) (k' : α' → Option β') (k : α → Result β) (t : Maps R (Runs S) k' k) :
    Runs S (@Option.rec α' (fun _ => Option β') none k' m') (k a) := by
  intro b e
  cases m' with
  | none => cases e
  | some a' => exact t a' a (h a' rfl) b e

theorem maps_uncurry (R : α' → α → Prop) (S : β' → β → Prop) (T : γ' → γ → Prop)
    (k' : α' → β' → γ') (k : α → β → γ) (t : Maps R (Maps S T) k' k) :
    Maps (Pair R S) T (fun p' => @Prod.rec α' β' (fun _ => γ') k' p') (uncurry k) := by
  intro p' p h
  cases h with
  | mk a' a h b' b k => exact t a' a h b' b k

theorem step_ite (T : γ' → γ → Prop) (c' : Bool) (c : Prop) (inst : Decidable c) (h : c' = true ↔ c)
    (a' : γ') (a : γ) (ha : T a' a) (b' : γ') (b : γ) (hb : T b' b) :
    T (@Bool.rec (fun _ => γ') b' a' c') (@ite γ c inst a b) := by
  cases c' with
  | false => have : ¬ c := fun q => by cases h.mpr q
             rw [ite_eq_right this]; exact hb
  | true => rw [ite_eq_left (h.mp rfl)]; exact ha

/-- The test that a match on a number makes. -/
theorem step_literal (T : γ' → γ → Prop) {δ : Type} (x y : δ) (c' : Bool) (inst : Decidable (x = y))
    (h : c' = true ↔ x = y) (a' : γ') (a : γ) (ha : T a' a) (b' : γ') (b : γ) (hb : T b' b) :
    T (@Bool.rec (fun _ => γ') b' a' c')
      (@dite γ (x = y) inst (fun e => @Eq.ndrec_symm δ y (fun _ => γ) a x e) (fun _ => b)) := by
  cases c' with
  | false => have : ¬ x = y := fun q => by cases h.mpr q
             rw [dite_eq_right this]; exact hb
  | true => have e : x = y := h.mp rfl
            subst e
            rw [dite_eq_left rfl]; exact ha

theorem step_fix {b' : β'} {a b : β} (S : β' → β → Prop) (e : a = b) (h : S b' b) : S b' a := e ▸ h

theorem step_bool (T : γ' → γ → Prop) (c' c : Bool) (h : c' = c)
    (b' : γ') (b : γ) (hb : T b' b) (a' : γ') (a : γ) (ha : T a' a) :
    T (@Bool.rec (fun _ => γ') b' a' c') (@Bool.rec (fun _ => γ) b a c) := by
  subst h; cases c' <;> assumption

end

/-! ## Conditions -/

section

variable {ty : UScalarTy}

theorem test_true (a' a : Bool) (h : a' = a) : a' = true ↔ a = true := by rw [h]
theorem test_false (a' a : Bool) (h : a' = a) : (!a') = true ↔ a = false := by
  subst h; cases a' <;> simp
theorem test_bools (a' a b' b : Bool) (h : a' = a) (k : b' = b) : (a' == b') = true ↔ a = b := by
  subst h; subst k; simp
theorem test_not (c' : Bool) (c : Prop) (h : c' = true ↔ c) : (!c') = true ↔ ¬ c := by
  rw [← h]; cases c' <;> simp
theorem test_eq (a' : Nat) (a : UScalar ty) (h : a.val = a') (b' : Nat) (b : UScalar ty)
    (k : b.val = b') : Nat.beq a' b' = true ↔ a = b := by
  rw [Nat.beq_eq,← h,← k]
  constructor
  · intro e; cases a; cases b; congr 1; exact BitVec.eq_of_toNat_eq e
  · intro e; rw [e]
theorem test_lt (a' : Nat) (a : UScalar ty) (h : a.val = a') (b' : Nat) (b : UScalar ty)
    (k : b.val = b') : Nat.ble (Nat.succ a') b' = true ↔ a < b := by
  rw [Nat.ble_eq,← h,← k]; exact Iff.rfl
theorem test_gt (a' : Nat) (a : UScalar ty) (h : a.val = a') (b' : Nat) (b : UScalar ty)
    (k : b.val = b') : Nat.ble (Nat.succ b') a' = true ↔ a > b := test_lt b' b k a' a h
theorem test_le (a' : Nat) (a : UScalar ty) (h : a.val = a') (b' : Nat) (b : UScalar ty)
    (k : b.val = b') : Nat.ble a' b' = true ↔ a ≤ b := by
  rw [Nat.ble_eq,← h,← k]; exact Iff.rfl
theorem test_ge (a' : Nat) (a : UScalar ty) (h : a.val = a') (b' : Nat) (b : UScalar ty)
    (k : b.val = b') : Nat.ble b' a' = true ↔ a ≥ b := test_le b' b k a' a h

theorem bool_bne (a' : Nat) (a : UScalar ty) (h : a.val = a') (b' : Nat) (b : UScalar ty)
    (k : b.val = b') : (!Nat.beq a' b') = (a != b) := by
  have t := test_eq a' a h b' b k
  unfold bne
  congr 1
  cases q : Nat.beq a' b' with
  | false => exact (beq_eq_false_iff_ne.mpr fun e => by rw [t.mpr e] at q; cases q).symm
  | true => exact (beq_iff_eq.mpr (t.mp q)).symm

theorem bool_decide (c' : Bool) (c : Prop) (inst : Decidable c) (h : c' = true ↔ c) :
    c' = @decide c inst := by
  cases c' with
  | false => have : ¬ c := fun q => by cases h.mpr q
             rw [decide_eq_false this]
  | true => rw [decide_eq_true (h.mp rfl)]

theorem bool_not (a' a : Bool) (h : a' = a) : (!a') = !a := by rw [h]
theorem bool_and (a' a : Bool) (h : a' = a) (b' b : Bool) (k : b' = b) : (a' && b') = (a && b) := by rw [h,k]
theorem bool_or (a' a : Bool) (h : a' = a) (b' b : Bool) (k : b' = b) : (a' || b') = (a || b) := by rw [h,k]

end

/-! ## Primitives

The copy of a primitive `f` is `f'`, and `f_same` relates both. -/

section

variable {α' α : Type}

/-! ### Options and pairs -/

noncomputable def isSome (o : Option α) : Bool := @Option.rec α (fun _ => Bool) false (fun _ => true) o
noncomputable def isNone (o : Option α) : Bool := @Option.rec α (fun _ => Bool) true (fun _ => false) o

theorem isSome_same (R : α' → α → Prop) (o' : Option α') (o : Option α) (h : Opt R o' o) :
    isSome o' = core.option.Option.is_some o := by cases h <;> rfl
theorem isNone_same (R : α' → α → Prop) (o' : Option α') (o : Option α) (h : Opt R o' o) :
    isNone o' = core.option.Option.is_none o := by cases h <;> rfl

theorem replace_same (R : α' → α → Prop) (a' : α') (a : α) (h : R a' a) (b' : α') (b : α) (k : R b' b) :
    Pair R R (a',b') (core.mem.replace a b) := .mk a' a h b' b k

/-! ### Vectors and slices -/

variable (R : α' → α → Prop)

theorem vec_new : Vec R Vect.empty (alloc.vec.Vec.new α) := by
  change Lists R _ (alloc.vec.Vec.new α).val
  rw [alloc.vec.Vec.new,alloc.vec.Vec.from_val]; exact .empty
theorem vec_with (n' : Nat) (n : Usize) (_ : Num n' n) :
    Vec R Vect.empty (alloc.vec.Vec.with_capacity α n) := vec_new R
theorem vec_len (v' : Vect α') (v : alloc.vec.Vec α) (h : Vec R v' v) :
    Num v'.len (alloc.vec.Vec.len v) := Lists.length h
theorem vec_isEmpty (v' : Vect α') (v : alloc.vec.Vec α) (h : Vec R v' v) :
    Runs Eq (some (Nat.beq v'.len 0)) (alloc.vec.Vec.is_empty v) := by
  refine runs_ok Eq _ _ ?_
  have := Lists.length h
  have e : v.length = v'.len := this
  rw [e]
  cases v'.len <;> rfl
theorem vec_deref (v' : Vect α') (v : alloc.vec.Vec α) (h : Vec R v' v) :
    Slc R v' (alloc.vec.Vec.deref v) := by
  change Lists R _ (alloc.vec.Vec.deref v).val
  rw [alloc.vec.Vec.deref,Slice.from_val]; exact h
theorem vec_derefMut (v' : Vect α') (v : alloc.vec.Vec α) (h : Vec R v' v) :
    Pair (Slc R) (Maps (Slc R) (Vec R)) (v',fun s => s) (alloc.vec.Vec.deref_mut v) :=
  @Pair.mk _ _ (Slc R) _ _ (Maps (Slc R) (Vec R)) v' v.slice h (fun s => s) (fun s => {slice := s})
    fun _ _ k => k

theorem setOpt_none (l : List α) : ∀ i, l.set_opt i none = l := by
  induction l with
  | nil => intro i; exact List.set_opt_nil i none
  | cons a l ih =>
    intro i
    cases i with
    | zero => exact List.set_opt_zero_cons a l none
    | succ i => rw [List.set_opt_cons_nzero' a l _ none (Nat.succ_pos i)]; exact congrArg _ (ih i)

theorem setOpt_some (l : List α) (x : α) : ∀ i, l.set_opt i (some x) = l.set i x := by
  induction l with
  | nil => intro i; exact List.set_opt_nil i (some x)
  | cons a l ih =>
    intro i
    cases i with
    | zero => exact List.set_opt_zero_cons a l (some x)
    | succ i => rw [List.set_opt_cons_nzero' a l _ _ (Nat.succ_pos i)]; exact congrArg _ (ih i)

theorem usize_room {n : Nat} (h : n ≤ 4294967295) : n ≤ Usize.max := by
  rcases Usize.bounds_eq with e | e <;> rw [e]
  · rw [U32.max_eq]; exact h
  · rw [U64.max_eq]; omega

theorem vec_push (v' : Vect α') (v : alloc.vec.Vec α) (h : Vec R v' v) (x' : α') (x : α) (hx : R x' x) :
    Runs (Vec R) (v'.push x') (alloc.vec.Vec.push v x) := by
  intro w e
  obtain ⟨le,k⟩ := Lists.push h hx e
  have := usize_room le
  obtain ⟨u,q,r⟩ := RustM2.push v x (by omega)
  refine ⟨u,q,?_⟩
  change Lists R w u.val
  rw [r]; exact k

theorem slice_len (v' : Vect α') (v : Slice α) (h : Slc R v' v) : Num v'.len (Slice.len v) :=
  Lists.length h
theorem slice_isEmpty (v' : Vect α') (v : Slice α) (h : Slc R v' v) :
    Runs Eq (some (Nat.beq v'.len 0)) (core.slice.Slice.is_empty v) := by
  refine runs_ok Eq _ _ ?_
  have := Lists.length h
  have e : v.length = v'.len := this
  rw [e]
  cases v'.len <;> rfl

theorem slice_get (v' : Vect α') (v : Slice α) (h : Slc R v' v) (i' : Nat) (i : Usize) (k : Num i' i) :
    Runs (Opt R) (some (v'.get i'))
      (core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) v i) := by
  refine runs_ok (Opt R) _ _ ?_
  cases k; exact Lists.get h i.val

theorem slice_getMut (v' : Vect α') (v : Slice α) (h : Slc R v' v) (i' : Nat) (i : Usize)
    (k : Num i' i) :
    Runs (Pair (Opt R) (Maps (Opt R) (Slc R))) (some (v'.get i',fun o => v'.set i' o))
      (core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) v i) := by
  refine runs_ok (Pair (Opt R) (Maps (Opt R) (Slc R))) _ _ (.mk _ _ ?_ _ _ ?_)
  · cases k; exact Lists.get h i.val
  · cases k
    intro o' o t
    change Lists R _ (Slice.set_opt v i o).val
    rw [Slice.set_opt,Slice.from_val]
    cases t with
    | none => rw [setOpt_none]; exact h
    | some a' a r => rw [setOpt_some]; exact Lists.set h i.val r

/-- A part of a slice is built again. The program only cuts short texts. -/
noncomputable def cut (v : Vect α) (r : core.ops.range.Range Nat) : Option (Vect α) :=
  @core.ops.range.Range.rec Nat (fun _ => Option (Vect α)) (fun a b =>
    @Bool.rec (fun _ => Option (Vect α)) none
      (@Bool.rec (fun _ => Option (Vect α)) none
        (some (Vect.of ((v.items.drop a).take (Nat.sub b a)))) (Nat.ble b v.len)) (Nat.ble a b)) r

theorem slice_cut (v' : Vect α') (v : Slice α) (h : Slc R v' v)
    (r' : core.ops.range.Range Nat) (r : core.ops.range.Range Usize) (k : Span Num r' r) :
    Runs (Opt (Slc R)) (some (cut v' r'))
      (core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice α) v r) := by
  cases k with
  | mk a' a ha b' b hb =>
    cases ha; cases hb
    have len : v.val.length = v'.len := Lists.length h
    change Runs _ (some (@Bool.rec (fun _ => Option (Vect α')) none
      (@Bool.rec (fun _ => Option (Vect α')) none
        (some (Vect.of ((v'.items.drop a.val).take (b.val - a.val)))) (Nat.ble b.val v'.len))
        (Nat.ble a.val b.val)))
      (if a ≤ b ∧ b.val ≤ v.length then
        Result.ok (some (Slice.from (v.val.slice a.val b.val) _)) else Result.ok none)
    cases c : Nat.ble a.val b.val with
    | false =>
      have : ¬ (a ≤ b ∧ b.val ≤ v.length) := fun t => by
        have t : a.val ≤ b.val := t.1
        rw [Nat.ble_eq_true_of_le t] at c; cases c
      rw [ite_eq_right this]; exact runs_ok (Opt (Slc R)) _ _ .none
    | true =>
      cases d : Nat.ble b.val v'.len with
      | false =>
        have : ¬ (a ≤ b ∧ b.val ≤ v.length) := fun t => by
          have t : b.val ≤ v.val.length := t.2
          rw [len] at t; rw [Nat.ble_eq_true_of_le t] at d; cases d
        rw [ite_eq_right this]; exact runs_ok (Opt (Slc R)) _ _ .none
      | true =>
        have : a ≤ b ∧ b.val ≤ v.length := by
          refine ⟨Nat.le_of_ble_eq_true c,?_⟩
          have := Nat.le_of_ble_eq_true d
          rw [← len] at this; exact this
        rw [ite_eq_left this]
        refine runs_ok (Opt (Slc R)) _ _ (.some _ _ ?_)
        change Lists R _ (Slice.from _ _).val
        rw [Slice.from_val]
        have := ((Lists.items h).drop a.val).take (b.val - a.val)
        rw [List.slice]
        exact Lists.of (by simpa [List.take_drop] using this)

/-! ### Arrays -/

theorem array_empty : Arr R Vect.empty (Aeneas.Std.Array.empty α) := by
  change Lists R _ (Aeneas.Std.Array.empty α).val
  rw [show (Aeneas.Std.Array.empty α).val = [] from by simp [Aeneas.Std.Array.empty]]; exact .empty
theorem array_make (n : Usize) (l' : List α') (l : List α) (h : Items R l' l) (e : l.length = n.val) :
    Arr R (Vect.of l') (Aeneas.Std.Array.make n l e) := by
  change Lists R _ (Aeneas.Std.Array.make n l e).val
  rw [Aeneas.Std.Array.make_val]; exact .of h
theorem array_slice {n : Usize} (v' : Vect α') (v : Array α n) (h : Arr R v' v) :
    Slc R v' (Array.to_slice v) := by
  change Lists R _ (Array.to_slice v).val
  rw [Array.to_slice,Slice.from_val]; exact h

/-! ### Iterators -/

theorem slice_iter (v' : Vect α') (v : Slice α) (h : Slc R v' v) :
    Runs (Rest R) (some v'.items) (core.slice.Slice.iter v) :=
  runs_ok (Rest R) _ _ (by change Items R _ (v.val.drop 0); rw [List.drop_zero]; exact Lists.items h)
theorem slice_into (v' : Vect α') (v : Slice α) (h : Slc R v' v) :
    Runs (Rest R) (some v'.items)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter v) :=
  slice_iter R v' v h

noncomputable def next (l : List α) : Option (Option α × List α) :=
  @List.rec α (fun _ => Option (Option α × List α)) (some (none,[])) (fun x l _ => some (some x,l)) l

theorem iter_next (l' : List α') (it : core.slice.iter.Iter α) (h : Rest R l' it) :
    Runs (Pair (Opt R) (Rest R)) (next l') (core.slice.iter.IteratorSliceIter.next it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  unfold Rest at h
  split
  · next c =>
    have c : it.i < it.slice.val.length := c
    rw [List.drop_eq_getElem_cons c] at h
    cases h with
    | cons a' a r l' l t => exact runs_ok (Pair (Opt R) (Rest R)) _ _ (.mk _ _ (.some _ _ r) _ _ t)
  · next c =>
    have c : ¬ it.i < it.slice.val.length := c
    have e := List.drop_eq_nil_of_le (Nat.not_lt.mp c)
    rw [e] at h
    cases h
    exact runs_ok (Pair (Opt R) (Rest R)) _ _ (.mk _ _ .none _ _ (by unfold Rest; rw [e]; exact .nil))

theorem iter_enumerate {ι' ι : Type} (S : ι' → ι → Prop) (i' : ι') (i : ι) (h : S i' i)
    (inst : core.iter.traits.iterator.Iterator ι α) :
    Runs (Counted S) (some (i',0)) (core.iter.traits.iterator.Iterator.enumerate.trait_default inst i) :=
  runs_ok (Counted S) _ _ (.mk _ _ h _ _ rfl)

noncomputable def nextCounted (p : List α × Nat) : Option (Option (Nat × α) × (List α × Nat)) :=
  @Prod.rec (List α) Nat (fun _ => Option (Option (Nat × α) × (List α × Nat))) (fun l n =>
    @List.rec α (fun _ => Option (Option (Nat × α) × (List α × Nat))) (some (none,([],n)))
      (fun x l _ => @Bool.rec (fun _ => Option (Option (Nat × α) × (List α × Nat))) none
        (some (some (n,x),(l,Nat.succ n))) (Nat.ble (Nat.succ n) 4294967295)) l) p

theorem usize_add (a b : Usize) (h : a.val + b.val ≤ 4294967295) :
    ∃ c, (a + b : Result Usize) = .ok c ∧ c.val = a.val + b.val :=
  RustBinder.total (Usize.add_spec (usize_room h))

theorem iter_nextCounted (p' : List α' × Nat)
    (p : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α)) (h : Counted (Rest R) p' p) :
    Runs (Pair (Opt (Pair Num R)) (Counted (Rest R))) (nextCounted p')
      (core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter α) p) := by
  cases h with
  | mk l' it h n c k =>
    intro q e
    cases l' with
    | nil =>
      cases e
      obtain ⟨⟨o,it1⟩,run,rel⟩ := iter_next R [] it h _ rfl
      cases rel with
      | mk _ _ h1 _ _ h2 =>
        cases h1
        exact ⟨(none,⟨it1,c⟩),by simp [core.iter.adapters.enumerate.IteratorEnumerate.next,run],
          .mk _ _ .none _ _ (.mk _ _ h2 _ _ k)⟩
    | cons x' l' =>
      change @Bool.rec (fun _ => Option (Option (Nat × α') × (List α' × Nat))) none _
        (Nat.ble (Nat.succ n) 4294967295) = _ at e
      cases t : Nat.ble (Nat.succ n) 4294967295 with
      | false => rw [t] at e; cases e
      | true =>
        rw [t] at e
        cases e
        have le := Nat.le_of_ble_eq_true t
        obtain ⟨⟨o,it1⟩,run,rel⟩ := iter_next R (x'::l') it h _ rfl
        cases rel with
        | mk _ _ h1 _ _ h2 =>
          cases h1 with
          | some _ x hx =>
            obtain ⟨d,add,val⟩ := usize_add c 1#usize (by rw [k]; exact le)
            exact ⟨(some (c,x),⟨it1,d⟩),
              by simp [core.iter.adapters.enumerate.IteratorEnumerate.next,run,add],
              .mk _ _ (.some _ _ (.mk _ _ (show Num n c from k) _ _ hx)) _ _ (.mk _ _ h2 _ _ (by rw [val,k]; rfl))⟩

end

end RustM4.SourceRuns
