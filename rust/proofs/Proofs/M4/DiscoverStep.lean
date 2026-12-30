import Proofs.M4.DiscoverCompact

/-! Each successful step consumes one occurrence. A directive
consumes its full subtree but adds just one site. The same reserve
therefore bounds both the pending stack and the output vector. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel modules.discover Ownership Configured.Absent

variable {g : graph.Graph} {s : Scan} {xs : List Job} {k : Nat} {t : Task}

def Smaller (g : graph.Graph) (s : Scan) (t : Task) (k : Nat) :=
  ∃ u ys m, Scan.step s g t = .ok u ∧ Holds u.work ys ∧ Forest g ys m ∧
    m < k ∧ u.sites.val.length + m ≤ s.sites.val.length + k

theorem Forest.compact (h : Forest g xs k) : ∃ u, Compact g xs k u ∧ u ≤ k := by
  induction h with
  | empty => exact ⟨_,.empty,le_rfl⟩
  | body read _ _ a b =>
    obtain ⟨_,inside,_⟩ := a
    obtain ⟨_,tail,_⟩ := b
    exact ⟨_,.body read inside tail,by omega⟩
  | row read _ _ a b =>
    obtain ⟨_,inside,_⟩ := a
    obtain ⟨_,tail,_⟩ := b
    exact ⟨_,.row read inside tail,by omega⟩
  | rest read order _ _ a b =>
    obtain ⟨_,inside,_⟩ := a
    obtain ⟨_,tail,_⟩ := b
    exact ⟨_,.rest read order inside tail,by unfold terminal; split <;> omega⟩

def Consumes (g : graph.Graph) (s : Scan) (t : Task) (k slots : Nat) :=
  ∃ u ys m v, Scan.step s g t = .ok u ∧ Holds u.work ys ∧ Compact g ys m v ∧
    m < k ∧ u.sites.val.length ≤ s.sites.val.length + 1 ∧
    u.sites.val.length + v ≤ s.sites.val.length + slots

private theorem scheduled {ys : List Job} {m used slots : Nat}
    (run : Scheduled s ys (Scan.step s g t)) (pending : Compact g ys m used)
    (room : used ≤ slots) : Consumes g s t (m + 1) slots := by
  obtain ⟨q,call,after⟩ := run
  exact ⟨_,ys,m,used,call,after,pending,Nat.lt_succ_self m,Nat.le_succ _,
    Nat.add_le_add_left room _⟩

theorem consume {slots : Nat} (links : Edges g) (safe : Readable g)
    (todo : Compact g (job t :: xs) k slots) (h : Holds s.work xs)
    (room : s.sites.val.length + slots ≤ Usize.max) : Consumes g s t k slots := by
  cases t with
  | Body b c =>
    cases todo with
    | body read inside tail =>
      have space := inside.length
      have prior := tail.length
      exact scheduled (t := .Body b c) (body links safe c read h (by omega)) (inside.append tail) (by omega)
  | Row n c =>
    cases todo with
    | row read inside tail =>
      have space := tail.length
      have one := inside.length
      simp only [List.length_cons,List.length_nil] at one
      obtain ⟨choice,load⟩ := decide_load s.directive safe (n := n)
        (List.getElem?_eq_some_iff.mp read).choose
      cases choice with
      | none =>
        exact scheduled (t := .Row n c) (Discovery.descend c read load h (by omega))
          (inside.append tail) (by omega)
      | some r =>
        obtain ⟨v,run,count⟩ := register links c read load (by omega)
        refine ⟨{s with sites := v},_,_,_,run,h,tail,by omega,count.le,?_⟩
        simp only [count]
        omega
  | Children n c i =>
    cases todo with
    | rest read order inside tail =>
      have space := inside.length
      have prior := tail.length
      exact scheduled (cursor c i read order h (by omega)) (inside.append tail) (by omega)

theorem step (links : Edges g) (safe : Readable g)
    (todo : Forest g (job t :: xs) k) (h : Holds s.work xs)
    (room : s.sites.val.length + k ≤ Usize.max) : Smaller g s t k := by
  obtain ⟨_,shape,_⟩ := todo.compact
  obtain ⟨u,ys,m,_,run,after,rest,less,one,_⟩ := consume (s := s) links safe shape h (by omega)
  exact ⟨u,ys,m,run,after,rest.forest,less,by omega⟩

end RustM4.SourceImage.Discovery
