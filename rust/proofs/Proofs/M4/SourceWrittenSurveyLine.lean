import Proofs.M4.SourceWrittenSurveyLoaded

/-! Follow a single written address back to its output. Its path, when
one exists, determines at most one row and one child at each step.
The two possible visits paid for by a dot have distinct keys. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel Ownership SourceImage.Discovery

abbrev Key := graph.Node × Bool
abbrev Parent := graph.Node → Option Job

inductive Line (up : Parent) : graph.Node → List graph.Node → Prop
  | start {n i} : up n = some (.body i) → Line up n [n]
  | next {n m xs} : Line up n xs → up m = some (.row n) → Line up m (xs ++ [m])

variable {up : Parent} {F : Nat → Prop} {n y z : graph.Node} {p q : List graph.Node}
  {k : Key}

private theorem Line.unique (a : Line up n p) (b : Line up n q) : p = q := by
  induction a generalizing q with
  | start read =>
    cases b with
    | start => rfl
    | next _ hit => cases Option.some.inj (read.symm.trans hit)
  | next _ read ih =>
    cases b with
    | start hit => cases Option.some.inj (read.symm.trans hit)
    | next more hit =>
      cases Option.some.inj (read.symm.trans hit)
      rw [ih more]

def Claim (up : Parent) (F : Nat → Prop) (k : Key) (n : graph.Node) : Prop :=
  ¬ F n.val ∧ ∃ p q, Line up n p ∧ Line up k.1 q ∧ p <+: q

open Classical in
noncomputable def fee (up : Parent) (F : Nat → Prop) (k : Key) (n : graph.Node) :=
  if Claim up F k n then 1 else 0

theorem no_fee (no : ¬ Claim up F k n) : fee up F k n = 0 := ite_eq_right no

theorem paid_fee (yes : Claim up F k n) : fee up F k n = 1 := ite_eq_left yes

theorem credit (free : ¬ F n.val) (path : Line up n p) (eq : k.1 = n) :
    fee up F k n = 1 :=
  paid_fee ⟨free,p,p,path,eq.symm ▸ path,List.prefix_rfl⟩

private theorem next_line (read : up y = some (.row n)) (yes : Claim up F k y) :
    ∃ p q, Line up n p ∧ Line up k.1 q ∧ p ++ [y] <+: q := by
  obtain ⟨_,_,q,one,two,sub⟩ := yes
  cases one with
  | start hit => cases Option.some.inj (hit.symm.trans read)
  | next more hit =>
    cases Option.some.inj (hit.symm.trans read)
    exact ⟨_,q,more,two,sub⟩

private theorem above (free : ¬ F n.val) (read : up y = some (.row n)) (yes : Claim up F k y) :
    Claim up F k n ∧ k.1 ≠ n := by
  obtain ⟨p,q,one,two,sub⟩ := next_line read yes
  refine ⟨⟨free,p,q,one,two,(List.prefix_append ..).trans sub⟩,fun eq => ?_⟩
  have same := one.unique (eq ▸ two)
  have := sub.length_le
  simp [same] at this

private theorem peers (a : up y = some (.row n)) (b : up z = some (.row n))
    (one : Claim up F k y) (two : Claim up F k z) : y = z := by
  obtain ⟨p,q,x,h,sub⟩ := next_line a one
  obtain ⟨p',q',x',h',sub'⟩ := next_line b two
  cases x.unique x'
  cases h.unique h'
  obtain ⟨w,rfl⟩ := sub
  obtain ⟨u,eq⟩ := sub'
  simp at eq
  exact eq.1.symm

theorem roots {i j} (a : up y = some (.body i)) (b : up z = some (.body j))
    (one : Claim up F k y) (two : Claim up F k z) : y = z := by
  obtain ⟨_,_,q,x,h,sub⟩ := one
  obtain ⟨_,_,q',x',h',sub'⟩ := two
  cases (Line.start a).unique x
  cases (Line.start b).unique x'
  cases h.unique h'
  obtain ⟨w,rfl⟩ := sub
  obtain ⟨u,eq⟩ := sub'
  simp at eq
  exact eq.1.symm

private theorem ordinary (x : Address) (notSide : x.2 ≠ .inr .Fallback) :
    SourceImage.Discovery.target x = [.row x.1] := by
  unfold SourceImage.Discovery.target
  split
  · exact (notSide rfl).elim
  rfl

theorem fund_children {es : List Address} (once : (es.flatMap SourceImage.Discovery.target).Nodup)
    (bound : ∀ a ∈ es, ¬F a.1.val → up a.1 = some (.row n) ∧ a.2 ≠ .inr .Fallback)
    (free : ¬F n.val) :
    ((es.map fun a => fee up F k a.1).sum ≤ fee up F k n) ∧
      (k.1 = n → (es.map fun a => fee up F k a.1).sum = 0) := by
  classical
  induction es with
  | nil => simp
  | cons a es ih =>
    rw [List.flatMap_cons,List.nodup_append'] at once
    obtain ⟨le,stop⟩ := ih once.2.1 fun _ hit => bound _ (List.mem_cons_of_mem _ hit)
    rw [List.map_cons,List.sum_cons]
    by_cases take : Claim up F k a.1
    · obtain ⟨prev,main⟩ := bound a List.mem_cons_self take.1
      obtain ⟨yes,ne⟩ := above free prev take
      have zero : (es.map fun x => fee up F k x.1).sum = 0 := by
        apply List.sum_eq_zero
        intro x hit
        obtain ⟨b,mem,rfl⟩ := List.mem_map.mp hit
        apply no_fee
        intro other
        obtain ⟨prev',main'⟩ := bound b (List.mem_cons_of_mem _ mem) other.1
        apply once.2.2 (show Job.row a.1 ∈ _ by rw [ordinary a main]; simp)
        exact List.mem_flatMap.mpr ⟨b,mem,by rw [ordinary b main',peers prev prev' take other]; simp⟩
      rw [paid_fee take,paid_fee yes,zero]
      exact ⟨by decide,fun eq => (ne eq).elim⟩
    rw [no_fee take,Nat.zero_add]
    exact ⟨le,stop⟩

end RustM4.Configured.SourceWrittenSurvey
