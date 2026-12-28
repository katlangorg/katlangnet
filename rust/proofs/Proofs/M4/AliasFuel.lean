import KatLangArityLaws
import Proofs.M4.Pigeonhole

/-! The canonical alias chase runs on fuel. A chase inside a finite set of
places that still stands on an alias after one hop for each of them has
met a place twice, so it never ends. Everything here speaks of the
canonical model alone. -/

namespace RustM4.AliasFuel

open KatLang

/-- An algorithm with the declarations around it, outermost first. -/
abbrev Spot := List Algorithm × Algorithm

def linked : Algorithm → Bool
  | .alias .. => true
  | _ => false

/-- An alias leads to what its target selects. -/
def hop (x : Spot) : Option Spot :=
  match x.2 with
  | .alias _ _ _ t _ _ => (staticAliasStep? x.1 x.2 t).map Prod.swap
  | _ => none

def run : Nat → Spot → Option Spot
  | 0, x => some x
  | .succ n, x => (hop x).bind (run n)

/-- After this many hops the chase still stands on an alias. -/
def stands (n : Nat) (x : Spot) : Bool := (run n x).any fun y => linked y.2

theorem run_add (m n : Nat) (x : Spot) : run (m + n) x = (run m x).bind (run n) := by
  induction m generalizing x with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add,run,run,Option.bind_assoc]
    congr 1
    funext y
    exact ih y

theorem hop_linked {x y : Spot} (h : hop x = some y) : linked x.2 = true := by
  obtain ⟨c,a⟩ := x
  cases a <;> first | rfl | cases h

theorem stands_plain {n : Nat} {x : Spot} (h : linked x.2 = false) : stands n x = false := by
  cases n with
  | zero => simp [stands,run,h]
  | succ n =>
    have none' : hop x = none := by
      cases eq : hop x with
      | none => rfl
      | some y => rw [hop_linked eq] at h; cases h
    simp [stands,run,none']

theorem stands_succ {n : Nat} {x : Spot} :
    stands (n + 1) x = (hop x).any fun y => stands n y := by
  rw [stands,run]
  cases hop x <;> rfl

theorem cycle_stands (n : Nat) (c : List Algorithm) (a : Algorithm) :
    staticAliasCycle n c a = stands n (c,a) := by
  induction n generalizing c a with
  | zero => cases a <;> rfl
  | succ n ih =>
    rw [stands_succ]
    cases a with
    | «alias» p op pr t id r =>
      rw [staticAliasCycle]
      cases step : staticAliasStep? c (.alias p op pr t id r) t with
      | none => simp [hop,step]
      | some y =>
        obtain ⟨next,chain⟩ := y
        have plain (h : linked next = false) : stands n (chain,next) = false := stands_plain h
        have shown : hop (c,.alias p op pr t id r) = some (chain,next) := by
          simp [hop,step]
        rw [shown,Option.any_some]
        cases next with
        | «alias» => exact ih chain _
        | _ => exact (plain rfl).symm
    | _ => rfl

theorem stands_less {m n : Nat} {x : Spot} (le : m ≤ n) (h : stands n x = true) :
    stands m x = true := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold stands at h ⊢
  rw [run_add] at h
  cases first : run m x with
  | none => simp [first] at h
  | some y =>
    rw [first,Option.bind_some] at h
    rw [Option.any_some]
    cases k with
    | zero => simpa [run] using h
    | succ k =>
      rw [run] at h
      cases next : hop y with
      | none => simp [next] at h
      | some z => exact hop_linked next

/-- A chase that met a place twice goes on for ever. -/
theorem repeats {i j n : Nat} {x : Spot} (same : run i x = run j x) (lt : i < j) (le : j ≤ n)
    (h : stands n x = true) (m : Nat) : stands m x = true := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases low : m ≤ n
    · exact stands_less low h
    have eq : run m x = run (i + (m - j)) x := by
      rw [run_add,same,←run_add]
      congr 1
      omega
    have := ih (i + (m - j)) (by omega)
    rwa [stands,←eq] at this

theorem run_inside {T : List Spot} (closed : ∀ x ∈ T, ∀ y, hop x = some y → y ∈ T) {x : Spot}
    (mem : x ∈ T) : ∀ {n y}, run n x = some y → y ∈ T := by
  intro n
  induction n generalizing x with
  | zero =>
    intro y h
    cases h
    exact mem
  | succ n ih =>
    intro y h
    rw [run] at h
    cases first : hop x with
    | none => simp [first] at h
    | some z =>
      rw [first] at h
      exact ih (closed x mem z first) h

/-- As many hops as there are aliases decide the chase. -/
theorem enough {T : List Spot} (closed : ∀ x ∈ T, ∀ y, hop x = some y → y ∈ T) {x : Spot}
    (mem : x ∈ T) {n : Nat} (all : T.countP (fun y => linked y.2) ≤ n) (h : stands n x = true)
    (m : Nat) : stands m x = true := by
  by_cases twice : ∃ i j, i < j ∧ j ≤ n ∧ run i x = run j x
  · obtain ⟨i,j,lt,le,same⟩ := twice
    exact repeats same lt le h m
  have few := fits (xs := List.range (n + 1)) (ys := T.filter fun y => linked y.2)
    (fun k y => run k x = some y) List.nodup_range (by
      intro k low
      rw [List.mem_range] at low
      have on := stands_less (Nat.le_of_lt_succ low) h
      rw [stands] at on
      cases at' : run k x with
      | none => simp [at'] at on
      | some y =>
        rw [at',Option.any_some] at on
        exact ⟨y,List.mem_filter.mpr ⟨run_inside closed mem at',on⟩,rfl⟩) (by
      intro i low j high y first second
      rw [List.mem_range] at low high
      rcases Nat.lt_trichotomy i j with lt|eq|gt
      · exact (twice ⟨i,j,lt,by omega,first.trans second.symm⟩).elim
      · exact eq
      · exact (twice ⟨j,i,gt,by omega,second.trans first.symm⟩).elim)
  rw [List.length_range,←List.countP_eq_length_filter] at few
  omega

theorem decides {T : List Spot} (closed : ∀ x ∈ T, ∀ y, hop x = some y → y ∈ T)
    {c : List Algorithm} {a : Algorithm} (mem : (c,a) ∈ T) {n : Nat}
    (all : T.countP (fun y => linked y.2) ≤ n) :
    staticAliasCycle n c a = true ↔ ∀ m, staticAliasCycle m c a = true := by
  constructor
  · intro h m
    rw [cycle_stands] at h ⊢
    exact enough closed mem all h m
  · exact fun h => h n

end RustM4.AliasFuel
