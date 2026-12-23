import Proofs.Driver.PatternScope
import Proofs.Driver.ScopeBudget
import Proofs.Driver.RepeatedBindings
import Proofs.Fragment.PatternChecks

/-! Collector recovery preserves all child addresses and list lengths. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {r : Mask}

variable {ps : List Pat} {x : Pat}

theorem repair_length (r s : Bool) (ps : List Pat) :
    (repair r s ps).length = ps.length := by
  induction ps generalizing s <;> simp [repair, *]

mutual
  theorem childRepair (r seen : Bool) (x : Pat) :
      sublevels (repairedItem r seen x) = (sublevels x).map (repair r false) := by
    cases x with
    | bind id k => cases k <;> rfl
    | list children _ | seq children _ =>
      simp only [repairedItem,sublevels,List.map_cons,restRepair r false children]
    | _ => rfl
  theorem restRepair (r seen : Bool) (ps : List Pat) :
      restLevels (repair r seen ps) = (restLevels ps).map (repair r false) := by
    cases ps with
    | nil => rfl
    | cons x xs =>
      simp only [repair,restLevels,List.map_append,childRepair r seen x,
        restRepair r (seen || matchesCollect x) xs]
end

def tooMany (row : List Pat) := decide (1 < row.countP matchesCollect)

def tooManyInside : Pat → Bool
  | .seq items _ | .list items _ => tooMany items
  | _ => false

mutual
  theorem tooManyChild (x : Pat) :
      (tooManyInside x || (descendants x).any tooManyInside) = (sublevels x).any tooMany := by
    cases x with
    | list children _ | seq children _ =>
      simp only [tooManyInside,sublevels,descendants,List.any_cons,tooManyTail children]
    | _ => rfl
  theorem tooManyTail (ps : List Pat) :
      (flattened ps).any tooManyInside = (restLevels ps).any tooMany := by
    cases ps with
    | nil => rfl
    | cons x xs =>
      simp only [flattened,restLevels,List.any_cons,List.any_append,← Bool.or_assoc,
        tooManyTail xs,tooManyChild x]
end

theorem excessive (ps : List Pat) :
    excess ps = (ps::restLevels ps).any tooMany := by
  rw [List.any_cons,←tooManyTail]
  rfl

end

/-! Structural eligibility, catch-all, collecting and meta facts under pattern repair. -/

section

variable {r : Mask} {a : Point}

variable {ps : List Pat} {x : Pat}

def general : Pat → Bool
  | .num .. | .string .. | .boolean .. => false
  | _ => true

mutual
  theorem childEligible (x : Pat) :
      Clauses.eligible x = (general x && (descendants x).all general) := by
    cases x with
    | list children _ | seq children _ => simp [general,descendants,Clauses.eligible,canGroup children]
    | _ => rfl
  theorem canGroup (ps : List Pat) :
      Clauses.allEligible ps = (flattened ps).all general := by
    cases ps with
    | nil => rfl
    | cons x xs =>
      simp only [Clauses.allEligible,flattened,List.all_append,List.all_cons,
        childEligible x,canGroup xs,Bool.and_assoc]
end

mutual
  theorem repairChildEligible (r seen : Bool) (x : Pat) :
      Clauses.eligible (repairedItem r seen x) = Clauses.eligible x := by
    cases x with
    | list children _ | seq children _ => exact repairEligible r false children
    | bind loc k => cases k <;> rfl
    | _ => rfl
  theorem repairEligible (r seen : Bool) (ps : List Pat) :
      Clauses.allEligible (repair r seen ps) = Clauses.allEligible ps := by
    cases ps with
    | nil => rfl
    | cons x xs =>
      simp only [repair,Clauses.allEligible,repairChildEligible r seen x,
        repairEligible r (seen || matchesCollect x) xs]
end

theorem levelCollectors (r seen : Bool) (ps : List Pat) :
    (repair r seen ps).any matchesCollect = (!seen && ps.any matchesCollect) := by
  induction ps generalizing seen with
  | nil => simp [repair]
  | cons x xs ih =>
    rw [repair,List.any_cons,ih,List.any_cons]
    cases x with
    | bind loc k => cases k <;> cases seen <;> cases r <;> simp [repairedItem,matchesCollect]
    | _ => cases seen <;> simp [repairedItem,matchesCollect]

theorem singleMeta (r seen : Bool) (x : Pat) :
    metaBinder (repairedItem r seen x) = (!r && metaBinder x) := by
  cases x with
  | bind loc k => cases k <;> cases r <;> cases seen <;> rfl
  | _ => cases r <;> rfl

theorem levelMeta (r seen : Bool) (ps : List Pat) :
    (repair r seen ps).any metaBinder = (!r && ps.any metaBinder) := by
  induction ps generalizing seen with
  | nil => simp [repair]
  | cons x xs ih =>
    rw [repair,List.any_cons,ih,List.any_cons,singleMeta]
    cases r <;> simp

theorem repairCatch (s : Source) (ps : List Pat) :
    catchAll s (repair false false ps) = catchAll s ps := by
  have check : ∀ x a, patternName (repairedItem false a x) = patternName x := by
    intro x a;cases x with
    | bind loc k => cases k <;> rfl
    | _ => rfl
  unfold catchAll immediateNames
  have same : ∀ a, (repair false a ps).filterMap patternName = ps.filterMap patternName := by
    induction ps with
    | nil => intro;rfl
    | cons y ys ih => intro a;rw [repair,List.filterMap_cons,List.filterMap_cons,ih,check]
  have plain : (repair false false ps).all fixed = ps.all fixed := by
    clear same
    induction ps with
    | nil => rfl
    | cons y ys ih =>
      rw [repair,List.all_cons,List.all_cons]
      cases y with
      | bind loc k => cases k <;> simp [matchesCollect,repairedItem,fixed,ih]
      | _ => rfl
  rw [plain,same]
  cases ps <;> rfl

end

/-! The minimum offset across levels is exactly the first binder in written order. -/

section

variable {w : SourceFile} {a : Point} {z : Reader}

variable {ps : List Pat} {x : Pat} {i j : Nat}

variable {loc : source.Span} {o : Option source.Span} {xs : List source.Span}

def Least (xs : List source.Span) : Option source.Span → Prop
  | none => xs = []
  | some loc => loc ∈ xs ∧ ∀ z ∈ xs, loc.start.val ≤ z.start.val

def earliest (prev : Option source.Span) (loc : source.Span) : Option source.Span :=
  match prev with
  | none => some loc
  | some z => if loc.start < z.start then some loc else some z

theorem Least.add (h : Least xs o) (s : source.Span) : Least (xs++[s]) (earliest o s) := by
  cases o with
  | none =>
    have : xs = [] := h
    simp [this,earliest,Least]
  | some z =>
    obtain ⟨here,small⟩ := h
    simp only [earliest]
    split
    next lt =>
      refine ⟨by simp,?_⟩
      intro k mem
      rcases List.mem_append.mp mem with old|new
      · exact le_trans (Nat.le_of_lt lt) (small k old)
      obtain rfl := List.mem_singleton.mp new
      exact le_rfl
    next nlt =>
      refine ⟨List.mem_append_left _ here,?_⟩
      intro k mem
      rcases List.mem_append.mp mem with old|new
      · exact small k old
      obtain rfl := List.mem_singleton.mp new
      exact Nat.le_of_not_gt nlt

theorem Least.perm {ys : List source.Span} (h : Least xs o) (perm : xs.Perm ys) : Least ys o := by
  cases o with
  | none =>
    have eq : xs = [] := h
    subst xs
    exact List.eq_nil_of_length_eq_zero (by rw [←perm.length_eq];rfl)
  | some s =>
    exact ⟨perm.mem_iff.mp h.1,fun k h' => h.2 k (perm.mem_iff.mpr h')⟩

theorem Trail.lower {s : source.Span} (h : Trail w i j ps)
    (mem : s ∈ ps.filterMap patternName) : i ≤ s.start.val := by
  induction h with
  | nil => simp at mem
  | @cons _ _ _ a _ le bound _ ih =>
    rw [List.filterMap_cons] at mem
    cases a with
    | bind id k =>
      rcases List.mem_cons.mp mem with eq|other
      · subst s;exact bound.1.1
      exact le.trans (ih other)
    | _ => exact le.trans (ih mem)

theorem Trail.first (h : Trail w i j ps) (least : Least (ps.filterMap patternName) o) :
    o = (ps.filterMap patternName).head? := by
  induction h with
  | nil => cases o <;> simp_all [Least]
  | @cons _ _ _ x xs le bound next ih =>
    rw [List.filterMap_cons] at least ⊢
    cases x with
    | bind id k =>
      change Least (id :: xs.filterMap patternName) o at least
      cases o with
      | none => simp [Least] at least
      | some loc =>
        have small := least.2 id (by simp)
        rcases List.mem_cons.mp least.1 with eq|mem
        · subst loc;rfl
        have high := next.lower mem
        have low := Nat.lt_of_lt_of_le bound.2 bound.1.2.2
        omega
    | _ => exact ih least

end

/-! Reading the head collects the flags and the first binding without making a family decision. -/

section

variable {a : Point}

variable {ps : List Pat} {x : Pat}

/-- The order here is the visitation order, which may differ from
source order. Only membership, multiplicity, the least offset and the
equivalence relation between name positions are observed. -/
structure Examined (s : Source) (start direct nested : Bool)
    (ps : List Pat) (h : Head) : Prop where
  words : RecordOf s ps h.names h.first
  first : Least (ps.filterMap patternName) h.facts.first_binding
  simple : h.facts.ordinary = ps.all general
  immediate : h.facts.direct_collector = direct
  hasMeta : h.facts.meta = ps.any metaBinder
  covers : h.facts.catch_all = (start && ps.all fixed && decide (immediateNames s ps).Nodup)
  repeated : h.repeated_collector = true ↔ Clash s ps matchesCollect
  rejected : h.bad_meta = true ↔ nested = true ∨ Clash s ps metaBinder

variable {s : Source} {start direct nested : Bool} {h : Head} {f : Bool} {k : catalog.Key}

theorem Examined.change (a : Examined s start direct nested ps h)
    (f : Bool) (k : catalog.Key) :
    Examined s start direct nested ps {h with excess := f,shape := k} :=
  ⟨a.words,a.first,a.simple,a.immediate,a.hasMeta,a.covers,a.repeated,a.rejected⟩

theorem Examined.other (a : Examined s start direct nested ps h)
    (absent : patternName x = none) (plain : fixed x = false)
    (clean : metaBinder x = false) (k : catalog.Key) :
    Examined s start direct nested (ps++[x])
      {h with shape := k,facts := {h.facts with ordinary := h.facts.ordinary && general x,catch_all := false}} := by
  constructor
  · have eq : classOf s (ps++[x]) = classOf s ps := by
      unfold classOf;rw [sameNames s ps absent]
    simp only [RecordOf,eq]
    exact ⟨a.words.1,keepTypes a.words x⟩
  · simpa [absent] using a.first
  · simp [a.simple]
  · exact a.immediate
  · simp [clean,a.hasMeta]
  · simp [plain]
  · exact a.repeated.trans (clashSkip absent).symm
  rw [clashSkip absent]
  exact a.rejected

theorem Examined.empty (s : Source) (id : raw.Patterns) (n : Usize) :
    Head.new id n = .ok (Fragment.stampHead id n) ∧
      Examined s (n != 0#usize) false false [] (Fragment.stampHead id n) := by
  refine ⟨by simp [Head.new,catalog.Catalog.new,catalog.Key.new,Fragment.stampHead,Names.blank],
    ⟨namedEmpty,.nil⟩,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · simp [Fragment.stampHead,immediateNames]
  · simp [Fragment.stampHead,Clash]
  simp [Fragment.stampHead,Clash]

end

end RustM3.Driver
