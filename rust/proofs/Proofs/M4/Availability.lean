import Relations.M4.Availability
import Proofs.M4.InstalledLevel
import Proofs.M4.Levels

namespace RustM4.Roles

open Aeneas.Std katlang_kernel Ownership

variable {s : scope.Scopes} {n : graph.Name} {id : graph.Instance} {spell : Spell}
variable {levels : List KatLang.OwnerLevel}

theorem source_parameter (valid : Searchable s) {current} {rs}
    (chain : Chain s n (spell n) .Lexical current rs) (i : Nat) :
    ∃ choice, scope.Scopes.select_loop current s n .Lexical = .ok choice ∧
      available choice = supplied (KatLang.selectOwnedDeclarationFrom i (rs.map Row.core) (spell n)) := by
  induction chain generalizing i with
  | endOf => exact ⟨none,by rw [scope.Scopes.select_loop],rfl⟩
  | @cons r rs represented _ ih =>
    rw [scope.Scopes.select_loop,List.map_cons,KatLang.selectOwnedDeclarationFrom]
    simp only [level valid represented,represented.param,represented.prop]
    cases p : parameter .Lexical r with
    | some b =>
      exact ⟨some (.Parameter r.id b),by simp [scope.choose],by simp [available,supplied]⟩
    | none =>
      cases h : r.member with
      | some a => exact ⟨some (.Property r.id a),by simp [scope.choose],by simp [available,supplied]⟩
      | none =>
        simp only [scope.choose,bind_ok,retrieve represented,Option.isSome_none,
          Bool.false_eq_true,↓reduceIte]
        exact ih (i+1)

theorem lexical (t : Tables s) (inj : Function.Injective spell)
    (parents : Parents s spell .Lexical (some id) levels) (word : graph.Name) :
    ∃ choice, scope.Scopes.select s id word .Lexical = .ok choice ∧
      (!available choice) = absent spell levels word := by
  obtain ⟨rs,chain,rfl⟩ := construct t.binders t.promotions t.properties inj word parents
  obtain ⟨choice,get,answer⟩ := source_parameter (usable s t.binders t.promotions t.properties) chain 0
  exact ⟨choice,get,congrArg Bool.not answer⟩

theorem remember (xs : List graph.Pattern) (p : graph.Pattern) :
    Patterns.binders (xs ++ [p]) =
    match Patterns.capture p with
    | none => Patterns.binders xs
    | some n => if n ∈ Patterns.binders xs then Patterns.binders xs
        else Patterns.binders xs ++ [n] := by
  unfold Patterns.binders
  rw [List.filterMap_append,List.eraseDups_append]
  cases eq : Patterns.capture p with
  | none => simp [eq]
  | some n =>
    by_cases h : n ∈ xs.filterMap Patterns.capture <;>
      simp [eq,List.cons_removeAll,List.eraseDups_cons,h,List.mem_eraseDups]

end RustM4.Roles
