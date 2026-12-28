import Relations.M4.Forwarding
import Proofs.M4.Levels

namespace RustM4.Forwarding

open Aeneas.Std katlang_kernel Ownership

variable {s : scope.Scopes} {live : rewrite.Rewrites} {b : graph.Capture}
variable {n : graph.Name} {i : graph.Instance} {word : KatLang.Ident}
variable {rs : List Row} {lifted top : Supply} {c : rewrite.forward.Contract}

theorem source (valid : Searchable s) (index : Aligned live.lifted)
    (parents : Chain s n word .Lexical (some i) rs)
    (extra : Exact live.lifted i n lifted) :
    rewrite.Rewrites.binding live s i n = .ok (byName rs word lifted) := by
  rw [rewrite.Rewrites.binding,searchable index _ _ _ extra,bind_ok]
  cases lifted
  · simp [direct valid parents,byName]
    cases judgment rs .Lexical word with
    | none => rfl
    | some d => cases d <;> rfl
  rfl

theorem no_property {d m} (chosen : judgment rs .Lexical word = some (.Property d m)) :
    byName rs word none = none := by simp [byName,chosen,lexical]

theorem parameter {d p} (chosen : judgment rs .Lexical word = some (.Parameter d p)) :
    byName rs word none = some ⟨d,p.capture.mode⟩ := by simp [byName,chosen,lexical]

theorem capture {r : Row} (valid : Searchable s) (index : Aligned live.lifted)
    (localIndex : Aligned c.captures)
    (chain : Chain s b.name word .Lexical (some r.id) (r::rs))
    (own : Exact c.captures b.name 0#usize top)
    (extra : Exact live.lifted r.id b.name lifted) :
    rewrite.forward.Contract.capture c live s r.id b =
      .ok (supply b r rs word top lifted) := by
  have inherited := source valid index chain extra
  generalize eq : r.id = current at chain
  cases chain with
  | cons here rest =>
    rw [rewrite.forward.Contract.capture,searchable localIndex _ _ _ own,bind_ok]
    cases top
    · simp [lookup valid here,supply,Ownership.parameter,inherited]
      by_cases bound : r.formal.isSome = true ∨ r.inferred.isSome = true
      · simp [bound]
      simp only [bound,ite_false]
      cases byName (r::rs) word lifted with
      | some => rfl
      | none => cases b.mode <;> simp
    rfl

theorem generated {spell : Spell}
    (captures : Aligned s.captures) (inferred : Aligned s.inferred)
    (properties : Aligned s.properties) (inj : Function.Injective spell)
    {height : graph.Instance → Nat} (rank : Ranked s height)
    (bound : i.val < s.levels.val.length) (index : Aligned live.lifted)
    (localIndex : Aligned c.captures) (b : graph.Capture) :
    ∃ (r : Row) (rs : List Row) (top lifted : Supply),
      Chain s b.name (spell b.name) .Lexical (some r.id) (r::rs) ∧ r.id = i ∧
      Exact c.captures b.name 0#usize top ∧ Exact live.lifted i b.name lifted ∧
      rewrite.forward.Contract.capture c live s i b =
        .ok (supply b r rs (spell b.name) top lifted) := by
  obtain ⟨_,rs,_,chain,_⟩ := resolved captures inferred properties inj rank .Lexical i bound b.name
  obtain ⟨top,_,own⟩ := indexed localIndex b.name 0#usize
  obtain ⟨lifted,_,extra⟩ := indexed index i b.name
  cases chain with
  | @cons r rs here rest =>
    have link := Chain.cons here rest
    exact ⟨r,rs,top,lifted,link,rfl,own,extra,
      capture (usable s captures inferred properties) index localIndex link own extra⟩

end RustM4.Forwarding
