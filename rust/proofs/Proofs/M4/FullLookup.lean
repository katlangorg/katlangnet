import Proofs.M4.Resolve
import Proofs.M4.UniqueOffer

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve

variable {g : graph.Graph} {s : scope.Scopes} {n : graph.Name}
variable {f : Facts} {c : Changes} {w : KatLang.Ident} {mode : scope.Chain}
variable {rs : List Row} {i : graph.Instance} {spell : Spell}

theorem depth {opt : Option graph.Instance} {height : graph.Instance → Nat}
    (rank : Ranked s height) (chain : Chain s n w mode opt rs) :
    rs.length ≤ (opt.map (fun k => height k + 1)).getD 0 := by
  induction chain with
  | endOf => simp
  | @cons r rs here _ ih =>
    cases h : r.data.parent with
    | none => simp [h] at ih; simp [ih]
    | some j =>
      have lt := (rank.link _ _ here.read _ h).2
      simp [h] at ih
      simp
      omega

theorem full_lookup (ok : TablesAt g s f) {height : graph.Instance → Nat}
    (rank : Ranked s height) (inj : Function.Injective spell)
    (mode : scope.Chain) (i : graph.Instance) (stored : i.val < s.levels.val.length)
    (n : graph.Name) (aux : OpenTables g s f n)
    (room : c.dependencies.val.length + height i + 2 ≤ Usize.max)
    (slots : c.answers.val.length + height i + 1 ≤ Usize.max)
    (funds : c.reads.val + (height i + 1) * scanBound f n ≤ c.allowance.val) :
    ∃ levels rs, Parents s spell mode (some i) levels ∧
      Chain s n (spell n) mode (some i) rs ∧ rs.map Row.core = levels ∧
      ∀ r, (∃ d, queries.Facts.resolve f g s i n mode c = .ok (r,d)) ↔
        Answer g s f n (spell n) rs mode r := by
  obtain ⟨index,bodies,table,excluded,candidates,absence,offered⟩ := ok
  obtain ⟨levels,parents⟩ := stack mode spell rank i stored
  obtain ⟨rs,chain,recover⟩ :=
    construct index.binders index.promotions index.properties inj n parents
  have limit := depth rank chain
  simp at limit
  obtain ⟨r,d,run,ok⟩ :=
    resolve (c := c) ⟨index,bodies,table,excluded,candidates,absence,offered⟩ aux chain (by omega)
      (by omega) ((Nat.add_le_add_left (Nat.mul_le_mul_right _ limit) _).trans funds)
  refine ⟨levels,rs,parents,chain,recover,fun out => ?_⟩
  constructor
  · rintro ⟨z,h⟩
    cases (Prod.mk.inj (Result.ok_injective (run.symm.trans h))).1
    exact ok
  · intro other
    rw [←ok.unique index.properties offered other]
    exact ⟨d,run⟩

end RustM4.Lookup
