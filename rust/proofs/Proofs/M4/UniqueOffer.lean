import Proofs.M4.OrderedOpens

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure»

variable {g : graph.Graph} {s : scope.Scopes} {n : graph.Name}
variable {f : Facts} {w : KatLang.Ident} {mode : scope.Chain}
variable {rs : List Row} {i : graph.Instance} {x y : Resolution}

theorem Offers.unique (index : Aligned s.properties) (table : Aligned f.offered)
    {ps : List Provider} {ms ks : List graph.Member}
    (left : Offers g s f n ps ms) (right : Offers g s f n ps ks) : ms = ks := by
  induction left generalizing ks with
  | none => cases right; rfl
  | silent miss _ ih =>
    cases right with
    | silent _ rest => exact ih rest
    | shown hit _ =>
      cases Result.ok_injective ((miss.run index table).symm.trans (hit.run index table))
  | shown hit _ ih =>
    cases right with
    | silent miss _ =>
      cases Result.ok_injective ((hit.run index table).symm.trans (miss.run index table))
    | shown other rest =>
      cases Result.ok_injective ((hit.run index table).symm.trans (other.run index table))
      rw [ih rest]

theorem Tier.unique (index : Aligned s.properties) (table : Aligned f.offered)
    (left : Tier g s f i n x) (right : Tier g s f i n y) : x = y := by
  obtain ⟨a,ms,c,get,one,first,rfl⟩ := left.providers
  obtain ⟨b,ks,d,atB,two,second,rfl⟩ := right.providers
  cases Option.some.inj (get.symm.trans atB)
  have same := Bool.eq_iff_iff.mpr (first.trans second.symm)
  subst d
  rw [one.unique index table two]

theorem Opened.unique (index : Aligned s.properties) (table : Aligned f.offered) {earlier}
    (left : Opened g s f n rs earlier x) (right : Opened g s f n rs earlier y) : x = y := by
  induction left generalizing y with
  | endOf => cases right; rfl
  | empty missing _ ih =>
    cases right with
    | empty _ rest => exact ih rest
    | maybe pending _ => cases missing.unique index table pending
    | hit found present _ => exact (present (found.unique index table missing)).elim
  | maybe pending _ ih =>
    cases right with
    | empty missing _ => cases missing.unique index table pending
    | maybe _ rest => exact ih rest
    | hit found _ decided => exact (decided (found.unique index table pending)).elim
  | hit here present decided =>
    cases right with
    | empty missing _ => exact (present (here.unique index table missing)).elim
    | maybe pending _ => exact (decided (here.unique index table pending)).elim
    | hit found _ _ => rw [here.unique index table found]

theorem Answer.unique (index : Aligned s.properties) (table : Aligned f.offered)
    (left : Answer g s f n w rs mode x) (right : Answer g s f n w rs mode y) : x = y := by
  cases left <;> cases right <;> simp_all [Gain]
  · rename_i earlier later first _ second
    rw [Bool.eq_iff_iff.mpr (first.trans second.symm)]
  · rename_i first a _ second b
    rw [Bool.eq_iff_iff.mpr (first.trans second.symm),a.unique index table b]

end RustM4.Lookup
