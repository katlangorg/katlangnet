import Proofs.M4.DeclaredCoverage
import Proofs.M4.DeclaredNames
import Proofs.M4.PostedFrame

/-! A visible declaration has two possible sources. Either the
property index itself supplies a public member, or a duplicate
census found the public member after a private one. Both cases
locate the exact slot used in the original publication. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership «structure»

variable {g : graph.Graph} {s : scope.Scopes} {f t : Facts} {p : prelude.Prelude}
  {n : graph.Name} {entry : Option graph.Instance}

private theorem position {id m os ids}
    (source : Completion.ScopeOrigins g p entry s) (clear : ClearOffers f)
    (trace : Schedule g s n f os t ids)
    (shown : Shown g s t id n (some m)) :
    id ∈ owners p s ∧ LocatedMember g id n m := by
  cases shown with
  | first hit _ _ => exact indexed_slots source hit
  | later hit _ _ other =>
    refine ⟨(indexed_slots source hit).1,?_⟩
    have e := (other m).mp rfl
    rcases (trace.entries clear.1 id n m).2 e with old | ⟨_,slot⟩
    · cases (clear.2 id n m).mpr old
    exact slot

theorem declared_names (source : Completion.ScopeOrigins g p entry s)
    (ok : Aligned s.properties) (slots : DistinctSlots g (owners p s))
    (start : Facts.empty p = .ok f) (call : Facts.extend f g s = .ok t)
    (inside : n.val < g.names.words.val.length) :
    ∃ v, t.offers.declaring.val[n.val]? = some v ∧ v.val.Nodup ∧
      ∀ id m, Shown g s t id n (some m) → id ∈ v.val := by
  obtain ⟨_,v,read,clear,trace⟩ := declaration_order start call inside
  have once := owners_once source
  refine ⟨v,read,trace.distinct slots once,?_⟩
  intro id m shown
  obtain ⟨member,slot⟩ := position source clear trace shown
  exact trace.includes clear.1 ok once member slot shown

theorem Retained.declarations {a : Analysis}
    (source : Completion.ScopeOrigins g p entry s) (ok : Aligned s.properties)
    (slots : DistinctSlots g (owners p s))
    (start : Facts.empty p = .ok f) (call : Facts.extend f g s = .ok t)
    (kept : Retained t a.facts) (names : a.program.names = g.names)
    (members : a.program.members = g.members) (properties : a.scopes.properties = s.properties)
    (inside : n.val < a.program.names.words.val.length) :
    ∃ v, a.facts.offers.declaring.val[n.val]? = some v ∧ v.val.Nodup ∧
      ∀ id m, Shown a.program a.scopes a.facts id n (some m) → id ∈ v.val := by
  rw [names] at inside
  obtain ⟨v,read,once,all⟩ := declared_names source ok slots start call inside
  refine ⟨v,by rwa [kept.declaring],once,?_⟩
  intro id m shown
  apply all id m
  cases shown with
  | first hit atM pub =>
    rw [members] at atM
    rw [properties] at hit
    exact .first hit atM pub
  | later hit atM hidden other =>
    rw [members] at atM
    rw [properties] at hit
    rw [kept.offered] at other
    exact .later hit atM hidden other

end RustM4.Lookup.Census
