import Proofs.M4.StoredMembers

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {n : graph.Name}
variable {i : graph.Instance} {m : graph.Member} {ms : List graph.Member}
variable {a : Summary}

theorem summary (read : f.summaries.val[i.val]? = some a) : Facts.summary f i = .ok a := by
  simp [Facts.summary,fetch,read]

theorem property (index : Aligned s.properties) (hit : Entry s.properties i n m) :
    scope.Scopes.member s i n = .ok (some m) := by
  obtain ⟨_,read,known⟩ := indexed index i n
  rw [(known m).mpr hit] at read
  simp [scope.Scopes.member,read]

theorem miss (index : Aligned s.properties) (no : Exact s.properties i n none) :
    scope.Scopes.member s i n = .ok none := by
  simp [scope.Scopes.member,searchable index _ _ _ no]

theorem Shown.run {out} (index : Aligned s.properties) (table : Aligned f.offered)
    (h : Shown g s f i n out) : Facts.public_member f g s i n = .ok out := by
  cases h with
  | absent no => simp [Facts.public_member,miss index no]
  | first hit atM visible =>
    simp [Facts.public_member,property index hit,(Admit.property_iff g _ _).mpr atM,visible]
  | later hit atM hidden other =>
    simp only [Facts.public_member,property index hit,(Admit.property_iff g _ _).mpr atM,hidden,
      searchable table _ _ _ other,bind_ok,Bool.false_eq_true,↓reduceIte]
    cases out <;> rfl

end RustM4.Lookup
