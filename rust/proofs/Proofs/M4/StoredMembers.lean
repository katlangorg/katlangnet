import Relations.M4.Offers
import Proofs.M4.EagerScope

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure»

variable {g : graph.Graph} {s : scope.Scopes} {n : graph.Name}
variable {p : prelude.Prelude} {base math a : graph.Algorithm}

def Stored (g : graph.Graph) (n : graph.Name) (answer : Option graph.Member) : Prop :=
  ∀ m, answer = some m → ∃ p, g.members.val[m.val]? = some p ∧ p.name = n

def Catalogued (g : graph.Graph) (s : scope.Scopes) : Prop :=
  ∀ i n, ∃ out, Exact s.properties i n out ∧ Stored g n out

theorem Catalogued.indexed (h : Catalogued g s) : Indexed g s := by
  intro i n m entry
  obtain ⟨_,known,whereAt⟩ := h i n
  exact whereAt m ((known m).mpr entry)

theorem Stored.either {x y} (a : Stored g n x) (b : Stored g n y) : Stored g n (x.or y) := by
  cases x
  · exact b
  exact a

theorem fromMembers (g : graph.Graph) (owner i n : Usize) (a : graph.Algorithm) :
    Stored g n (pick owner i n (membersOf g a)) := by
  have one : ∀ k ∈ membersOf g a, ∃ p, g.members.val[k.2.val]? = some p ∧ p.name = k.1 := by
    intro k hit
    obtain ⟨m,_,get⟩ := List.mem_filterMap.mp hit
    unfold declared at get
    obtain ⟨p,read,eq⟩ := Option.map_eq_some_iff.mp get
    subst k
    exact ⟨p,read,rfl⟩
  generalize membersOf g a = all at one ⊢
  induction all with
  | nil => simp [pick,Stored]
  | cons k ks ih =>
    obtain ⟨key,m⟩ := k
    rw [pick]
    split
    next condition =>
      obtain ⟨_,rfl⟩ := condition
      intro v found
      cases found
      exact one (n,m) (by simp)
    exact ih (fun k member => one k (List.mem_cons_of_mem _ member))

theorem fromScopes {t xs ys} (start : namespaces g p base math s.properties)
    (trace : Prefix g p s xs t ys) : Catalogued g t := by
  induction trace with
  | refl =>
    intro i n
    exact ⟨_,start i n,(fromMembers g p.owner i n base).either (fromMembers g p.math i n math)⟩
  | next _ ev old =>
    cases ev with
    | shared | present | last | child => exact old
    | occurrence _ _ _ _ record =>
      unfold Catalogued
      rw [record.properties]
      exact old
    | @openLevel e a _ _ _ _ _ _ placed =>
      intro i n
      obtain ⟨_,read,ok⟩ := old i n
      exact ⟨_,placed.declarations i n _ read,ok.either (fromMembers g e.body i n a)⟩

/-- The second table holds declarations of the graph. -/
structure Published (g : graph.Graph) (f : Facts) : Prop where
  table : Aligned f.offered
  stored : ∀ i n m, Entry f.offered i n m → ∃ p, g.members.val[m.val]? = some p

theorem shows {f : Facts} (aligned : Aligned s.properties) (known : Indexed g s)
    (table : Aligned f.offered) (i : graph.Instance) (n : graph.Name) :
    ∃ out, Shown g s f i n out := by
  obtain ⟨ans,_,exactly⟩ := Ownership.indexed aligned i n
  cases ans with
  | none => exact ⟨none,.absent exactly⟩
  | some m =>
    have hit := (exactly m).mp rfl
    obtain ⟨member,atM,_⟩ := known _ _ _ hit
    cases showAt : member.public with
    | true => exact ⟨some m,.first hit atM showAt⟩
    | false =>
      obtain ⟨out,_,rule⟩ := Ownership.indexed table i n
      exact ⟨out,.later hit atM showAt rule⟩

theorem Shown.stored {f : Facts} {i : graph.Instance} {m : graph.Member}
    (h : Shown g s f i n (some m)) (ok : Published g f) :
    ∃ p, g.members.val[m.val]? = some p := by
  cases h with
  | first _ member _ => exact ⟨_,member⟩
  | later _ _ _ other => exact ok.stored _ _ _ ((other m).mp rfl)

theorem offer_list {f : Facts} (aligned : Aligned s.properties) (known : Indexed g s)
    (table : Aligned f.offered) (n : graph.Name) (ps : List Provider) :
    ∃ ms, Offers g s f n ps ms := by
  induction ps with
  | nil => exact ⟨[],.none⟩
  | cons p tail ih =>
    obtain ⟨ms,rest⟩ := ih
    obtain ⟨ans,rule⟩ := shows aligned known table p.key n
    cases ans with
    | none => exact ⟨ms,.silent rule rest⟩
    | some m => exact ⟨m::ms,.shown rule rest⟩

end RustM4.Lookup
