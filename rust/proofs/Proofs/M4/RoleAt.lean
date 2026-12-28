import Relations.M4.Roles
import Proofs.M4.SingleTier
import Proofs.M4.Consumers

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

variable {g : graph.Graph} {refs : References} {n : graph.Node}

theorem positions (kind : Slots) (index : Usize) (known : Bool) (guard : Option Key) :
    (do let value ← roles.position kind index known
        roles.role value guard) = .ok (argument kind index.val known guard) := by
  cases kind <;> cases known <;> cases guard
  all_goals first
    | rw [callback]; simp [valueSlot,argument,roles.role,Option.elim]
    | simp [argument,roles.position,roles.role,Option.elim]
  all_goals split_ifs <;> rfl

theorem slot {id : Option graph.Instance}
    (inside : ∀ i, id = some i → i.val < g.bodies.val.length) :
    roles.slots g id = .ok (argumentsOf g id) := by
  cases id with
  | none => rfl
  | some i =>
    have get := List.getElem?_eq_getElem (inside i rfl)
    let a := g.bodies.val[i.val]'(inside i rfl)
    have read : g.bodies.val[i.val]? = some a := get
    simp [roles.slots,(Admit.body_iff g _ _).mpr read,argumentsOf,read]
    cases a.kind <;> try rfl
    rename_i c
    cases c <;> rfl

theorem form (term : graph.Term) : roles.bare term = .ok (bare term) := by
  cases term <;> try rfl
  rename_i _ _ _ args _
  cases args <;> rfl

theorem source {m : overlay.Map} (bounds : n.val < m.places.val.length) :
    overlay.Map.source m n = .ok (written m n) := by
  have get := List.getElem?_eq_getElem bounds
  simp [overlay.Map.source,overlay.Map.at,fetch,get,written]
  cases m.places.val[n.val].origin <;> rfl

theorem reference {f : Facts} {r : Reference} (h : f.references.val[n.val]? = some r) :
    Facts.reference f n = .ok r := by simp [Facts.reference,fetch,h]

theorem target (f : Facts) {i : graph.Instance} {a : Summary}
    (read : f.summaries.val[i.val]? = some a) :
    roles.invocation f i = .ok (endpoint i a.endpoint) := by
  rw [roles.invocation,Lookup.summary read,bind_ok]
  cases a.endpoint <;> rfl

theorem lookup (valid : Present g refs n) : roles.References.member refs g n =
    .ok (member g refs n) := by
  have read := List.getElem?_eq_getElem valid.node
  rw [roles.References.member,source valid.place,bind_ok]
  cases place : written refs.map n with
  | none => simp [member,observation,place]
  | some i =>
    have get := List.getElem?_eq_getElem (valid.raw _ place)
    generalize val : g.nodes.val[n.val]'valid.node = e at read
    generalize atR : refs.facts.references.val[i.val]'(valid.raw _ place) = r at get
    simp only [reference get,(Admit.expr_iff g _ _).mpr read,bind_ok]
    simp [member,observation,read,place,get]
    cases e.term <;> try rfl
    · simp only [declared]
      cases r.resolution <;> try rfl
      simp [«structure».Facts.recovered_member,scope.Index.len,valid.uniqueNames]
    · simp only [declared]
      cases r.route <;> rfl

theorem reached {m : graph.Member} {p : graph.Property}
    (atM : g.members.val[m.val]? = some p)
    (size : p.body.val < refs.facts.summaries.val.length) :
    Aeneas.Std.bind (graph.Graph.property g m) (fun q => roles.invocation refs.facts q.body) =
      .ok (invoked g refs m) := by
  have read := List.getElem?_eq_getElem size
  simp [invoked,atM,(Admit.property_iff g _ _).mpr atM,read,target _ read]

theorem callable (valid : Present g refs n) : roles.References.callable refs g n =
    .ok (callee g refs n) := by
  rw [roles.References.callable,lookup valid,bind_ok]
  cases get : member g refs n with
  | none => simp [callee,get]
  | some m =>
    obtain ⟨p,atM,size⟩ := valid.property m get
    by_cases same : m = refs.facts.prelude.directive
    · simp [callee,get,same]
    · simpa [callee,get,same] using reached atM size

theorem first_read (valid : Present g refs n) : roles.References.first refs g n =
    .ok (first g refs n) := by
  rw [roles.References.first,source valid.place,bind_ok]
  cases place : written refs.map n with
  | none => simp [first,observation,place]
  | some i =>
    have get := List.getElem?_eq_getElem (valid.raw _ place)
    generalize refs.facts.references.val[i.val]'(valid.raw _ place) = r at get
    have stored : observation refs n = some r := by simp [observation,place,get]
    have pick : «structure».Resolution.member r.resolution = .ok (selected r.resolution) := by
      cases r.resolution <;> rfl
    simp only [reference get,bind_ok,pick]
    cases found : selected r.resolution with
    | none => simp [first,stored,found]
    | some m =>
      obtain ⟨p,atM,size⟩ := valid.choice r m stored found
      simpa [first,stored,found] using reached atM size

end RustM4.Roles
