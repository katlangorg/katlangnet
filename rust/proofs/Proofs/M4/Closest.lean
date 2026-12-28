import Proofs.M4.LinkStep

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

variable {s : signature.System} {g : graph.Graph} {n : graph.Node} {refs : References}
variable {guard : Option Key}

theorem Guarded.run (path : Guarded s g refs n guard) :
    roles.link_guard_loop n g s refs.facts refs.map = .ok guard := by
  induction path with
  | inserted valid absent =>
    rw [roles.link_guard_loop.eq_def,source valid.place,bind_ok,absent]
  | link valid stored catalog found =>
    rw [link_step valid stored catalog (List.getElem?_eq_getElem valid.node),found]
  | last valid stored catalog absent read stop =>
    rw [link_step valid stored catalog read,absent]
    simp [follow,stop]
  | earlier valid stored catalog absent read more _ ih =>
    rw [link_step valid stored catalog read,absent]
    simp [follow,more,ih]

theorem guarded (path : Guarded s g refs n guard) :
    roles.link_guard g s refs.facts refs.map n = .ok guard := path.run

theorem decide_guard (height : graph.Node → Nat)
    (valid : ∀ i : graph.Node, i.val < g.nodes.val.length → Present g refs i)
    (signatures : ∀ i r, observation refs i = some r → Catalog s r.receiver)
    (below : ∀ (i : graph.Node) e r m, g.nodes.val[i.val]? = some e →
      observation refs i = some r → continueAt e.term r.route = some m →
      m.val < g.nodes.val.length ∧ height m < height i)
    (bound : n.val < g.nodes.val.length) :
    ∃ guard, Guarded s g refs n guard ∧
      roles.link_guard g s refs.facts refs.map n = .ok guard := by
  generalize equation : height n = depth
  induction depth using Nat.strongRecOn generalizing n with
  | ind depth ih =>
    have here := valid n bound
    have read := List.getElem?_eq_getElem bound
    generalize h : g.nodes.val[n.val]'bound = e at read
    suffices path : ∃ k, Guarded s g refs n k from ⟨_,path.choose_spec,guarded path.choose_spec⟩
    cases source : written refs.map n with
    | none => exact ⟨none,.inserted here source⟩
    | some i =>
      have exactRef := List.getElem?_eq_getElem (here.raw _ source)
      generalize atR : refs.facts.references.val[i.val]'(here.raw _ source) = r at exactRef
      have stored : observation refs n = some r := by simp [observation,source,exactRef]
      have catalog := signatures n r stored
      cases answer : witness s r.receiver with
      | some k => exact ⟨_,.link here stored catalog answer⟩
      | none =>
        cases next : continueAt e.term r.route with
        | none => exact ⟨_,.last here stored catalog answer read next⟩
        | some m =>
          obtain ⟨ok,lt⟩ := below n e r m read stored next
          obtain ⟨k,path,_⟩ := ih _ (by rwa [←equation] : height m < depth) ok rfl
          exact ⟨k,.earlier here stored catalog answer read next path⟩

end RustM4.Roles
