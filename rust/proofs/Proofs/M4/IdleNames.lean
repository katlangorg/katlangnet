import Proofs.M4.PreludeOrigin

/-! The two prelude namespaces contain only public declarations
whose word slots are present. This includes paired Math aliases
and all supplied host operations. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel SourceImage Ownership

variable {g : graph.Graph} {p : prelude.Prelude} {ops : Slice prelude.Operation}
  {base math : graph.Algorithm} {m : graph.Member}

def Public (g : graph.Graph) (m : graph.Member) : Prop :=
  ∃ x, g.members.val[m.val]? = some x ∧ x.public = true ∧ x.name.val < g.names.words.val.length

structure Namespace (g : graph.Graph) (a : graph.Algorithm) : Prop where
  kind : a.kind = .Native .Namespace
  fields : ∀ m ∈ a.properties.val, Public g m

theorem accessible {owner data body} (entry : Declares g owner data m body) : Public g m := by
  obtain ⟨_,word,stored⟩ := entry
  obtain ⟨_,get,_⟩ := Option.map_eq_some_iff.mp word
  exact ⟨_,stored,rfl,(List.getElem?_eq_some_iff.mp get).choose⟩

private theorem corresponding {α β} {R : α → β → Prop} {xs ys} (rel : List.Forall₂ R xs ys)
    {b} (hit : b ∈ ys) : ∃ a, R a b := by
  induction rel with
  | nil => cases hit
  | cons head _ ih =>
    rcases List.mem_cons.mp hit with rfl | rest
    · exact ⟨_,head⟩
    exact ih rest

private theorem exports {owner data names} (items : List.Forall₂ (Offers g owner) data names)
    (hit : m ∈ names.map Prod.fst) : Public g m := by
  obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨_,offer⟩ := corresponding items mem
  exact accessible offer.1

theorem namespaces_public (cat : Catalogue g p ops) (data : Outer g p base math) :
    Namespace g base ∧ Namespace g math := by
  obtain ⟨_,_,_,_,builtins,directive,id,pairs,extra,standardAt,load,mathAt,paired,
    supplied,top,group,_⟩ := cat
  obtain ⟨_,_,body,kind,_,_,_,_,fields,_⟩ := top
  obtain ⟨_,_,module,other,_,_,_,_,names,_⟩ := group
  cases Option.some.inj (body.symm.trans data.bindings.1)
  cases Option.some.inj (module.symm.trans data.module.1)
  refine ⟨⟨kind,?_⟩,other,?_⟩
  · intro m hit
    simp only [fields,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with ((built | (rfl | rfl)) | pair) | also
    · exact exports standardAt built
    · exact accessible load.1
    · exact accessible mathAt
    · obtain ⟨ids,mem,rfl⟩ := List.mem_map.mp pair
      obtain ⟨_,_,decl⟩ := corresponding paired mem
      exact accessible decl
    exact exports supplied also
  intro m hit
  rw [names] at hit
  obtain ⟨ids,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨_,off,_⟩ := corresponding paired mem
  exact accessible off.1

theorem acquired_catalogue {t d profile resources l} (seen : Acquired t d profile ops resources l) :
    Catalogue l.program l.prelude ops := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cat,_⟩ := seen
  exact cat

end RustM4.Configured.Idle
