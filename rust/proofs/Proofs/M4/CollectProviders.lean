import Proofs.M4.Gather

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts}
variable {c : Changes} {i : graph.Instance} {a : Summary} {b : graph.Algorithm}
variable {ns : List graph.Node} {sizes : List Nat}

def writeSummary (f : Facts) (i : graph.Instance) (a : Summary) :=
  {f with summaries := RustM3.write f.summaries i a}

theorem editSummary (read : f.summaries.val[i.val]? = some a) :
    Facts.edit f i = .ok (a,writeSummary f i) := by
  have update : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Summary) f.summaries.slice i =
      .ok (f.summaries.val[i.val]?,f.summaries.slice.set_opt i) := RustM3.update _ _
  simp [Facts.edit,lift,alloc.vec.Vec.deref_mut,update,read]
  rfl

theorem frozen (read : f.summaries.val[i.val]? = some a) (fixed : a.closed = true)
    (g : graph.Graph) (s : scope.Scopes) (c : Changes) :
    opens.Facts.providers f g s i c = .ok (f,c) := by
  simp [opens.Facts.providers,summary read,fixed]

theorem providers (valid : Addressed g f) (aligned : Aligned s.properties) (known : Indexed g s)
    (ok : Published g f) (read : f.summaries.val[i.val]? = some a) (active : a.closed = false)
    (body : g.bodies.val[i.val]? = some b) (written : containsRows g b.opens ns)
    (paths : List.Forall₂ (Depth g) ns sizes)
    (room : c.dependencies.val.length + sizes.sum ≤ Usize.max)
    (indexOK : Aligned f.offers.provided)
    (slots : f.offers.provided.entries.val.length + ns.length ≤ Usize.max) :
    ∃ t d, opens.Facts.providers f g s i c = .ok (t,d) ∧ Providers g s f i ns t := by
  obtain ⟨index,setup,keys⟩ := Keys.empty
  obtain ⟨v,rows,eq⟩ := source_rows written
  have rest : Rest ⟨v,0⟩ ns := by simp [Rest,eq]
  obtain ⟨u,last,vs,closed,run,grouped,unique,same,_,final⟩ :=
    gather valid aligned known ok rest paths keys true room (by simp [←eq]) i indexOK slots
  have again : u.summaries.val[i.val]? = some a := by rw [same,read]
  let t := writeSummary u i {a with providers := vs,closed}
  have layout : Providers g s f i ns t :=
    ⟨⟨u,a,vs,closed,read,grouped,unique,RustM3.write_val ..,rfl⟩,final.layout⟩
  suffices completed : ∃ d, opens.Facts.providers f g s i c = .ok (t,d) from
    ⟨t,completed.choose,completed.choose_spec,layout⟩
  simp only [opens.Facts.providers,summary read,active,Bool.false_eq_true,↓reduceIte,
    setup,bind_ok,(Admit.body_iff g _ _).mpr body,rows,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  simp [run,summary again,editSummary again]
  cases closed <;> simp [t]
  split <;> simp

end RustM4.Lookup
