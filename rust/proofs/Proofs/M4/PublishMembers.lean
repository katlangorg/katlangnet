import Proofs.M4.Classified
import Proofs.M4.Priority

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {d : Network} {xs : Site} {f : Flow} {l : Levels}
variable {p : graph.Property} {v : Published} {ns : List Need} {site : graph.Instance}

def publish (g : graph.Graph) (f : Flow) (it : Cursor graph.Property) (vs : Vec Published) :=
  exposure.settle.Flow.classify_loop it f g.levels g.next_identity g.names g.nodes g.rows
    g.links g.patterns g.bodies g.members vs

theorem published_member {m : graph.Member} (prop : g.members.val[m.val]? = some p)
    (location : Valid f.levels (some p.owner) (xs p.owner))
    (available : ∃ q, f.sets.val[p.body.val]? = some q) :
    ∃ o, exposure.settle.Flow.member f g m = .ok o ∧ Positions g xs f p o := by
  obtain ⟨q,hit⟩ := available
  have start : Rest ⟨alloc.vec.Vec.deref q.needs,0⟩ q.needs.val := by simp [Rest]
  obtain ⟨v,placed,mapped⟩ := position_loop (v := alloc.vec.Vec.new _) location start (by simp)
  obtain ⟨o,sortOk,inOrder,_⟩ := sort g v
  refine ⟨o,?_,v.val,by simpa [inputs,hit] using mapped,inOrder⟩
  simp [exposure.settle.Flow.member,(Admit.property_iff ..).mpr prop,exposure.Flow.set,fetch,hit,
    exposure.settle.required,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    placed,sortOk]

theorem ordered (g : graph.Graph) {it : Cursor graph.Property} {ps : List graph.Property}
    {vs : Vec Published} (tail : Rest it.iter ps)
    (locations : ∀ p ∈ ps, Valid f.levels (some p.owner) (xs p.owner) ∧
      ∃ q, f.sets.val[p.body.val]? = some q)
    (addresses : ∀ k p, ps[k]? = some p → g.members.val[it.count.val+k]? = some p)
    (room : it.count.val + ps.length ≤ Usize.max) (space : vs.val.length + ps.length ≤ Usize.max) :
    ∃ ys z, publish g f it vs = .ok z ∧ z.val = vs.val ++ ys ∧
      List.Forall₂ (Positions g xs f) ps ys := by
  induction ps generalizing it vs with
  | nil =>
    exact ⟨[],vs,by rw [publish,exposure.settle.Flow.classify_loop,last tail];simp,
      by simp,.nil⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest,count⟩ := RustM4.advance tail room
    have done := locations p (by simp)
    have ready := fun x h => locations x (List.mem_cons_of_mem p h)
    have prop : g.members.val[it.count.val]? = some p := addresses 0 p rfl
    obtain ⟨o,read,spec⟩ := published_member prop done.1 done.2
    simp only [List.length_cons] at room space
    obtain ⟨w,push,add⟩ := RustM2.push vs o (by omega)
    have later : ∀ k p, ps[k]? = some p → g.members.val[j.count.val+k]? = some p := by
      intro k p h
      rw [show j.count.val+k = it.count.val+(k+1) by omega]
      exact addresses (k+1) p h
    obtain ⟨ys,z,run,eq,all⟩ := ih (vs := w) rest ready later (by omega) (by simp [add];omega)
    refine ⟨o::ys,z,?_,by simp [eq,add],.cons spec all⟩
    rw [publish,exposure.settle.Flow.classify_loop,get,bind_ok]
    simp [read,push]
    exact run

theorem classify (locations : ∀ p ∈ g.members.val,
    Valid f.levels (some p.owner) (xs p.owner) ∧ ∃ q, f.sets.val[p.body.val]? = some q) :
    ∃ z, exposure.settle.Flow.classify f g = .ok z ∧
      List.Forall₂ (Positions g xs f) g.members.val z.val := by
  let it : Cursor graph.Property := ⟨⟨alloc.vec.Vec.deref g.members,0⟩,0#usize⟩
  have start : Rest it.iter g.members.val := by simp [it,Rest]
  obtain ⟨ys,z,run,eq,all⟩ := ordered (vs := alloc.vec.Vec.new _) g start locations (by simp [it])
    (by simp [it]) (by simp)
  refine ⟨z,?_,by simpa [eq] using all⟩
  simpa [exposure.settle.Flow.classify,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,publish,it] using run

theorem solve_members {jobs} (valid : Routed d) (cur : Frontier d f jobs)
    (g : graph.Graph) (members : ∀ p ∈ g.members.val, p.owner.val < d.levels.links.val.length ∧
      p.body.val < d.ports.length) :
    ∃ final, exposure.settle.Flow.solve f = .ok final ∧
      (final.clock.failure = none → Fixed d final ∧ ∃ zs,
        exposure.settle.Flow.classify final g = .ok zs ∧
        List.Forall₂ (Classified d) g.members.val zs.val) := by
  obtain ⟨final,run,done⟩ := solve valid cur
  refine ⟨final,run,fun clean => ?_⟩
  obtain ⟨ok,fixed⟩ := done clean
  obtain ⟨zs,finish,result⟩ := classify (f := final) (xs := d.paths) (g := g)
    (fun p h => by
      obtain ⟨bound,index⟩ := members p h
      obtain ⟨q,stored,_⟩ := ok.address p.body _ (List.getElem?_eq_getElem index)
      exact ⟨by rw [ok.links];exact valid.ancestry _ bound,q,stored⟩)
  exact ⟨fixed,zs,finish,result.imp (fun _ _ proof => classified ok fixed proof)⟩

end RustM4.Access
