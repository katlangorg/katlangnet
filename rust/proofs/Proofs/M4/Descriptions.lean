import Proofs.M4.TokenPaths
import Proofs.M4.Views
import Relations.M4.Coherence

/-! Construct a complete description for any reachable parent. Every
index and every variable-size key extension is justified before use. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel RustM2 Structural
open katlang_kernel.admission.provenance

variable {g : graph.Graph} {d : Diagram} {p : graph.Parent}

private theorem key_fields (ps : Vec graph.Pattern) (ids : Vec graph.Member) (ns : Vec graph.Node)
    (small : Small ps.val) (many : Small ids.val) (items : Small ns.val) :
    ∃ (v a b c e f : Symbols),
      alloc.vec.Vec.push (alloc.vec.Vec.new _) (Slice.len (alloc.vec.Vec.deref ps)) = .ok v ∧
      description_loop0 ⟨alloc.vec.Vec.deref ps,0⟩ v = .ok a ∧
      alloc.vec.Vec.push a (alloc.vec.Vec.len ids) = .ok b ∧
      description_loop1 ⟨alloc.vec.Vec.deref ids,0⟩ b = .ok c ∧
      alloc.vec.Vec.push c (Slice.len (alloc.vec.Vec.deref ns)) = .ok e ∧
      description_loop2 ⟨alloc.vec.Vec.deref ns,0⟩ e = .ok f ∧
      f.val.length + 2 * 300 ≤ Usize.max := by
  unfold Small at small many items
  have space := RustM2.room
  obtain ⟨v,push,eq⟩ := RustM2.push (alloc.vec.Vec.new _) (Slice.len (alloc.vec.Vec.deref ps))
    (by simp; omega)
  have length : v.val.length = 1 := by simp [eq]
  obtain ⟨a,step,size⟩ := parameter_names (rest_start (alloc.vec.Vec.deref ps))
    (v := v) (by simp only [deref_val]; omega)
  rw [deref_val] at size
  obtain ⟨b,put,eqb⟩ := RustM2.push a (alloc.vec.Vec.len ids) (by omega)
  have blen : b.val.length = a.val.length + 1 := by simp [eqb]
  obtain ⟨c,copy,more⟩ := member_ids (rest_start (alloc.vec.Vec.deref ids))
    (v := b) (by simp only [deref_val]; omega)
  rw [deref_val] at more
  obtain ⟨e,add,eqe⟩ := RustM2.push c (Slice.len (alloc.vec.Vec.deref ns)) (by omega)
  have elen : e.val.length = c.val.length + 1 := by simp [eqe]
  obtain ⟨f,final,last⟩ := open_ids (rest_start (alloc.vec.Vec.deref ns))
    (v := e) (by simp only [deref_val]; omega)
  rw [deref_val] at last
  exact ⟨v,a,b,c,e,f,push,step,put,copy,add,final,by omega⟩

theorem level_payload {count : Nat}
    (bodies : ∀ a ∈ g.bodies.val, Bounds.Body g count a)
    (sizes : Payloads g) (layout : Layout g .Evaluation d) (here : preflight.Part.Level p ∈ d.nodes)
    (below : Below d (.Level p) 300) (encoding : Encoding g.levels.val) :
    ∃ l k b, graph.Graph.level g p = .ok l ∧ description g p = .ok k ∧ invalid g p = .ok b := by
  obtain ⟨l,a,read,body,more⟩ := described_level layout here
  have member := List.mem_of_getElem? ((Admit.body_iff ..).mp body)
  obtain ⟨opens,output,patterns,_⟩ := bodies a member
  let ps := g.patterns.val[a.parameters.val]
  let xs := g.rows.val[a.opens.val]
  have psAt : g.patterns.val[a.parameters.val]? = some ps := List.getElem?_eq_getElem patterns
  have xsAt : g.rows.val[a.opens.val]? = some xs := List.getElem?_eq_getElem opens
  have head : graph.Graph.items g a.parameters = .ok (alloc.vec.Vec.deref ps) := by
    simp [graph.Graph.items,fetch,psAt]
  have targets : graph.Graph.bundle_items g a.opens = .ok (alloc.vec.Vec.deref xs) := by
    simp [graph.Graph.bundle_items,fetch,xsAt]
  obtain ⟨v,w,u,y,z,t,push,step,put,copy,add,final,limit⟩ :=
    key_fields ps a.properties xs (sizes.groups _ (List.mem_of_getElem? psAt))
      (sizes.members _ member) (sizes.rows _ (List.mem_of_getElem? xsAt))
  have rest : ∀ q, a.parent = some q → preflight.Part.Level q ∈ d.nodes ∧ Below d (.Level q) 300 := by
    intro q up
    have edge := more q up
    exact ⟨layout.closed _ here _ edge, (below.drop edge).2.raise (Nat.sub_le ..)⟩
  obtain ⟨r,finish⟩ := parent_key layout encoding rest limit
  have done : ∃ k, description g p = .ok k := by
    simp only [description,catalog.Key.new,read,body,head,targets,bind_ok,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      core.slice.Slice.iter,push,step,put,copy,add,final,finish]
    exact ⟨_,rfl⟩
  obtain ⟨k,pack⟩ := done
  have out := List.getElem?_eq_getElem output
  have clean : ∃ b, invalid g p = .ok b := by
    simp only [invalid,read,body,bind_ok,core.option.Option.is_some,(uniqueToken encoding read).2,
      graph.Graph.bundle_items,fetch,deref_val,out,core.slice.Slice.is_empty,
      alloc.vec.Vec.is_empty,alloc.vec.Vec.length]
    repeat' split
    all_goals exact ⟨_,rfl⟩
  exact ⟨l,k,clean.choose,read,pack,clean.choose_spec⟩

end RustM4.Host
