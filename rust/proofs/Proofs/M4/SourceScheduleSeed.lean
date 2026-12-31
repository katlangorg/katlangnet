import Proofs.M4.SourceScheduleUnion

/-! Initial name read for a selected body. The physical preflight
bounds the alias spine. A bare read may be screened out before
joining, so a charge and insertion arise only for a returned name. -/

namespace RustM4.Configured.Schedule.Collection

open Aeneas.Std katlang_kernel Structural Ownership HostRules HostRules.Regions

variable {g : graph.Graph} {s : Order} {d : Diagram} {p : Part}
  {links : Aliases} {i : graph.Instance} {m : Meter}

private theorem dependency (layout : Layout g .Evaluation d) (here : .Body i ∈ d.nodes)
    (depth : Structural.Below d (.Body i) 300) (index : Aligned links) :
    ∃ o, admission.regions.dependency g links i = .ok o := by
  have edges : Children g false (.Body i) (d.edges (.Body i)) := layout.arcs _ here
  generalize eq : d.edges (.Body i) = es at edges
  cases edges with
  | @body _ a _ read _ _ =>
    have get := (Admit.body_iff ..).mpr read
    cases kind : a.kind with
    | Alias t ref flag =>
      have path : rowEdge t ∈ d.edges (.Body i) := by
        simp [eq,bodyEdges,contents,payload,kind]
      obtain ⟨_,_,e,spine,slot⟩ :=
        Admit.Walk.dot_trace layout (layout.closed _ here _ path) (depth.drop path).2 t rfl
      obtain ⟨x,first⟩ := spine.start
      have head : ∃ n, admission.order.alias_head g i = .ok n := by
        simp only [admission.order.alias_head,get,bind_ok,kind,Admit.Walk.head_loop spine,
          (Admit.expr_iff ..).mpr slot]
        cases e.term <;> exact ⟨_,rfl⟩
      simp only [admission.regions.dependency,get,kind,bind_ok,(Admit.expr_iff ..).mpr first]
      cases form : x.term <;> try exact head
      rename_i n
      obtain ⟨o,answer,_⟩ := indexed index n 0#usize
      simp only [answer,bind_ok]
      cases o
      · exact ⟨none,rfl⟩
      exact head
    | _ => exact ⟨none,by simp [admission.regions.dependency,admission.order.alias_head,get,kind]⟩

theorem start (layout : Layout g .Evaluation d) (here : p ∈ d.nodes)
    (depth : Structural.Below d p 300) (members : Aligned s.members)
    (index : Aligned links) (account : Account g m) :
    ∃ u w v, admission.regions.Union.new (level p) = .ok u ∧
      seed u g s links m (level p) = .ok (w,v) ∧ Funded g v w := by
  obtain ⟨t,run,ok,len,_⟩ := Ownership.empty Unit
  let u : Group := ⟨level p,alloc.vec.Vec.new _,t⟩
  have first : Funded g u m := ⟨account,fun _ => ⟨ok,by simp [u,len],by simp [u]⟩⟩
  have make : admission.regions.Union.new (level p) = .ok u := by
    simp [admission.regions.Union.new,u,run]
  cases p
  case Body j =>
    obtain ⟨o,read⟩ := dependency layout here depth index
    cases o with
    | none => exact ⟨u,m,u,make,by simp [seed,HostRules.Regions.level,read],first⟩
    | some n =>
      obtain ⟨b,w,v,pay,add,more⟩ := single members first n
      exact ⟨u,w,v,make,by simp only [seed,HostRules.Regions.level,read,bind_ok,pay,uncurry_apply_pair,add],more⟩
  all_goals exact ⟨u,m,u,make,rfl,first⟩

end RustM4.Configured.Schedule.Collection
