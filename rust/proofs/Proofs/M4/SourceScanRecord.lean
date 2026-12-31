import Proofs.M4.AppendStamp

/-! Storage for a source declaration scan. Keep the two charges
separate. One new body can extend the log and alias tables once,
whereas its member table needs at most one slot per property. -/

namespace RustM4.SourceAdmission.Scan

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph Admit.Walk

variable {g : graph.Graph} {s : Order} {i : graph.Instance} {a : graph.Algorithm}
  {d : Diagram} {n k : Nat}

structure Capacity (s : Order) (n k : Nat) : Prop where
  before : s.before.val.length ≤ n
  ids : Bounded s.identities n
  heads : Bounded s.heads n
  members : Aligned s.members
  length : s.members.entries.val.length ≤ k

theorem Capacity.more {m l} (t : Capacity s n k) (parts : n ≤ m) (cost : k ≤ l) :
    Capacity s m l :=
  ⟨t.before.trans parts,t.ids.weaken parts,t.heads.weaken parts,t.members,t.length.trans cost⟩

private theorem names {ms : List graph.Member} {it} (tail : Rest it ms)
    (known : ∀ m ∈ ms, ∃ p, g.members.val[m.val]? = some p)
    (valid : Capacity s n k) (room : k + ms.length ≤ Usize.max) :
    ∃ r, admission.order.Order.record_loop it s g i = .ok r ∧
      Capacity r n (k + ms.length) ∧ r.after = s.after ∧ r.shared = s.shared := by
  induction ms generalizing it s k with
  | nil =>
    rw [admission.order.Order.record_loop,exhausted tail,bind_ok]
    exact ⟨s,rfl,valid,rfl,rfl⟩
  | cons m ms ih =>
    obtain ⟨u,get,rest⟩ := RustM2.more tail
    obtain ⟨p,read⟩ := known m List.mem_cons_self
    have prop := (Admit.property_iff ..).mpr read
    have size := valid.length
    rw [List.length_cons] at room
    obtain ⟨fresh,t,put,ok,_,change⟩ :=
      Ownership.insert valid.members i p.name m (by omega)
    have limit : t.entries.val.length ≤ k + 1 := by
      split at change
      · rw [change.1,List.length_append,List.length_singleton]
        omega
      rw [change]
      omega
    obtain ⟨dup,step⟩ : ∃ dup, admission.order.Order.record_loop it s g i =
        admission.order.Order.record_loop u {s with members := t, duplicate := dup} g i := by
      rw [admission.order.Order.record_loop,get,bind_ok]
      cases fresh
      · cases old : s.duplicate with
        | none => exact ⟨some m,by simp [prop,put,core.option.Option.is_none]⟩
        | some x => exact ⟨some x,by simp [prop,put,core.option.Option.is_none]⟩
      exact ⟨s.duplicate,by simp [prop,put]⟩
    have next : Capacity {s with members := t, duplicate := dup} n (k+1) :=
      ⟨valid.before,valid.ids,valid.heads,ok,limit⟩
    obtain ⟨r,run,good,after,shared⟩ :=
      ih rest (fun j h => known j (List.mem_cons_of_mem _ h)) next (by omega)
    exact ⟨r,step.trans run,good.more le_rfl (by rw [List.length_cons]; omega),after,shared⟩

private theorem head (plan : Layout g .Evaluation d) (here : .Body i ∈ d.nodes)
    (depth : Below d (.Body i) 300) (read : g.bodies.val[i.val]? = some a) :
    ∃ o, admission.order.alias_head g i = .ok o := by
  have found := (Admit.body_iff ..).mpr read
  cases shape : a.kind with
  | Alias target ref flag =>
    have child : rowEdge target ∈ d.edges (.Body i) := by
      have arcs : Children g false (.Body i) (d.edges (.Body i)) := plan.arcs _ here
      generalize d.edges (.Body i) = es at arcs ⊢
      cases arcs with
      | body slot =>
        cases Option.some.inj (read.symm.trans slot)
        simp [bodyEdges,contents,payload,shape]
    obtain ⟨_,_,e,path,term⟩ :=
      dot_trace plan (plan.closed _ here _ child) (depth.drop child).2 target rfl
    simp only [admission.order.alias_head,found,bind_ok,shape,head_loop path,
      (Admit.expr_iff ..).mpr term]
    cases e.term <;> exact ⟨_,rfl⟩
  | _ => exact ⟨none,by simp [admission.order.alias_head,found,shape]⟩

private theorem start_record (read : g.bodies.val[i.val]? = some a)
    (t : Capacity s n k) (space : n < Usize.max) :
    ∃ r, admission.order.Order.record s g i true = suffix r g a i ∧
      Capacity r (n+1) k ∧ Bounded r.heads n ∧ r.after = s.after ∧ r.shared = s.shared := by
  have found := (Admit.body_iff ..).mpr read
  obtain ⟨b,j,put,ids,_⟩ := t.ids.next a.identity 0#usize space
  obtain ⟨u,add,eq⟩ := RustM2.push s.before i (lt_of_le_of_lt t.before space)
  by_cases native : ∃ v, a.kind = .Native v
  · obtain ⟨v,form⟩ := native
    refine ⟨s,?_,t.more (by omega) le_rfl,t.heads,rfl,rfl⟩
    rw [admission.order.Order.record,found,bind_ok,form]
    simp [suffix,includeHead,core.slice.Slice.iter]
    rfl
  refine ⟨{s with before := u, identities := j, repeated := if b then s.repeated else true},
    ?_,⟨?_,ids,t.heads.weaken (by omega),t.members,t.length⟩,t.heads,rfl,rfl⟩
  · rw [admission.order.Order.record,found,bind_ok]
    cases shape : a.kind <;> simp [shape] at native <;> cases b <;>
      simp [put,add,suffix,includeHead,core.slice.Slice.iter] <;> rfl
  change u.val.length ≤ _
  rw [eq,List.length_append,List.length_singleton]
  exact Nat.add_le_add_right t.before _

theorem record (plan : Layout g .Evaluation d) (here : .Body i ∈ d.nodes)
    (depth : Below d (.Body i) 300) (read : g.bodies.val[i.val]? = some a)
    (known : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p)
    (t : Capacity s n k) (space : n < Usize.max)
    (room : k + a.properties.val.length ≤ Usize.max) :
    ∃ r, admission.order.Order.record s g i true = .ok r ∧
      Capacity r (n+1) (k + a.properties.val.length) ∧ r.after = s.after ∧ r.shared = s.shared := by
  obtain ⟨o,call,valid,prior,after,shared⟩ := start_record read t space
  obtain ⟨title,get⟩ := head plan here depth read
  obtain ⟨j,inserted,cap⟩ : ∃ j, includeHead o g i = .ok {o with heads := j} ∧
      Bounded j (n+1) := by
    rw [includeHead,get,bind_ok]
    cases title with
    | none => exact ⟨_,rfl,valid.heads⟩
    | some key =>
      obtain ⟨_,j,put,ok,_⟩ := prior.next key 0#usize space
      exact ⟨j,by simp [put],ok⟩
  have rest := rest_start (alloc.vec.Vec.deref a.properties)
  rw [deref_val] at rest
  have next : Capacity {o with heads := j} (n+1) k :=
    ⟨valid.before,valid.ids,cap,valid.members,valid.length⟩
  obtain ⟨r,loop,final,same,kept⟩ := names (i := i) rest known next room
  exact ⟨r,by rw [call,suffix,inserted,bind_ok]; exact loop,final,same.trans after,kept.trans shared⟩

end RustM4.SourceAdmission.Scan
