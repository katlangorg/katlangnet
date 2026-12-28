import Proofs.M4.SignatureRows
import Proofs.M4.Prefix

/-! Composition from the inferred root and the exposure pass's sets to
the stored row certificate or the whole-root rule. Both outcomes are
obtained without a successful-return premise. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel RustM2

theorem snapshot {it : Iter graph.Member} {ms : List graph.Member}
    (rest : Rest it ms) (v : Vec graph.Member) (room : v.val.length + ms.length ≤ Usize.max) :
    ∃ r, exposure.rows.Flow.row_inputs_loop it v = .ok r ∧ r.val = v.val ++ ms := by
  induction ms generalizing it v with
  | nil =>
    rw [exposure.rows.Flow.row_inputs_loop,exhausted rest,bind_ok]
    exact ⟨_,rfl,by simp⟩
  | cons m ms ih =>
    obtain ⟨k,get,more'⟩ := more rest
    simp only [List.length_cons] at room
    obtain ⟨w,push,eq⟩ := RustM2.push v m (by omega)
    rw [exposure.rows.Flow.row_inputs_loop,get]
    obtain ⟨r,run,saved⟩ := ih more' w (by simp [eq];omega)
    exact ⟨r,by simp [push,run],by simp [saved,eq]⟩

private theorem calculate (flow : exposure.Flow) (root : graph.Instance) (valid : ValidRows flow)
    (sig : List graph.Name) (keys : scope.Index Usize) (order : Vec Bucket)
    (init : Initialized keys order sig) :
    ∃ s v first,
      exposure.rows.Flow.charge_rows flow root keys (alloc.vec.Vec.deref order) = .ok s ∧
      exposure.rows.transpose s (alloc.vec.Vec.len flow.row_slots) = .ok (v,first) ∧
      Required sig (refers flow root) flow.row_slots.val.length (v.val.map (·.val)) ∧
      ((flow.row_slots.val.length ≤ first.val ∧ ∀ j, j < flow.row_slots.val.length →
        inOrder sig (refers flow root j) = []) ∨
       (first.val < flow.row_slots.val.length ∧
        ∃ ns, First (v.val.map (·.val)) first.val ns)) := by
  obtain ⟨s,get,names,checked,exactly⟩ := charges valid root init.stored init.address
  obtain ⟨v,first,run,t⟩ := transpose s (alloc.vec.Vec.len flow.row_slots) (by simpa using checked)
  have size : (alloc.vec.Vec.len flow.row_slots).val = flow.row_slots.val.length := by simp
  rw [size] at t
  have req := exact_rows t (by rw [names]; exact init.address.distinct) (refers flow root) exactly
  rw [names] at req
  refine ⟨s,v,first,get,run,req,?_⟩
  by_cases lt : first.val < flow.row_slots.val.length
  · exact .inr ⟨lt,_,earliest t lt⟩
  have le := Nat.le_of_not_gt lt
  left
  refine ⟨le,?_⟩
  intro j hj
  have found := req.2.2 j hj
  rw [read t j hj, (absent t).mp le j hj] at found
  exact (Option.some.inj found).symm

theorem computed (flow : exposure.Flow) (valid : ValidRows flow)
    {g : graph.Graph} {root : graph.Instance} {a : graph.Algorithm}
    (stored : g.bodies.val[root.val]? = some a)
    (inferred : a.kind = .Inferred)
    {v : Vec graph.Pattern} (params : g.patterns.val[a.parameters.val]? = some v)
    (required : Cardinality.required v.val = true) {ps : List graph.Pattern}
    (tree : Patterns.Expansion g v.val ps) (space : (Patterns.binders ps).length ≤ Usize.max) :
    ∃ answer, exposure.rows.Flow.row_inputs flow g (some root) = .ok answer ∧
      match answer with
      | none => ∀ j, j < flow.row_slots.val.length →
          inOrder (Patterns.binders ps) (refers flow root j) = []
      | some r => Current r root a ∧
        Required (Patterns.binders ps) (refers flow root) flow.row_slots.val.length
          (r.names.val.map (·.val)) ∧ ∃ ns, First (r.names.val.map (·.val)) r.first.val ns := by
  obtain ⟨keys,order,sig,init⟩ := signature params tree space
  obtain ⟨s,names,first,get,run,facts,cases'⟩ := calculate flow root valid _ _ _ init
  have len : (alloc.vec.Vec.len names).val = flow.row_slots.val.length := by
    simpa using facts.2.1
  have back : alloc.vec.Vec.deref (⟨s⟩ : Vec Bucket) = s := by apply Slice.ext;exact RustM2.deref_val _
  have front : alloc.vec.Vec.deref order = order.slice := by apply Slice.ext;exact RustM2.deref_val _
  rw [front] at get
  simp [exposure.rows.Flow.row_inputs,body stored,inferred,
    Cardinality.requires _ _ _ params,required,sig,lift,alloc.vec.Vec.deref_mut,get,back,run]
  simp at len
  rcases cases' with ⟨le,empty⟩|⟨lt,hit⟩
  · have no : names.val.length ≤ first.val := by omega
    rw [ite_eq_left no]
    exact ⟨_,rfl,empty⟩
  · have yes : ¬ names.val.length ≤ first.val := by omega
    have rest : Rest ⟨alloc.vec.Vec.deref a.properties,0⟩ a.properties.val := by simp [Rest]
    obtain ⟨m,save,eq⟩ := snapshot rest (alloc.vec.Vec.new _) (by simp)
    rw [ite_eq_right yes]
    simp only [core.slice.Slice.iter,bind_ok,save]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,inferred,by simp [eq]⟩,facts,hit⟩

theorem unnecessary (flow : exposure.Flow) {g : graph.Graph} {root : graph.Instance}
    {a : graph.Algorithm} {v : Vec graph.Pattern}
    (stored : g.bodies.val[root.val]? = some a) (params : g.patterns.val[a.parameters.val]? = some v)
    (zero : Cardinality.required v.val = false) :
    exposure.rows.Flow.row_inputs flow g (some root) = .ok none := by
  cases kind : a.kind <;>
    simp [exposure.rows.Flow.row_inputs,body stored,kind,Cardinality.requires _ _ _ params,zero]

end RustM4.Rows
