import Relations.M4.Host
import Proofs.M4.Iteration
import Proofs.Write

/-! Follow a handle through the actual builder, level allocation,
identification, and public token query. Level storage is initially empty.
The caller registers only unencoded levels. A malicious entry or an unread
declaration is immaterial to the assignment of tokens. -/

namespace RustM4.Host

open Aeneas.Std katlang_kernel RustM2

theorem encoded (p : graph.Parent) (v : graph.Instance) :
    host.encode_level p v = .ok ⟨v,some p,none⟩ := rfl

theorem faithfulness (p q : graph.Parent) (v u : graph.Instance) :
    (∃ l k, host.encode_level p v = .ok l ∧ host.encode_level q u = .ok k ∧
      l.token = k.token) ↔ p = q := by
  simp [encoded]

def header (g : graph.Graph) : Vec graph.HostLevel × Option (List graph.Node) :=
  (g.levels, g.rows.val[0]?.map (·.val))

theorem edited {g i a back} (h : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) : header (back x) = header g := by
  rw [graph.Graph.edit] at h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨⟨o,_⟩,_,h⟩ := returned h
  cases o with
  | none => simp at h
  | some =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl

theorem reserve {g k v g'} (h : graph.Graph.slot g k = .ok (v,g')) :
    header g' = header g := by
  simp only [graph.Graph.slot, graph.Graph.fresh, lift, bind_ok] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rfl

private theorem property {g p m g'} (h : graph.Graph.declare g p = .ok (m,g')) :
    header g' = header g := by
  rw [graph.Graph.declare] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,step,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact edited step _

private theorem properties {it ds g a owner g' a'}
    (tail : Rest it ds) (h : host.declare_loop it g a owner = .ok (g',a')) :
    header g' = header g := by
  induction ds generalizing it g a with
  | nil =>
    rw [host.declare_loop,exhausted tail,bind_ok] at h
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective h)
    rfl
  | cons d ds ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [host.declare_loop,get,bind_ok] at h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨⟨_,_⟩,put,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨_,_,h⟩ := returned h
    exact (ih rest h).trans (property put)

theorem declare {g a owner l g' a'}
    (h : host.declare g a owner l = .ok (g',a')) : header g' = header g := by
  rw [host.declare] at h
  obtain ⟨⟨_,_⟩,opens,h⟩ := returned h
  obtain ⟨⟨_,_⟩,parent,h⟩ := returned h
  simp only [core.slice.Slice.iter,bind_ok] at h
  exact (properties (rest_start _) h).trans ((edited parent _).trans (edited opens _))

private theorem extend {ls : List graph.HostLevel} (before : Encoding ls)
    {i : Usize} (eq : i.val = ls.length) {v : graph.Instance} :
    Encoding (ls ++ [⟨v,some i,none⟩]) := by
  intro j l read
  by_cases lt : j < ls.length
  · rw [List.getElem?_append_left lt] at read
    exact before _ _ read
  rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at read
  have one : j - ls.length < 1 := by
    simpa using (List.getElem?_eq_some_iff.mp read).1
  have len : j = ls.length := by omega
  rw [show j - ls.length = 0 by omega] at read
  cases Option.some.inj read
  exact ⟨⟨i,by omega,rfl⟩,rfl⟩

private theorem register {it entries g access out access'}
    (tail : Rest it entries) (start : Encoding g.levels.val)
    (room : g.levels.val.length + entries.length ≤ Usize.max)
    (h : host.submit_loop it g access = .ok (out,access')) :
    out.levels.val.length = g.levels.val.length + entries.length ∧
    Encoding out.levels.val := by
  induction entries generalizing it g access with
  | nil =>
    rw [host.submit_loop,exhausted tail,bind_ok] at h
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨rfl,start⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rcases x with ⟨level,ps⟩
    rw [host.submit_loop,get,bind_ok] at h
    obtain ⟨⟨view,g1⟩,slot,h⟩ := returned h
    obtain ⟨⟨alg,back⟩,edit,h⟩ := returned h
    simp only [encoded,bind_ok] at h
    obtain ⟨v,put,h⟩ := returned h
    obtain ⟨⟨g2,acc⟩,decl,h⟩ := returned h
    have old : (back {alg with parameters := ps}).levels = g.levels := by
      exact congrArg Prod.fst ((edited edit _).trans (reserve slot))
    rw [old] at put
    simp only [List.length_cons] at room
    have step : g2.levels.val = g.levels.val ++
        [⟨view,some (alloc.vec.Vec.len g.levels),none⟩] := by
      rw [show g2.levels = v from congrArg Prod.fst (declare decl)]
      exact pushed (by omega) put
    have grown : g2.levels.val.length = g.levels.val.length + 1 := by simp [step]
    have held : Encoding g2.levels.val := by
      rw [step]
      exact extend start rfl
    obtain ⟨size,result⟩ := ih rest held (by omega) h
    exact ⟨by simp only [List.length_cons];omega,result⟩

theorem mapping {s : host.Submission} (fresh : Registered s) {g a}
    (h : host.submit_loop ⟨alloc.vec.Vec.deref s.parents,0⟩ s.arena s.access = .ok (g,a)) :
    Maps s g := by
  have valid : Encoding s.arena.levels.val := by
    rw [show s.arena.levels.val = [] from fresh]
    simp [Encoding]
  obtain ⟨len,held⟩ := register (rest_start _) valid
    (by simp [Registered] at fresh; simp [fresh]) h
  unfold Registered at fresh
  exact ⟨by simpa [fresh] using len,held⟩

private theorem unchanged {α : Type} (v : Vec α) (i : Usize) :
    (⟨v.slice.set_opt i none⟩ : Vec α) = v := by
  apply alloc.vec.Vec.ext
  change (v.slice.set_opt i none).val = v.slice.val
  rw [Slice.set_opt_val_eq]
  generalize v.slice.val = xs, i.val = n
  induction xs generalizing n with
  | nil => simp
  | cons h xs ih => cases n <;> simp [List.set_opt,ih]

private theorem clear {v : Vec graph.HostLevel} {i : Usize} {l}
    (valid : Encoding v.val) (atI : v.val[i.val]? = some l) :
    RustM3.write v i {l with activation := none} = v := by
  have act := (valid _ _ atI).2
  rw [←act]
  apply alloc.vec.Vec.ext
  obtain ⟨le,eq⟩ := List.getElem?_eq_some_iff.mp atI
  rw [RustM3.write_val]
  change v.val.set i.val l = v.val
  rw [←eq,List.set_getElem_self]

private theorem untouched {g : graph.Graph} (valid : Encoding g.levels.val)
    {it xs} (tail : Rest it xs) : admission.provenance.identify_loop it g = .ok g := by
  induction xs generalizing it with
  | nil => rw [admission.provenance.identify_loop,exhausted tail,bind_ok];rfl
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [admission.provenance.identify_loop,get,bind_ok]
    have changeAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.HostLevel) g.levels.slice x =
        .ok (g.levels.val[x.val]?,g.levels.slice.set_opt x) := RustM3.update _ _
    simp [lift,alloc.vec.Vec.deref_mut,changeAt]
    cases atI : g.levels.val[x.val]? with
    | none =>
      change admission.provenance.identify_loop j
        {g with levels := ⟨g.levels.slice.set_opt x none⟩} = _
      rw [unchanged]
      exact ih rest
    | some level =>
      change admission.provenance.identify_loop j
        {g with levels := RustM3.write g.levels x {level with activation := none}} = _
      rw [clear valid atI]
      exact ih rest

theorem identified {g : graph.Graph} (valid : Encoding g.levels.val) (ps : Slice graph.Parent) :
    admission.provenance.identify g ps = .ok g := by
  simpa [admission.provenance.identify,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using
    untouched valid (rest_start ps)

theorem no_misplaced {g : graph.Graph} (valid : Encoding g.levels.val)
    (p : graph.Parent) : ¬ Misplaced g p := by
  rintro ⟨l,atL,_,active⟩
  rw [(valid _ _ atL).2] at active
  cases active

theorem after_check {g access entry result g'} (valid : Encoding g.levels.val)
    (h : admission.check_program g access entry = .ok (result,g')) : g = g' := by
  rw [admission.check_program] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨r,_,h⟩ := returned h
  cases r with
  | Err => exact (Prod.mk.inj (Result.ok_injective h)).2
  | Ok =>
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨b,_,h⟩ := returned h
    cases b with
    | true => exact (Prod.mk.inj (Result.ok_injective h)).2
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte,identified valid,bind_ok] at h
      obtain ⟨_,_,h⟩ := returned h
      exact (Prod.mk.inj (Result.ok_injective h)).2

theorem submitted {s : host.Submission} (fresh : Registered s) {entry out}
    (h : host.submit s entry = .ok out) :
    Maps s out.program ∧ out.entry = entry := by
  simp only [host.submit,core.slice.Slice.iter,bind_ok] at h
  obtain ⟨⟨g,a⟩,built,h⟩ := returned h
  have arranged := mapping fresh built
  split at h
  · cases Result.ok_injective h
    exact ⟨arranged,rfl⟩
  obtain ⟨b,_,h⟩ := returned h
  cases b with
  | false =>
    cases Result.ok_injective h
    exact ⟨arranged,rfl⟩
  | true =>
    obtain ⟨⟨v,g'⟩,check,h⟩ := returned h
    cases after_check arranged.2 check
    cases Result.ok_injective h
    exact ⟨arranged,rfl⟩

theorem returned_token {s : host.Submission} (fresh : Registered s) {entry out}
    (h : host.submit s entry = .ok out) (p : graph.Parent) :
    host.Decision.parent_token out p =
      .ok (if p.val < s.parents.val.length then some p else none) := by
  obtain ⟨⟨same,held⟩,_⟩ := submitted fresh h
  simp only [host.Decision.parent_token,fetch,deref_val,bind_ok]
  rw [←same]
  by_cases lt : p.val < out.program.levels.val.length
  · have read := List.getElem?_eq_getElem lt
    obtain ⟨⟨k,eq,tag⟩,_⟩ := held _ _ read
    have e : k = p := eqval.mpr eq
    simp [lt,tag,e]
  simp [lt]

/-- Contents cannot merge two levels. Two references to the original
registration cannot receive distinct tokens. This includes failed admission. -/
theorem handle_iff {s : host.Submission} (fresh : Registered s) {entry out}
    (h : host.submit s entry = .ok out) {p q : graph.Parent}
    (left : p.val < s.parents.val.length) (right : q.val < s.parents.val.length) :
    (host.Decision.parent_token out p = host.Decision.parent_token out q ↔ p = q) ∧
    (∀ i, host.Decision.parent_token out p = .ok (some i) ↔ TokenOf s p i.val) := by
  simp [returned_token fresh h,left,right,TokenOf,eqval,eq_comm]

end RustM4.Host
