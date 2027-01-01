import Proofs.M4.SourceScanEnd
import Proofs.M4.VisitedEnd
import Proofs.M4.SourceScheduledSettlementSteps

/-! One walk over all bodies, with the waiting ones. It ends, and it lists
every part after the parts below it. The program needs no bound on its
depth. It is enough that no part lies below itself. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph Admit.Walk
open Ownership (Aligned Bounded)
open SourceAdmission.Scan (Capacity)

/-- A network as a diagram without charges. -/
def plain (r : Network) : Diagram := ⟨r.nodes,r.children,fun _ => 0,fun _ _ => 0⟩

/-- The parts that the walk can meet. -/
structure Whole (g : graph.Graph) (r : Network) : Prop where
  cap : r.nodes.length + 2 ≤ Usize.max
  arcs : ∀ p ∈ r.nodes, Children g true p (r.children p)
  bounded : ∀ p ∈ r.nodes, (r.children p).length ≤ Usize.max
  closed : ∀ p ∈ r.nodes, ∀ e ∈ r.children p, e.part ∈ r.nodes
  empty : g.levels.val = []
  names : ∀ xs : List Part, xs.Nodup → xs ⊆ r.nodes → count g xs ≤ Usize.max
  heads : ∀ i, .Body i ∈ r.nodes → ∃ o, admission.order.alias_head g i = .ok o
  direct : ∀ p ∈ r.nodes, ¬ Descends (plain r) p p

variable {g : graph.Graph} {r : Network} {s : Order} {w : Work} {i : graph.Instance}
  {a : graph.Algorithm} {jobs : List Task} {p : Part} {seen xs : List Part} {marks : Marks} {n k : Nat}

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

private theorem record (title : ∃ o, admission.order.alias_head g i = .ok o)
    (read : g.bodies.val[i.val]? = some a)
    (known : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p)
    (t : Capacity s n k) (space : n < Usize.max)
    (room : k + a.properties.val.length ≤ Usize.max) :
    ∃ r, admission.order.Order.record s g i true = .ok r ∧
      Capacity r (n+1) (k + a.properties.val.length) ∧ r.after = s.after ∧ r.shared = s.shared := by
  obtain ⟨o,call,valid,prior,after,shared⟩ := start_record read t space
  obtain ⟨title,get⟩ := title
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

private theorem enter (plan : Whole g r) (mem : p ∈ r.nodes) {marks}
    (extra : Tracked r marks (seen ++ [p])) (t : Capacity s seen.length (count g seen))
    (stack : Stack w jobs) (room : jobs.length ≤ seen.length) :
    ∃ z v, admission.order.enter g s p w true = .ok (z,v) ∧
      Capacity z (seen ++ [p]).length (count g (seen ++ [p])) ∧
      z.after = s.after ∧ z.shared = s.shared ∧ Stack v (.More p 0#usize::jobs) := by
  have cap := plan.cap
  have len := extra.bound
  simp only [List.length_append,List.length_singleton] at len ⊢
  obtain ⟨y,push,more⟩ := Stack.push stack (.More p 0#usize) (by omega)
  have same : Capacity s (seen.length + 1) (count g (seen ++ [p])) :=
    t.more (by omega) (by simp [count])
  have arcs := plan.arcs _ mem
  generalize r.children p = es at arcs
  cases arcs with
  | @body i a ms body props _ =>
    have get := (Admit.body_iff ..).mpr body
    have price : count g (seen ++ [.Body i]) = count g seen + a.properties.val.length := by
      simp [count,group,stored,body]
    obtain ⟨z,run,next,after,shared⟩ := record (plan.heads i mem) body
      (HostRules.known_members props) t (by omega)
      (by rw [← price]; exact plan.names _ extra.unique extra.inside)
    exact ⟨z,y,by simp [admission.order.enter,get,run,push],price.symm ▸ next,after,shared,more⟩
  | level level _ _ _ => simp [plan.empty] at level
  | expr | rows | head | patterns =>
    exact ⟨s,y,by simp [admission.order.enter,push],same,rfl,rfl,more⟩

private theorem follow {e : Arc} (stack : Stack w (.More p k'::jobs))
    (edge : preflight.edges.child g p k' true = .ok (some e))
    (s : Order) (i : Marks) (space : jobs.length + 1 < Usize.max) :
    ∃ y, admission.order.traverse_loop w g true s i = admission.order.traverse_loop y g true s i ∧
      Stack y (.Enter e.part:: .More p (inc k')::jobs) := by
  obtain ⟨t,take,tail⟩ := Stack.pop stack
  obtain ⟨a,again,more⟩ := Stack.push tail (.More p (inc k')) (by omega)
  obtain ⟨y,add,all⟩ := Stack.push more (.Enter e.part) (by simpa)
  refine ⟨y,?_,all⟩
  rw [admission.order.traverse_loop,take,bind_ok]
  unfold inc at again
  simp [edge,lift,again,add]

private theorem closing {finished : List Part} (v : Progress r (plain r) seen finished (.More p k'::jobs))
    (last : (r.children p)[k'.val]? = none) (direct : ¬ Descends (plain r) p p) :
    Progress r (plain r) seen (finished ++ [p]) jobs := by
  have up : Spine r (plain r) seen (.More p k'::jobs) := v.marks
  cases up with
  | more used path rest =>
    refine ⟨.next v.order ?_,?_,rest.ready⟩
    · intro e mem
      have step : Descends (plain r) p e.part := .edge mem
      obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
      have limit := List.getElem?_eq_none_iff.mp last
      obtain ⟨inside,_⟩ := List.getElem?_eq_some_iff.mp get
      have prev := v.owner.mem_iff.mp (used i (by omega) _ get)
      rcases List.mem_append.mp prev with active | done
      · rcases List.mem_cons.mp active with self | above
        · rw [self] at step
          exact (direct step).elim
        · exact (direct (step.trans (path _ above))).elim
      · exact done
    · rw [← List.append_assoc]
      exact v.owner.trans (List.perm_append_singleton p (trail jobs ++ finished)).symm

/-- What the walk keeps. -/
private structure Running (g : graph.Graph) (r : Network) (s : Order) (seen : List Part)
    (jobs : List Task) : Prop where
  tables : Capacity s seen.length (count g seen)
  shared : ∃ repeated, Tracked r s.shared repeated
  progress : Progress r (plain r) seen s.after.val jobs

private theorem traversal (plan : Whole g r) (track : Tracked r marks seen) (stack : Stack w jobs)
    (queue : ParentGraph.State r seen jobs xs n) (log : Running g r s seen jobs) :
    ∃ z, admission.order.traverse_loop w g true s marks = .ok z ∧ Aligned z.heads ∧
      Finishes r z.after.val ∧ z.after.val.Nodup ∧ z.after.val ⊆ r.nodes := by
  generalize size : ParentGraph.rank r seen n = k
  induction k using Nat.strong_induction_on generalizing seen w s marks jobs xs n with
  | ind k ih =>
    have cap := plan.cap
    have length := track.bound
    cases queue with
    | @enter rest ps m p mem after width =>
      obtain ⟨u,take,tail⟩ := Stack.pop stack
      rw [admission.order.traverse_loop,take,bind_ok]
      rcases mark_space cap track mem with ⟨known,used⟩|⟨_,j,put,extend⟩
      · obtain ⟨old,prior⟩ := log.shared
        obtain ⟨b,t,share,ok⟩ : ∃ b t, admission.order.fresh s.shared p = .ok (b,t) ∧
            ∃ ys, Tracked r t ys := by
          rcases mark_space cap prior mem with ⟨_,again⟩|⟨_,t,fresh,added⟩
          · exact ⟨_,_,again,_,prior⟩
          exact ⟨_,_,fresh,_,added⟩
        have lt : ParentGraph.rank r seen m < k := by unfold ParentGraph.rank at size ⊢; omega
        have next : Running g r {s with shared := t} seen rest :=
          ⟨⟨log.tables.before,log.tables.ids,log.tables.heads,log.tables.members,
            log.tables.length⟩,ok,log.progress.again known⟩
        simp only [uncurry_apply_pair,used,share,bind_ok,Bool.false_eq_true,↓reduceIte]
        exact ih _ lt track tail (.inspect after width) next rfl
      obtain ⟨t,v,step,valid,kept,shared,tasks⟩ := enter plan mem extend log.tables tail width
      simp only [uncurry_apply_pair,put,step,bind_ok,↓reduceIte]
      have lt := decrease_bound (n := m) plan.bounded mem extend
      rw [size] at lt
      exact ih _ lt extend tasks (.inspect (.more mem after) (by simpa))
        ⟨valid,by rw [shared]; exact log.shared,by rw [kept]; exact log.progress.start⟩ rfl
    | inspect idle width =>
      cases idle with
      | nil =>
        have take := Stack.nil stack
        refine ⟨s,by rw [admission.order.traverse_loop,take,bind_ok]; rfl,log.tables.heads.ok,
          log.progress.endAll.1,log.progress.endAll.2.nodup_iff.mp track.unique,?_⟩
        intro q hit
        exact track.inside (log.progress.endAll.2.mem_iff.mpr hit)
      | @more rest ps m p j mem after =>
        have child := Structural.child (plan.arcs p mem) j
        simp only [List.length_cons] at width
        cases edge : (r.children p)[j.val]? with
        | none =>
          rw [edge] at child
          obtain ⟨u,take,tail⟩ := Stack.pop stack
          have share := log.progress.owner.length_eq
          simp only [trail,List.length_append,List.length_cons] at share
          obtain ⟨v,push,eq⟩ := RustM2.push s.after p (by omega)
          have lt : ParentGraph.rank r seen m < k := by
            unfold ParentGraph.rank at size ⊢
            unfold remaining at size
            omega
          have next : Running g r {s with after := v} seen rest :=
            ⟨⟨log.tables.before,log.tables.ids,log.tables.heads,log.tables.members,
              log.tables.length⟩,log.shared,by
                change Progress r (plain r) seen v.val rest
                rw [eq]
                exact closing log.progress edge (plan.direct p mem)⟩
          rw [admission.order.traverse_loop,take,bind_ok]
          simp only [uncurry_apply_pair,child,push,bind_ok]
          exact ih _ lt track tail (.inspect after (by omega)) next rfl
        | some e =>
          rw [edge] at child
          obtain ⟨u,step,tasks⟩ := follow stack child s marks (by omega)
          rw [step]
          obtain ⟨incAt,next,before⟩ := further edge (plan.bounded p mem)
          have lt : ParentGraph.rank r seen (m + remaining r p (inc j) + 1) < k := by
            unfold ParentGraph.rank remaining at size ⊢
            omega
          have found := List.mem_of_getElem? edge
          exact ih _ lt track tasks
            (.enter (plan.closed p mem e found) (.more mem after) (by simpa))
            ⟨log.tables,log.shared,log.progress.descend edge found incAt⟩ rfl

private theorem listing {ps : List Part} {it} {found n}
    (plan : Whole g r) (heads : Aligned s.heads) (inside : ps ⊆ r.nodes)
    (tail : Rest it ps) (ok : Bounded found n) (room : n + ps.length ≤ Usize.max) :
    ∃ t, admission.order.listed_loop it g s.before s.after s.duplicate s.members s.repeated
      s.heads s.active s.shared s.identities found = .ok t := by
  induction ps generalizing it found n with
  | nil =>
    exact ⟨found,by rw [admission.order.listed_loop,exhausted tail,bind_ok]; rfl⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨here,later⟩ := List.cons_subset.mp inside
    rw [List.length_cons] at room
    have read := plan.arcs p here
    generalize r.children p = edges at read
    obtain ⟨out,next⟩ := ih later rest ok (by omega)
    rw [admission.order.listed_loop,get,bind_ok]
    cases read with
    | level hit => simp [plan.empty] at hit
    | @body i a ms body props _ =>
      have list := rest_start (alloc.vec.Vec.deref a.properties)
      rw [deref_val] at list
      obtain ⟨b,ask,_⟩ := heading_loop (HostRules.known_members props) list heads false
      have call : admission.order.Order.heading s g i = .ok b := by
        rw [admission.order.Order.heading,(Admit.body_iff ..).mpr body,bind_ok]
        simpa [core.slice.Slice.iter] using ask
      obtain ⟨_,u,put,held,_⟩ := ok.next i 0#usize (by omega)
      cases b
      · exact ⟨out,by simpa [call] using next⟩
      obtain ⟨t,run⟩ := ih later rest held (by omega)
      exact ⟨t,by simpa [call,put] using run⟩
    | expr | patterns | rows | head => exact ⟨out,by simpa using next⟩

/-- The walk over all bodies ends, and every part comes after its children. -/
theorem Whole.traversed (plan : Whole g r) {root : Part} (here : root ∈ r.nodes) :
    ∃ o, admission.order.traverse g root true = .ok o ∧ Finishes r o.after.val ∧
      o.after.val.Nodup ∧ o.after.val ⊆ r.nodes := by
  have cap := plan.cap
  obtain ⟨s,make,tally,blank,_⟩ := initial g r
  obtain ⟨marks,new,track⟩ := first_marks r
  obtain ⟨u,init,empty⟩ := Stack.fresh Task
  obtain ⟨w,add,stack⟩ := Stack.push empty (.Enter root) (by simp; omega)
  have noEntries : s.after.val = [] := List.length_eq_zero_iff.mp blank
  have first : Running g r s [] [.Enter root] :=
    ⟨⟨by simp [tally.ids.before],tally.ids.bound,tally.heads,tally.members.valid,
      tally.members.size⟩,tally.shared,by rw [noEntries]; exact .empty _ _ _⟩
  obtain ⟨z,run,heads,order,one,inside⟩ :=
    traversal plan track stack (.enter here .nil le_rfl) first
  obtain ⟨i,create,aligned,size,_⟩ := Ownership.empty Unit
  have small : Bounded i 0 := ⟨aligned,by simp [size]⟩
  have list := rest_start (alloc.vec.Vec.deref z.after)
  rw [deref_val] at list
  have len := one.length_le_of_subset inside
  obtain ⟨a,finish⟩ := listing plan heads inside list small (by omega)
  have ready : admission.order.listed g z = .ok a := by
    simp only [admission.order.listed,create,bind_ok,core.slice.Slice.iter,finish]
  exact ⟨{z with active := a},by simp [admission.order.traverse,make,new,init,add,run,ready],
    order,one,inside⟩

end RustM4.Configured.SourceScheduledReports
