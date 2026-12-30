import Proofs.M4.AdmissionSequence
import Proofs.M4.SourceSequence
import Proofs.M4.PostedIndex
import Proofs.M4.RootReturns

/-! Source alias heads are recorded on entry. A More frame accounts
for each recorded part until it moves to the postorder log. The second
pass tests that log against the heads of the entire submission. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph

namespace SourceAliasIndex

open RustM2 Admit.Walk Access.Root
open Ownership (Aligned Entry)

variable {g : graph.Graph} {s z : Admit.Walk.Order} {i : graph.Instance}

/-- Invert a returned receiver walk. A dot with arguments ends the spine. -/
private theorem receiver (g : graph.Graph) :
    ∀ t, Returns (fun h => ∃ ns, HostRules.Spine g t h ns)
      (admission.order.alias_head_loop g t) := by
  apply admission.order.alias_head_loop.fixpoint_induct g
    (motive := fun loop => ∀ t, Returns (fun h => ∃ ns, HostRules.Spine g t h ns) (loop t))
  · frame_admissible
  · intro loop ih t h run
    dsimp only at run
    obtain ⟨e,get,run⟩ := returned run
    have read := (Admit.expr_iff ..).mp get
    by_cases dot : ∃ r k slot f, e.term = .Dot r k slot none f
    · obtain ⟨r,k,slot,f,shape⟩ := dot
      rw [shape] at run
      obtain ⟨ns,path⟩ := ih r h run
      exact ⟨_,.dot read shape path⟩
    have same : t = h := by
      cases shape : e.term <;> rw [shape] at run <;> try exact Result.ok_injective run
      rename_i r k slot args f
      cases args with
      | none => exact (dot ⟨r,k,slot,f,shape⟩).elim
      | some _ => exact Result.ok_injective run
    subst h
    exact ⟨[],.head read fun r k slot f shape => dot ⟨r,k,slot,f,shape⟩⟩

private def Starts (g : graph.Graph) (p : Part) (n : graph.Name) : Prop :=
  ∃ j, stored g p = some j ∧ ∃ t, HostRules.target g j = some t ∧ HostRules.Leads g t n

private theorem alias_name {o} (run : admission.order.alias_head g i = .ok o) (n : graph.Name) :
    o = some n ↔ Starts g (.Body i) n := by
  rw [admission.order.alias_head] at run
  obtain ⟨a,get,run⟩ := returned run
  have body := (Admit.body_iff ..).mp get
  cases kind : a.kind <;> rw [kind] at run <;>
    try (cases Result.ok_injective run; simp [Starts,stored,HostRules.target,HostRules.body,body,kind])
  rename_i t ref flag
  obtain ⟨h,walk,run⟩ := returned run
  obtain ⟨e,last,run⟩ := returned run
  have read := (Admit.expr_iff ..).mp last
  have lead : HostRules.Leads g t n ↔ e.term = .Read n := by
    constructor
    · rintro ⟨_,_,_,path,hit,shape⟩
      cases Result.ok_injective (walk.symm.trans (head_loop path))
      rw [read] at hit
      cases hit
      exact shape
    obtain ⟨ns,path⟩ := receiver g t h walk
    exact fun shape => ⟨h,ns,e,path,read,shape⟩
  have result : o = some n ↔ e.term = .Read n := by
    cases shape : e.term <;> rw [shape] at run <;> cases Result.ok_injective run <;> simp
  simpa [Starts,stored,HostRules.target,HostRules.body,body,kind,lead] using result

private theorem members {ids : List graph.Member} {it} (tail : Rest it ids)
    (run : admission.order.Order.record_loop it s g i = .ok z) :
    z.after = s.after ∧ z.heads = s.heads := by
  induction ids generalizing it s with
  | nil =>
    rw [admission.order.Order.record_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩
  | cons m ids ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.order.Order.record_loop,get,bind_ok] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨b,t⟩,_,run⟩ := returned run
    cases b <;> cases h : s.duplicate <;>
      simp [core.option.Option.is_none,h] at run <;>
      have same := ih rest run <;> exact same

/-- Identity and duplicate tracking leave the two fields of interest
alone. A native body goes through the same head test as every other body. -/
private theorem record (ok : Aligned s.heads)
    (run : admission.order.Order.record s g i true = .ok z) :
    z.after = s.after ∧ Aligned z.heads ∧
      ∀ n, Entry z.heads n 0#usize () ↔ Starts g (.Body i) n ∨ Entry s.heads n 0#usize () := by
  rw [admission.order.Order.record] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨u,a⟩,stamp,run⟩ := returned run
  have same : u.after = s.after ∧ u.heads = s.heads := by
    simp only [↓reduceIte] at stamp
    obtain ⟨⟨_,_⟩,_,stamp⟩ := returned stamp
    obtain ⟨⟨_,_⟩,put,stamp⟩ := returned stamp
    cases Result.ok_injective stamp
    split at put
    · cases Result.ok_injective put
      exact ⟨rfl,rfl⟩
    obtain ⟨⟨_,_⟩,_,put⟩ := returned put
    obtain ⟨_,_,put⟩ := returned put
    obtain ⟨_,_,put⟩ := returned put
    cases Result.ok_injective put
    exact ⟨rfl,rfl⟩
  obtain ⟨o,head,run⟩ := returned run
  obtain ⟨v,write,run⟩ := returned run
  simp only [core.slice.Slice.iter,bind_ok] at run
  obtain ⟨after,heads⟩ := members (s := v) (g := g) (i := i) (z := z)
    (rest_start (alloc.vec.Vec.deref a.properties)) run
  rw [after,heads]
  cases o with
  | none =>
    cases Result.ok_injective write
    exact ⟨same.1,same.2.symm ▸ ok,fun n => by rw [same.2,← alias_name head]; simp⟩
  | some key =>
    obtain ⟨⟨_,_⟩,put,write⟩ := returned write
    cases Result.ok_injective write
    rw [same.2] at put
    obtain ⟨valid,_,union,_⟩ := Lookup.posted_unit ok put
    exact ⟨same.1,valid,fun n => by simp [union,← alias_name head,eq_comm,or_comm]⟩

variable {w v : Work} {jobs : List Task}

/-- If there was no spare slot, the successful vector push witnesses
the space needed by the stack lemma. -/
private theorem pushed_task {x : Task} (stack : Stack w jobs)
    (call : walk.Pending.push w x = .ok v) : Stack v (x::jobs) := by
  have room : jobs.length < Usize.max := by
    by_contra! full
    have size := RustM3.Slots.size stack
    have absent : w.slots.val[w.cursor.val]? = none :=
      List.getElem?_eq_none (by have := w.slots.property; omega)
    have edit := RustM3.update w.slots w.cursor
    simp only [alloc.vec.Vec.deref_mut] at edit
    simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,edit,absent,
      RustM3.Slots.untouched] at call
    obtain ⟨u,push,_⟩ := returned call
    obtain ⟨tail,shape⟩ := RustM3.Slots.data stack
    have bound := u.property
    simp only [appended push,shape,List.length_append,List.length_reverse,List.length_singleton] at bound
    omega
  obtain ⟨_,put,more⟩ := Stack.push stack x room
  cases Result.ok_injective (put.symm.trans call)
  exact more

private def pendingParts : List Task → List Part
  | [] => []
  | .Enter _ :: rest => pendingParts rest
  | .More p _ :: rest => p :: pendingParts rest

private def HeadLog (g : graph.Graph) (s : Admit.Walk.Order) (jobs : List Task) : Prop :=
  Aligned s.heads ∧ ∀ n, Entry s.heads n 0#usize () ↔
    ∃ p ∈ pendingParts jobs ++ s.after.val, Starts g p n

/-- Only a part that installs a More frame contributes a head. An
Enter task for a pending body's parent has no effect on the log. -/
private theorem enter {p : Part} (parents : g.levels.val = []) (stack : Stack w jobs)
    (log : HeadLog g s jobs) (run : admission.order.enter g s p w false = .ok (z,v)) :
    ∃ rest, Stack v rest ∧ HeadLog g z rest := by
  have start {q : Part} {u : Work} (push : walk.Pending.push w (.More q 0#usize) = .ok u)
      {t : Admit.Walk.Order} (after : t.after = s.after) (ok : Aligned t.heads)
      (step : ∀ n, Entry t.heads n 0#usize () ↔ Starts g q n ∨ Entry s.heads n 0#usize ()) :
      ∃ rest, Stack u rest ∧ HeadLog g t rest := by
    refine ⟨_,pushed_task stack push,ok,fun n => ?_⟩
    rw [step,log.2,after]
    simp [pendingParts]
  cases p with
  | Body i =>
    rw [admission.order.enter] at run
    obtain ⟨a,_,run⟩ := returned run
    split at run
    · simp only [Bool.false_eq_true,↓reduceIte] at run
      cases parent : a.parent <;> rw [parent] at run
      · cases Result.ok_injective run
        exact ⟨_,stack,log⟩
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨_,pushed_task stack push,log⟩
    obtain ⟨t,put,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    obtain ⟨after,ok,step⟩ := record log.1 put
    exact start push after ok step
  | Level k => simp [admission.order.enter,graph.Graph.level,fetch,deref_val,parents] at run
  | Expr | Rows | Head | Patterns =>
    rw [admission.order.enter] at run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact start push rfl log.1 (by simp [Starts,stored])

/-- Repeated visits change only the sharing table. A child step keeps
the same outstanding part, and completion moves it to the end of after. -/
private theorem traversal (parents : g.levels.val = []) :
    ∀ w s marks jobs, Stack w jobs → HeadLog g s jobs →
      Returns (fun z => HeadLog g z []) (admission.order.traverse_loop w g false s marks) := by
  apply admission.order.traverse_loop.fixpoint_induct g false
    (motive := fun loop => ∀ w s marks jobs, Stack w jobs → HeadLog g s jobs →
      Returns (fun z => HeadLog g z []) (loop w s marks))
  · frame_admissible
  · intro loop ih w s marks jobs stack log z run
    dsimp only at run
    cases jobs with
    | nil =>
      rw [Stack.nil stack,bind_ok] at run
      cases Result.ok_injective run
      exact log
    | cons task jobs =>
      obtain ⟨u,take,rest⟩ := Stack.pop stack
      rw [take,bind_ok,uncurry_apply_pair] at run
      cases task with
      | Enter p =>
        obtain ⟨⟨b,next⟩,_,run⟩ := returned run
        simp only [uncurry_apply_pair] at run
        split at run
        · obtain ⟨⟨t,v⟩,visit,run⟩ := returned run
          obtain ⟨ts,after,ok⟩ := enter parents rest log visit
          exact ih v t next ts after ok z run
        obtain ⟨⟨_,shared⟩,_,run⟩ := returned run
        exact ih u {s with shared := shared} next jobs rest log z run
      | More p k =>
        obtain ⟨edge,_,run⟩ := returned run
        cases edge with
        | some e =>
          obtain ⟨_,_,run⟩ := returned run
          obtain ⟨_,resume,run⟩ := returned run
          obtain ⟨_,child,run⟩ := returned run
          exact ih _ s marks _ (pushed_task (pushed_task rest resume) child) log z run
        | none =>
          obtain ⟨xs,push,run⟩ := returned run
          refine ih u {s with after := xs} marks jobs rest ⟨log.1,fun n => ?_⟩ z run
          rw [log.2]
          change (∃ q ∈ p :: (pendingParts jobs ++ s.after.val), Starts g q n) ↔
            ∃ q ∈ pendingParts jobs ++ xs.val, Starts g q n
          rw [appended push,← List.append_assoc]
          exact exists_congr fun _ =>
            and_congr (List.perm_append_singleton p _).mem_iff.symm Iff.rfl

/-- Each lookup is about the declaring handle. Only this body needs
to be live to relate its property scan to the first declared member. -/
private theorem heading {a : graph.Algorithm} {ms : List Arc} (heads : Aligned s.heads)
    (body : g.bodies.val[i.val]? = some a) (live : a.pending = false)
    (props : List.Forall₂ (memberEdge g) a.properties.val ms) :
    ∃ b, admission.order.Order.heading s g i = .ok b ∧
      ∀ j, Leading g s.heads (.Body i) j ↔ j = i ∧ b = true := by
  have known := HostRules.known_members props
  have tail := rest_start (alloc.vec.Vec.deref a.properties)
  rw [deref_val] at tail
  obtain ⟨b,ask,test⟩ := heading_loop known tail heads false
  have lead : b = true ↔ ∃ n, Entry s.heads n 0#usize () ∧
      (HostRules.declared g i n).isSome = true := by
    simp only [test,Bool.false_eq_true,false_or]
    refine exists_congr fun n => and_congr Iff.rfl ?_
    rcases HostRules.leading_declared body live known n with ⟨x,y⟩|⟨_,_,x,_,_,y⟩ <;> simp [x,y]
  refine ⟨b,?_,fun j => ?_⟩
  · rw [admission.order.Order.heading,(Admit.body_iff ..).mpr body,bind_ok]
    simpa [core.slice.Slice.iter] using ask
  by_cases same : j = i
  · subst j
    simpa [Leading,stored] using lead.symm
  simp [Leading,stored,same,Ne.symm same]

private theorem listed {ps : List Part} {it : Iter Part} {found out : Marks}
    (parents : g.levels.val = []) (heads : Aligned s.heads)
    (live : ∀ p ∈ ps, available g p = true ∧ ∃ es, Children g true p es)
    (tail : Rest it ps) (ok : Aligned found)
    (run : admission.order.listed_loop it g s.before s.after s.duplicate s.members s.repeated
      s.heads s.active s.shared s.identities found = .ok out) :
    Aligned out ∧ ∀ j, Entry out j 0#usize () ↔
      Entry found j 0#usize () ∨ ∃ p ∈ ps, Leading g s.heads p j := by
  induction ps generalizing it found with
  | nil =>
    rw [admission.order.listed_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨ok,by simp⟩
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨alive,es,read⟩ := live p List.mem_cons_self
    have later := fun q h => live q (List.mem_cons_of_mem _ h)
    have step {u : Marks} (valid : Aligned u)
        (write : ∀ k, Entry u k 0#usize () ↔ Entry found k 0#usize () ∨ Leading g s.heads p k)
        (next : admission.order.listed_loop j g s.before s.after s.duplicate s.members s.repeated
          s.heads s.active s.shared s.identities u = .ok out) :
        Aligned out ∧ ∀ k, Entry out k 0#usize () ↔
          Entry found k 0#usize () ∨ ∃ q ∈ p::ps, Leading g s.heads q k := by
      obtain ⟨aligned,eq⟩ := ih later rest valid next
      exact ⟨aligned,fun k => by simp [eq,write,or_assoc]⟩
    rw [admission.order.listed_loop,get,bind_ok,uncurry_apply_pair] at run
    cases read with
    | @body i a ms body props _ =>
      have ready : a.pending = false := by simpa [available,body] using alive
      obtain ⟨b,ask,test⟩ := heading heads body ready props
      simp only [bind_ok,ask] at run
      cases b with
      | false => exact step ok (by simp [test]) run
      | true =>
        obtain ⟨⟨_,u⟩,put,run⟩ := returned run
        obtain ⟨valid,_,union,_⟩ := Lookup.posted_unit ok put
        exact step valid (by simp [union,test]) run
    | level level _ _ _ => simp [parents] at level
    | expr | rows | head | patterns =>
      simp only [bind_ok] at run
      exact step ok (by simp [Leading,stored]) run

/-- The selected tour supplies both witnesses independently. In
particular, the declaring body can precede the alias in either log. -/
private theorem finish {r : Network} {root : graph.Node} {out : Marks}
    (parents : g.levels.val = []) (active : Active g root (selected g r))
    (reached : ∀ p, p ∈ s.after.val ↔ Reached (selected g r) (.Expr root) p)
    (heads : HeadLog g s []) (run : admission.order.listed g s = .ok out) :
    Aligned out ∧ ∀ j, Entry out j 0#usize () ↔ HostRules.Listed g (selected g r) (.Expr root) j := by
  have live : ∀ p ∈ s.after.val, available g p = true ∧ ∃ es, Children g true p es := by
    intro p mem
    have hit := (reached p).mp mem
    have inside : p ∈ (selected g r).nodes := by
      clear mem
      induction hit with
      | here => exact active.start
      | next _ step ih =>
        obtain ⟨e,edge,rfl⟩ := List.mem_map.mp step
        exact active.closed _ ih e edge
    obtain ⟨es,read,_⟩ := active.direct p inside
    exact ⟨(List.mem_filter.mp inside).2,es,read⟩
  obtain ⟨empty,make,ok,_,blank⟩ := Ownership.empty Unit
  have tail := rest_start (alloc.vec.Vec.deref s.after)
  rw [deref_val] at tail
  simp only [admission.order.listed,make,bind_ok,core.slice.Slice.iter] at run
  obtain ⟨aligned,all⟩ := listed parents heads.1 live tail ok run
  have names (n) : Entry s.heads n 0#usize () ↔ ∃ p ∈ s.after.val, Starts g p n := heads.2 n
  refine ⟨aligned,fun j => ?_⟩
  rw [all,← blank j 0#usize ()]
  constructor
  · rintro (miss|⟨p,mem,atBody,n,head,decl⟩)
    · cases miss
    obtain ⟨q,there,k,atAlias,t,target,lead⟩ := (names n).mp head
    exact ⟨⟨p,(reached p).mp mem,atBody⟩,k,t,n,⟨q,(reached q).mp there,atAlias⟩,target,lead,decl⟩
  · rintro ⟨⟨p,mem,atBody⟩,k,t,n,⟨q,there,atAlias⟩,target,lead,decl⟩
    exact .inr ⟨p,(reached p).mpr mem,atBody,n,
      (names n).mpr ⟨q,(reached q).mpr there,k,atAlias,t,target,lead⟩,decl⟩

end SourceAliasIndex

open SourceAliasIndex in
/-- The active index of this returned scan lists exactly the submitted
bodies declaring a leading name of a submitted alias target. -/
theorem source_alias_index :
    ∀ (g : graph.Graph) (id : graph.Instance) (v : admission.Verdict)
      (i : graph.Node) (acc : Slice host.Access),
      Wrapper g id v i acc → Remaining g →
      ∀ (d : Diagram) (r : Network),
        Layout g .Evaluation d → .Expr i ∈ d.nodes →
        Below d (.Expr i) 300 → Active g i (selected g r) →
        r.nodes = d.nodes →
        (∀ p ∈ r.nodes, Children g true p (r.children p) ∧
          (r.children p).Perm (d.edges p)) →
        ∀ s, admission.order.declarations g (.Expr i) = .ok s →
          Ownership.Aligned s.active ∧
          ∀ j, Ownership.Entry s.active j 0#usize () ↔
            HostRules.Listed g (selected g r) (.Expr i) j := by
  intro g id v i acc facts bounds d r layout start depth active nodes edges s call
  have order := source_sequence facts bounds layout start depth active nodes edges call
  obtain ⟨xs,tour,_⟩ := order.visit
  have reached (p : Part) : p ∈ s.after.val ↔ Reached (selected g r) (.Expr i) p :=
    (order.same xs tour).mem_iff.symm.trans (tour.exact p)
  obtain ⟨o,make,tally,len,_⟩ := Admit.Walk.initial g r
  obtain ⟨u,new,empty⟩ := Stack.fresh Task
  simp only [admission.order.declarations,admission.order.traverse,make,new,bind_ok] at call
  obtain ⟨marks,_,call⟩ := returned call
  obtain ⟨w,push,call⟩ := returned call
  obtain ⟨z,walk,call⟩ := returned call
  obtain ⟨out,list,call⟩ := returned call
  cases Result.ok_injective call
  have log : HeadLog g o [.Enter (.Expr i)] := by
    refine ⟨tally.heads.ok,fun n => ?_⟩
    simp [tally.holds.heads,List.length_eq_zero_iff.mp len,pendingParts]
  have heads := traversal facts.parents w o marks _ (pushed_task empty push) log z walk
  exact SourceAliasIndex.finish (s := z) facts.parents active reached heads list

end RustM4.SourceAdmission
