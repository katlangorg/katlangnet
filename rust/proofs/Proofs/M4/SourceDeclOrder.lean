import Proofs.M4.ActiveNetwork
import Proofs.M4.RootSlot
import Proofs.M4.AdmissionInputs
import Proofs.M4.ConfiguredProgress
import Proofs.M4.DeclarationsRun

/-! The source declaration walk marks even a skipped pending body. Only
the available first encounters contribute to the two declaration logs.
A successful member insertion supplies its own capacity evidence, so
the walk needs no bound on the sum of all property list lengths. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Structural Completion ParentGraph

namespace DeclOrder

open RustM2 Admit.Walk
open Ownership (Aligned Entry pair)

variable {g : graph.Graph} {s z : Admit.Walk.Order} {i : graph.Instance} {xs : List Part}

/-- At capacity a repeated key can still be found. On a miss the
successful catalog push gives the space needed by Ownership.insert. -/
private theorem member_insert {t u : scope.Index graph.Member} {m n fresh}
    (ok : Aligned t) (put : scope.Index.insert t i n m = .ok (fresh,u)) :
    Aligned u ∧ (fresh = true ↔ ¬∃ y, Entry t i n y) ∧
    (if fresh then u.entries.val = t.entries.val ++ [m] ∧
      ∀ a b y, Entry u a b y ↔ Entry t a b y ∨ (a = i ∧ b = n ∧ y = m)
     else u = t) := by
  obtain ⟨k,pack,x,y⟩ := pair i n
  obtain ⟨o,read,hit⟩ := RustM3.Names.find ok.keys k
  cases o with
  | some id =>
    change t.keys.keys.val[id.val]? = some k at hit
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    rw [ok.size] at low
    have old : ∃ v, Entry t i n v := ⟨_,_,_,hit,x,y,List.getElem?_eq_getElem low⟩
    simp [scope.Index.insert,pack,catalog.Catalog.intern,read] at put
    obtain ⟨rfl,rfl⟩ := put
    exact ⟨ok,by simp [old],rfl⟩
  | none =>
    have step := put
    rw [scope.Index.insert,pack,bind_ok,catalog.Catalog.intern,read,bind_ok] at step
    obtain ⟨_,intern,_⟩ := returned step
    obtain ⟨v,push,_⟩ := returned intern
    have room := v.property
    rw [Access.Root.appended push,List.length_append,List.length_singleton,ok.size] at room
    obtain ⟨_,_,call,valid,change⟩ := Ownership.insert ok i n m room
    cases Result.ok_injective (call.symm.trans put)
    exact ⟨valid,change⟩

/-- The scan starts with the names already seen at this level. The
first repeated position sets the diagnostic if no earlier level has
done so. No insertion introduces a key for another owner. -/
private theorem member_scan {ids sites it seen} (reads : List.Forall₂ (Duplicate.Reads g) ids sites)
    (tail : Rest it ids) (valid : Aligned s.members)
    (present : Duplicate.Present s.members i seen)
    (run : admission.order.Order.record_loop it s g i = .ok z) :
    ∃ t, z = Duplicate.record s t ((Duplicate.second sites seen).map (·.id)) ∧
      Aligned t ∧ t.entries.val.length ≤ s.members.entries.val.length + ids.length ∧
      ∀ j, j ≠ i → ∀ n m, Entry t j n m → Entry s.members j n m := by
  induction reads generalizing s it seen with
  | nil =>
    rw [admission.order.Order.record_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨z.members,by simp [Duplicate.record,Duplicate.second],valid,by simp,fun _ _ _ _ h => h⟩
  | @cons m p ms ps read _ ih =>
    obtain ⟨rfl,a,stored,word⟩ := read
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.order.Order.record_loop,get,bind_ok] at run
    obtain ⟨q,prop,run⟩ := returned run
    cases Result.ok_injective (prop.symm.trans ((Admit.property_iff ..).mpr stored))
    rw [word] at run
    obtain ⟨⟨b,u⟩,put,run⟩ := returned run
    obtain ⟨ok,new,update⟩ := member_insert valid put
    rw [← present] at new
    cases b with
    | false =>
      change u = s.members at update
      subst u
      have repeated : p.word ∈ seen := by simpa using new
      let next := Duplicate.record s s.members (some p.id)
      have step : admission.order.Order.record_loop j next g i = .ok z := by
        cases h : s.duplicate <;>
          simp [core.option.Option.is_none,next,Duplicate.record,h] at run ⊢ <;> exact run
      obtain ⟨t,eq,good,len,old⟩ := ih (s := next) rest ok present step
      refine ⟨t,?_,good,?_,old⟩
      · rw [eq]
        cases h : s.duplicate <;> simp [next,Duplicate.record,Duplicate.second,repeated,h]
      simp only [next,Duplicate.record] at len
      simp
      omega
    | true =>
      obtain ⟨size,lookup⟩ := update
      have unseen : p.word ∉ seen := new.mp rfl
      have now : Duplicate.Present u i (p.word::seen) := by
        intro n
        rw [List.mem_cons,present n]
        simp only [lookup]
        constructor
        · rintro (rfl|⟨id,before⟩)
          · exact ⟨_,.inr ⟨trivial,rfl,rfl⟩⟩
          exact ⟨id,.inl before⟩
        rintro ⟨id,before|⟨_,same,_⟩⟩
        · exact .inr ⟨id,before⟩
        exact .inl same
      let next := { s with members := u }
      obtain ⟨t,eq,good,len,old⟩ := ih (s := next) rest ok now run
      refine ⟨t,by simpa [Duplicate.record,next,Duplicate.second,unseen] using eq,good,?_,?_⟩
      · simp only [next,size,List.length_append,List.length_singleton] at len
        simp
        omega
      intro k other n m hit
      exact ((lookup k n m).mp (old k other n m hit)).resolve_right fun h => other h.1

private structure Records (g : graph.Graph) (xs : List Part) (s : Admit.Walk.Order) : Prop where
  ids : Log g xs s.before s.repeated s.identities
  members : Names g xs s

/-- Only written owners enter the identity log. The member scan runs
for every available body, including a native one. -/
private theorem body_stamp {a : graph.Algorithm} (log : Records g xs s)
    (room : xs.length < Usize.max) (body : g.bodies.val[i.val]? = some a) :
    ∃ t, admission.order.Order.record s g i true = suffix t g a i ∧
      Log g (xs ++ [.Body i]) t.before t.repeated t.identities ∧ Names g xs t := by
  have key : Admit.Walk.written g (.Body i) = identity true a i := by
    simp only [Admit.Walk.written,body,identity,Option.bind_eq_bind,Option.bind_some]
    cases a.kind <;> rfl
  have read := (Admit.body_iff ..).mpr body
  rw [admission.order.Order.record,read,bind_ok]
  by_cases absent : identity true a i = none
  · refine ⟨s,?_,log.ids.skip (key.trans absent),log.members⟩
    cases kind : a.kind <;> simp [identity,kind] at absent
    simp [suffix,includeHead,core.slice.Slice.iter]
    rfl
  have hit : identity true a i = some (i,a.identity) := by
    cases kind : a.kind <;> simp [identity,kind] at absent ⊢
  obtain ⟨b,j,u,put,add,ids⟩ := log.ids.add (key.trans hit) room
  refine ⟨{s with before := u, identities := j, repeated := if b then s.repeated else true},
    ?_,ids,log.members.valid,log.members.size,log.members.first,log.members.known⟩
  cases kind : a.kind <;> simp [identity,kind] at hit <;>
    cases b <;> simp [put,add,suffix,includeHead,core.slice.Slice.iter] <;> rfl

private theorem record_body {a : graph.Algorithm} {ms} (parents : g.levels.val = [])
    (log : Records g xs s) (fresh : .Body i ∉ xs) (room : xs.length < Usize.max)
    (body : g.bodies.val[i.val]? = some a)
    (props : List.Forall₂ (memberEdge g) a.properties.val ms)
    (run : admission.order.Order.record s g i true = .ok z) :
    Records g (xs ++ [.Body i]) z := by
  obtain ⟨t,stamp,ids,names⟩ := body_stamp log room body
  rw [stamp,suffix] at run
  obtain ⟨u,head,run⟩ := returned run
  have heads : ∃ h, u = {t with heads := h} := by
    rw [includeHead] at head
    obtain ⟨o,_,head⟩ := returned head
    cases o with
    | none =>
      cases Result.ok_injective head
      exact ⟨t.heads,rfl⟩
    | some n =>
      obtain ⟨⟨_,h⟩,_,tail⟩ := returned head
      exact ⟨h,(Result.ok_injective tail).symm⟩
  obtain ⟨h,rfl⟩ := heads
  have unused : Duplicate.Present t.members i [] := by
    intro n
    refine ⟨by simp,?_⟩
    rintro ⟨m,hit⟩
    obtain ⟨q,hq,eq⟩ := names.known _ _ _ hit
    cases q <;> simp [stored,parents] at eq
    subst i
    exact (fresh hq).elim
  have rest := rest_start (alloc.vec.Vec.deref a.properties)
  rw [deref_val] at rest
  obtain ⟨keys,rfl,good,len,old⟩ :=
    member_scan (s := {t with heads := h}) (reads props) rest names.valid unused run
  have fields : group g (.Body i) = a.properties.val := by simp [group,stored,body]
  refine ⟨ids,good,?_,?_,?_⟩
  · simp only [Duplicate.record,count,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,fields,List.length_append]
    exact len.trans (Nat.add_le_add_right names.size _)
  · simp [Duplicate.record,names.first,sameLevel,fields,Duplicate.candidate]
  intro j n m hit
  by_cases same : j = i
  · exact ⟨.Body i,by simp,by rw [same];rfl⟩
  obtain ⟨q,mem,eq⟩ := names.known _ _ _ (old j same n m hit)
  exact ⟨q,List.mem_append_left _ mem,eq⟩

variable {p : Part} {seen : List Part} {w v : Work} {jobs : List Task}

private theorem first_visit {cs} (parents : g.levels.val = []) (bounds : Remaining g)
    (read : Children g true p cs) (fresh : p ∉ seen)
    (log : Records g (seen.filter (available g)) s)
    (stack : Stack w jobs) (width : jobs.length ≤ seen.length) (room : seen.length < Usize.max)
    (run : admission.order.enter g s p w false = .ok (z,v)) :
    Records g ((seen ++ [p]).filter (available g)) z ∧
    (if available g p then Stack v (.More p 0#usize::jobs) else Stack v jobs) := by
  obtain ⟨y,push,more⟩ := Stack.push stack (.More p 0#usize) (width.trans_lt room)
  rw [List.filter_append]
  cases read with
  | @body i a ms body props _ =>
    have get := (Admit.body_iff ..).mpr body
    cases pending : a.pending with
    | true =>
      have absent : a.parent = none := by
        cases eq : a.parent with
        | none => rfl
        | some k =>
          have small := (bounds.bodies _ (List.mem_of_getElem? body)).2.2.2.1 k (by simp [eq])
          simp [parents] at small
      simp only [admission.order.enter,get,bind_ok,pending,absent,↓reduceIte,Bool.false_eq_true] at run
      cases Result.ok_injective run
      simpa [available,body,pending] using And.intro log stack
    | false =>
      simp only [admission.order.enter,get,bind_ok,pending,Bool.false_eq_true,↓reduceIte] at run
      obtain ⟨t,record,run⟩ := returned run
      rw [push,bind_ok] at run
      cases Result.ok_injective run
      have next := record_body parents log (fun h => fresh (List.mem_filter.mp h).1)
        ((List.length_filter_le _ _).trans_lt room) body props record
      simpa [available,body,pending] using And.intro next more
  | level level _ _ _ => simp [parents] at level
  | expr | rows | head | patterns =>
    simp only [admission.order.enter,push,bind_ok] at run
    cases Result.ok_injective run
    simp only [List.filter_cons,available,↓reduceIte,List.filter_nil]
    exact ⟨⟨log.ids.skip rfl,log.members.skip rfl⟩,more⟩

/-- The agenda ranges over the original children. A pending body
installs no More frame, so its children never enter the agenda. The
marks still advance in both branches of a first visit. -/
private theorem walk {r : Network} {marks n} (parents : g.levels.val = []) (bounds : Remaining g)
    (cap : r.nodes.length + 2 ≤ Usize.max)
    (read : ∀ p ∈ r.nodes, Children g true p (r.children p))
    (bounded : ∀ p ∈ r.nodes, (r.children p).length ≤ Usize.max)
    (closed : ∀ p ∈ r.nodes, ∀ e ∈ r.children p, e.part ∈ r.nodes)
    (track : Tracked r marks seen) (log : Records g (seen.filter (available g)) s)
    (stack : Stack w jobs) (queue : ParentGraph.State r seen jobs xs n)
    (run : Admit.Walk.visit g w s marks = .ok z) :
    ∃ out, Tour (stopped g r) seen xs out ∧ ResultOf g (out.filter (available g)) z := by
  generalize size : ParentGraph.rank r seen n = k
  induction k using Nat.strong_induction_on generalizing seen w s marks jobs xs n with
  | ind k ih =>
    have length := track.bound
    cases queue with
    | @enter rest ps m p mem after width =>
      obtain ⟨u,take,tail⟩ := Stack.pop stack
      rw [Admit.Walk.visit,admission.order.traverse_loop,take,bind_ok] at run
      rcases mark_space cap track mem with ⟨old,used⟩|⟨fresh,j,put,extend⟩
      · simp only [uncurry_apply_pair,used,bind_ok,Bool.false_eq_true,↓reduceIte] at run
        obtain ⟨⟨_,h⟩,_,run⟩ := returned run
        have keep : Records g (seen.filter (available g)) {s with shared := h} :=
          ⟨log.ids,log.members.valid,log.members.size,log.members.first,log.members.known⟩
        have lt : ParentGraph.rank r seen m < k := by unfold ParentGraph.rank at size ⊢; omega
        obtain ⟨out,path,result⟩ := ih _ lt track keep tail (.inspect after width) run rfl
        exact ⟨out,.skip old path,result⟩
      · simp only [uncurry_apply_pair,put,bind_ok,↓reduceIte] at run
        obtain ⟨⟨t,v⟩,entry,run⟩ := returned run
        obtain ⟨record,tasks⟩ := first_visit parents bounds (read p mem) fresh log tail width
          (by omega) entry
        have lt := decrease_bound (n := m) bounded mem extend
        rw [size] at lt
        split at tasks
        next live =>
          obtain ⟨out,path,result⟩ := ih _ lt extend record tasks
            (.inspect (.more mem after) (by simpa)) run rfl
          refine ⟨out,.enter fresh ?_,result⟩
          simpa [ParentGraph.pending,destinations,stopped,live] using path
        next skipped =>
          have less : ParentGraph.rank r (seen ++ [p]) m < k := by
            unfold ParentGraph.rank at lt ⊢
            omega
          obtain ⟨out,path,result⟩ := ih _ less extend record tasks
            (.inspect after (by simp; omega)) run rfl
          refine ⟨out,.enter fresh ?_,result⟩
          simpa [destinations,stopped,skipped] using path
    | inspect idle width =>
      cases idle with
      | nil =>
        rw [Admit.Walk.done stack] at run
        cases Result.ok_injective run
        exact ⟨seen,.halt,log.ids.before,log.ids.collision,log.members.first⟩
      | @more rest ps m p j mem after =>
        have child := Structural.child (read p mem) j
        simp only [List.length_cons] at width
        cases edge : (r.children p)[j.val]? with
        | none =>
          rw [edge] at child
          obtain ⟨u,take,tail⟩ := Stack.pop stack
          rw [Admit.Walk.visit,admission.order.traverse_loop,take,bind_ok] at run
          simp only [uncurry_apply_pair,child,bind_ok] at run
          obtain ⟨v,_,run⟩ := returned run
          have keep : Records g (seen.filter (available g)) {s with after := v} :=
            ⟨log.ids,log.members.valid,log.members.size,log.members.first,log.members.known⟩
          have lt : ParentGraph.rank r seen m < k := by
            unfold ParentGraph.rank at size ⊢
            unfold remaining at size
            omega
          have empty : pending r p j = [] := by
            simp [ParentGraph.pending,List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp edge)]
          rw [empty,List.nil_append]
          exact ih _ lt track keep tail (.inspect after (by omega)) run rfl
        | some e =>
          rw [edge] at child
          obtain ⟨u,step,tasks⟩ := follow stack child s marks (by omega)
          rw [step] at run
          obtain ⟨incAt,next,before⟩ := further edge (bounded p mem)
          have lt : ParentGraph.rank r seen (m + remaining r p (inc j) + 1) < k := by
            unfold ParentGraph.rank remaining at size ⊢
            omega
          have link : pending r p j = e.part :: pending r p (inc j) := by
            simp only [ParentGraph.pending,next,List.map_cons]
          rw [link,List.cons_append]
          exact ih _ lt track log tasks
            (.enter (closed p mem e (List.mem_of_getElem? edge)) (.more mem after) (by simpa))
            run rfl

end DeclOrder

/-- The scan precedes the final verdict. Empty parent storage and the
graph bounds suffice for the encounter sequence on this path. -/
theorem scan_order :
    ∀ (g : graph.Graph) (i : graph.Node), g.levels.val = [] → Remaining g →
      ∀ (d : Diagram) (r : Network),
        Layout g .Evaluation d → .Expr i ∈ d.nodes →
        r.nodes = d.nodes →
        (∀ p ∈ r.nodes, Children g true p (r.children p) ∧
          (r.children p).Perm (d.edges p)) →
        ∀ s, admission.order.declarations g (.Expr i) = .ok s →
          ∃ xs, Tour (stopped g r) [] [.Expr i] xs ∧
            Admit.Walk.ResultOf g (xs.filter (Completion.available g)) s := by
  intro g i parents bounds d r layout start nodes edges s call
  have cap : r.nodes.length + 2 ≤ Usize.max := by rw [nodes]; exact layout.capacity
  have bounded : ∀ p ∈ r.nodes, (r.children p).length ≤ Usize.max :=
    fun p h => (edges p h).2.length_eq.le.trans (layout.bounded p (nodes ▸ h))
  have closed : ∀ p ∈ r.nodes, ∀ e ∈ r.children p, e.part ∈ r.nodes := by
    intro p mem e hit
    rw [nodes]
    exact layout.closed p (nodes ▸ mem) e ((edges p mem).2.mem_iff.mp hit)
  obtain ⟨o,make,log,_⟩ := Admit.Walk.initial g r
  obtain ⟨marks,new,track⟩ := first_marks r
  obtain ⟨u,init,empty⟩ := Stack.fresh Task
  obtain ⟨w,add,stack⟩ := Stack.push empty (.Enter (.Expr i)) (by simp; omega)
  simp only [admission.order.declarations,admission.order.traverse,make,new,init,add,bind_ok] at call
  obtain ⟨z,run,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨xs,tour,result⟩ := DeclOrder.walk parents bounds cap
    (fun p h => (edges p h).1) bounded closed track (s := o) ⟨log.ids,log.members⟩ stack
    (.enter (by rwa [nodes]) .nil le_rfl) run
  exact ⟨xs,tour,result.before,result.collision,result.duplicate⟩

/-- The order field of Stages for the returned source declarations.
The permutation transfers bounds and closure only. The child reads
themselves determine the first encounter of each handle. -/
theorem source_declaration_order :
    ∀ (g : graph.Graph) (id : graph.Instance)
      (i : graph.Node) (acc : Slice host.Access),
      Prepared g id i acc → Remaining g →
      ∀ (d : Diagram) (r : Network),
        Layout g .Evaluation d → .Expr i ∈ d.nodes →
        Below d (.Expr i) 300 → Active g i (selected g r) →
        r.nodes = d.nodes →
        (∀ p ∈ r.nodes, Children g true p (r.children p) ∧
          (r.children p).Perm (d.edges p)) →
        ∀ s, admission.order.declarations g (.Expr i) = .ok s →
          ∃ xs, Tour (stopped g r) [] [.Expr i] xs ∧
            Admit.Walk.ResultOf g (xs.filter (Completion.available g)) s := by
  intro g id i acc facts bounds d r layout start _ _ nodes edges s call
  exact scan_order g i facts.parents bounds d r layout start nodes edges s call

end RustM4.SourceAdmission
