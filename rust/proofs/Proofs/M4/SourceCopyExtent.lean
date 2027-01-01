import Proofs.M4.SourceCopyCosts
import Proofs.M4.SourceCopyDestinations
import Proofs.M4.SourceCopyGrowth
import Proofs.M4.SourceCopyStack

/-! Separate growth bounds for the tables written by `Copies.of`.

The termination budget pays for running the walk. For the size bounds we
also keep the distinct keys actually reached. Each brings its own saved
rows and one close. A visit spends one unit even on an index hit. A miss
schedules a leave below the child visits, reserving room for one write.

These statements concern the extracted functions in `Generated.KatlangKernel`.
Their application to Rust relies on rustc, Charon, Aeneas and its library
models. No admission or loader result is needed. -/

namespace RustM4.Configured.SourceCopyExtent

open Aeneas.Std katlang_kernel Clauses Clauses.CopyWalk materialization.copy

variable {a g h : graph.Graph} {text : Slice materialization.Original}
  {roots : Slice graph.Instance} {c d : Copies} {xs : List Step} {v : Nat}

/-- A prefix of the actual copy, starting after the root iterator.
The counter records every visit popped, including repeated lookups. -/
inductive Prefix (a : graph.Graph) (text : Slice materialization.Original)
    (roots : Slice graph.Instance) : graph.Graph → Copies → Nat → Prop where
  | start {z c g} (make : Copies.new = .ok z)
      (loop : Copies.of_loop0 ⟨roots,0⟩ a z = .ok (g,c)) : Prefix a text roots g c 0
  | enter {g c v w i d h} (prior : Prefix a text roots g c v)
      (pop : walk.Pending.pop c.work = .ok (some (.Body i),w))
      (call : Copies.enter {c with work := w} g text i = .ok (d,h)) :
      Prefix a text roots h d v
  | close {g c v w i d h} (prior : Prefix a text roots g c v)
      (pop : walk.Pending.pop c.work = .ok (some (.Close i),w))
      (call : Copies.close {c with work := w} g text i = .ok (d,h)) :
      Prefix a text roots h d v
  | visit {g c v w n d h} (prior : Prefix a text roots g c v)
      (pop : walk.Pending.pop c.work = .ok (some (.Visit n),w))
      (call : Copies.visit {c with work := w} g n = .ok (d,h)) :
      Prefix a text roots h d (v + 1)
  | leave {g c v w n d h} (prior : Prefix a text roots g c v)
      (pop : walk.Pending.pop c.work = .ok (some (.Leave n),w))
      (call : Copies.leave {c with work := w} g n = .ok (d,h)) :
      Prefix a text roots h d v

private structure Rates (b : Catalog a text) where
  price : graph.Node → Nat
  seen : List graph.Node
  prices : Prices b.children (b.domain.flatMap b.roots) b.expressions price seen

variable {b : Catalog a text} {r : Rates b} {paid js : List graph.Instance}

private def inputs (b : Catalog a text) : Step → List graph.Node
  | .Body i => b.roots i
  | .Visit n => [n]
  | .Close _ | .Leave _ => []

private def closes : Step → Option graph.Instance
  | .Body i | .Close i => some i
  | .Visit _ | .Leave _ => none

private def writes : Step → Nat
  | .Leave _ => 1
  | .Visit _ | .Body _ | .Close _ => 0

/-- Until entry, both the visits and the close are held by the body task.
Pending leaves pay for nodes, links and the rows written by expressions. -/
private structure Account (r : Rates b) (g : graph.Graph) (c : Copies) (xs : List Step)
    (v : Nat) (paid : List graph.Instance) : Prop where
  once : paid.Nodup
  inside : paid ⊆ b.domain
  mapped : ∀ i ∈ paid, ∃ j, Ownership.Entry c.bodies i 0#usize j
  seen : xs.flatMap (inputs b) ⊆ r.seen
  visits : v + ((xs.flatMap (inputs b)).map r.price).sum ≤
    ((paid.flatMap b.roots).map r.price).sum
  bodies : g.bodies.val.length = a.bodies.val.length + paid.length
  members : g.members.val.length + ((xs.filterMap closes).map b.properties).sum =
    a.members.val.length + (paid.map b.properties).sum
  nodes : g.nodes.val.length + (xs.map writes).sum ≤ a.nodes.val.length + v
  links : g.links.val.length + (xs.map writes).sum ≤ a.links.val.length + v
  rows : g.rows.val.length + (xs.map writes).sum + 2 * (xs.filterMap closes).length ≤
    a.rows.val.length + v + 2 * paid.length

private theorem queued (b : Catalog a text) (js : List graph.Instance) :
    let ys := js.map materialization.copy.Task.Body
    ys.flatMap (inputs b) = js.flatMap b.roots ∧
    ys.filterMap closes = js ∧ (ys.map writes).sum = 0 := by
  induction js with
  | nil => simp
  | cons i js ih => simp [-List.map_map,inputs,closes,writes,ih.1,ih.2.1,ih.2.2]

private theorem Account.enqueue (prior : Account r g c xs v paid)
    (step : Enqueued g c h d xs js) (sub : js ⊆ b.domain) (once : js.Nodup) :
    Account r h d (js.reverse.map materialization.copy.Task.Body ++ xs) v
      (js.reverse ++ paid) := by
  have within : js.reverse ⊆ b.domain := fun {_} m => sub (List.mem_reverse.mp m)
  have terms : js.reverse.flatMap b.roots ⊆ r.seen := by
    intro n hit
    obtain ⟨i,m,e⟩ := List.mem_flatMap.mp hit
    exact r.prices.roots (List.mem_flatMap.mpr ⟨i,within m,e⟩)
  obtain ⟨visits,close,leave⟩ := queued b js.reverse
  refine ⟨List.nodup_append.mpr ⟨by simpa using once,prior.once,?_⟩,
    List.append_subset.mpr ⟨within,prior.inside⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i mem j old eq
    subst j
    exact (step.fresh i (List.mem_reverse.mp mem)).1 (prior.mapped i old)
  · intro i mem
    rcases List.mem_append.mp mem with fresh | old
    · exact (step.fresh i (List.mem_reverse.mp fresh)).2
    exact (prior.mapped i old).imp fun j hit => step.old i j hit
  · rw [List.flatMap_append,visits]
    exact List.append_subset.mpr ⟨terms,prior.seen⟩
  · simp only [List.flatMap_append,visits,List.map_append,List.sum_append]
    have := prior.visits
    omega
  · rw [step.size,prior.bodies,List.length_append,List.length_reverse]
    omega
  · rw [step.frame,List.filterMap_append,close,List.map_append,List.sum_append,
      List.map_append,List.sum_append]
    dsimp only
    have := prior.members
    omega
  · rw [step.frame,List.map_append,List.sum_append,leave,Nat.zero_add]
    exact prior.nodes
  · rw [step.frame,List.map_append,List.sum_append,leave,Nat.zero_add]
    exact prior.links
  rw [step.frame,List.map_append,List.sum_append,leave,Nat.zero_add,
    List.filterMap_append,close,List.length_append,List.length_append]
  dsimp only
  have := prior.rows
  omega

private theorem pushed (b : Catalog a text) (ns : List graph.Node) :
    let ys := ns.map materialization.copy.Task.Visit
    ys.flatMap (inputs b) = ns ∧ ys.filterMap closes = [] ∧ (ys.map writes).sum = 0 := by
  induction ns with
  | nil => simp
  | cons n ns ih => simp [-List.map_map,inputs,closes,writes,ih.1,ih.2.2]

private theorem Account.enter {i : graph.Instance} {u t : List graph.Node}
    (prior : Account r g c (.Body i :: xs) v paid) (eq : b.roots i = u ++ t) :
    Account r g c (bodyTasks i u t ++ xs) v paid := by
  rw [bodyTasks,←List.map_append,←eq]
  obtain ⟨terms,noClose,noWrite⟩ := pushed b (b.roots i)
  obtain ⟨once,inside,mapped,seen,visits,bodies,members,nodes,links,rows⟩ := prior
  refine ⟨once,inside,mapped,?_,?_,bodies,?_,?_,?_,?_⟩
  all_goals
    simp only [List.append_assoc,List.singleton_append,List.flatMap_append,List.flatMap_cons,
      inputs,terms,List.filterMap_append,noClose,List.filterMap_cons,closes,List.nil_append,
      List.map_append,List.sum_append,noWrite,List.map_cons,List.sum_cons,writes,Nat.zero_add]
      at seen visits members nodes links rows ⊢
    assumption

private theorem Account.hit {n : graph.Node} (prior : Account r g c (.Visit n :: xs) v paid) :
    Account r g c xs (v + 1) paid := by
  obtain ⟨once,inside,mapped,seen,visits,bodies,members,nodes,links,rows⟩ := prior
  simp only [List.flatMap_cons,inputs,List.singleton_append,List.map_cons,List.sum_cons,
    List.filterMap_cons,closes,writes,Nat.zero_add] at seen visits members nodes links rows
  have pos := (r.prices.valid n (seen List.mem_cons_self)).2
  exact ⟨once,inside,mapped,fun {_} m => seen (List.mem_cons_of_mem _ m),by omega,
    bodies,members,by omega,by omega,by omega⟩

private theorem Account.visit {n : graph.Node} {es : List Ownership.Address}
    (prior : Account r g c (.Visit n :: xs) v paid) (eq : b.children n = es.map Prod.fst) :
    Account r g c (nodeTasks n es ++ xs) (v + 1) paid := by
  have tasks : nodeTasks n es ++ xs =
      (b.children n).reverse.map materialization.copy.Task.Visit ++ .Leave n :: xs := by
    simp only [nodeTasks,eq,List.map_reverse,List.map_map,Function.comp_def,
      List.append_assoc,List.singleton_append]
  rw [tasks]
  obtain ⟨terms,noClose,noWrite⟩ := pushed b (b.children n).reverse
  obtain ⟨once,inside,mapped,seen,visits,bodies,members,nodes,links,rows⟩ := prior
  simp only [List.flatMap_cons,inputs,List.singleton_append,List.map_cons,List.sum_cons,
    List.filterMap_cons,closes,writes,Nat.zero_add] at seen visits members nodes links rows
  obtain ⟨sub,price⟩ := r.prices.valid n (seen List.mem_cons_self)
  refine ⟨once,inside,mapped,?_,?_,bodies,?_,?_,?_,?_⟩
  · rw [List.flatMap_append,terms,List.flatMap_cons,inputs,List.nil_append]
    exact List.append_subset.mpr ⟨fun {_} m => sub (List.mem_reverse.mp m),
      fun {_} m => seen (List.mem_cons_of_mem _ m)⟩
  · rw [List.flatMap_append,terms,List.flatMap_cons,inputs,List.nil_append,
      List.map_append,List.sum_append,List.map_reverse,List.sum_reverse]
    omega
  · rw [List.filterMap_append,noClose,List.nil_append,List.filterMap_cons,closes]
    exact members
  all_goals
    simp only [List.map_append,List.sum_append,noWrite,List.map_cons,List.sum_cons,
      writes,List.filterMap_append,noClose,List.filterMap_cons,closes,List.nil_append]
    omega

private theorem Account.leave {n : graph.Node} {t : graph.Graph} {e : graph.Expression}
    (prior : Account r g c (.Leave n :: xs) v paid)
    (same : d.bodies = c.bodies) (step : TermGrowth g t)
    (shape : h = {t with nodes := h.nodes}) (add : h.nodes.val = g.nodes.val ++ [e]) :
    Account r h d xs v paid := by
  obtain ⟨once,inside,mapped,seen,visits,bodies,members,nodes,links,rows⟩ := prior
  simp only [List.flatMap_cons,inputs,List.nil_append,List.map_cons,List.sum_cons,
    List.filterMap_cons,closes,writes] at seen visits members nodes links rows
  refine ⟨once,inside,by rw [same]; exact mapped,seen,visits,?_,?_,?_,?_,?_⟩
  · rw [shape,step.shape]; exact bodies
  · rw [shape,step.shape]; exact members
  · rw [add,List.length_append,List.length_singleton]
    omega
  all_goals
    have total := step.count
    have moreRows := step.rows.length_le
    have moreLinks := step.links.length_le
    rw [shape]
    dsimp only
    omega

private theorem Account.close {i j : graph.Instance} {o : materialization.Original}
    {x y : graph.Algorithm} (prior : Account r g c (.Close i :: xs) v paid)
    (step : ClosedCopy g h o j x y) (props : b.properties i = x.properties.val.length) :
    Account r h c xs v paid := by
  obtain ⟨once,inside,mapped,seen,visits,bodies,members,nodes,links,rows⟩ := prior
  simp only [List.flatMap_cons,inputs,List.nil_append,List.map_cons,List.sum_cons,
    List.filterMap_cons,closes,writes,props,List.length_cons,Nat.zero_add]
    at seen visits members nodes links rows
  refine ⟨once,inside,mapped,seen,visits,step.bodies.trans bodies,?_,?_,?_,?_⟩
  · rw [step.memberCount]
    omega
  · rw [step.shape]; exact nodes
  · rw [step.shape]; exact links
  rw [step.rowCount]
  unfold row_slots
  split_ifs <;> omega

variable {p : Budget a text}

/-- The budget can choose its own list of unpaid keys. The distinct paid
keys in the account are the ones for which we saw an allocation. -/
private def Ready (p : Budget a text) (r : Rates b) (g : graph.Graph) (c : Copies) (v : Nat) :=
  ∃ xs unpaid paid, Stack c.work xs ∧ State p g c xs unpaid ∧
    Room g (remaining p xs unpaid) ∧ Account r g c xs v paid

private theorem start (domain : p.domain = b.domain) (inside : roots.val ⊆ b.domain)
    (space : a.bodies.val.length + roots.val.length ≤ Usize.max)
    (room : Room a (reserve p.cost p.domain))
    {z} (make : Copies.new = .ok z)
    (loop : Copies.of_loop0 ⟨roots,0⟩ a z = .ok (g,c)) : Ready p r g c 0 := by
  obtain ⟨_,_,_,js,new,run,step,subset,once,_⟩ :=
    copy_roots (roots := roots)
      (fun i m => p.read (.start a) i (by rw [domain]; exact inside m)) space
  cases Result.ok_injective (new.symm.trans make)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans loop))
  have sub : js ⊆ b.domain := fun {_} m => inside (subset.subset m)
  have valid : js ⊆ p.domain := by rwa [domain]
  have all : Covered z p.domain p.domain := fun _ m => .inl m
  obtain ⟨left,paid,_,eq⟩ := transfer p.cost all step valid once
  have empty : Account r a z [] 0 [] := by constructor <;> simp
  refine ⟨_,left,_,step.pending,⟨step.ok,(Retained.start a).enqueued step,
    source_copy_destinations.roots make loop,paid,?_⟩,room.queue step ?_,
    empty.enqueue step sub once⟩
  · intro x m
    rw [List.append_nil] at m
    obtain ⟨i,rev,rfl⟩ := List.mem_map.mp m
    have mem := List.mem_reverse.mp rev
    exact ⟨valid mem,(step.fresh i mem).2⟩
  simpa only [remaining,work,List.map_nil,List.sum_nil,Nat.add_zero] using eq.le

private theorem Ready.pop {x : Step} {w} (prior : Ready p r g c v)
    (pop : walk.Pending.pop c.work = .ok (some x,w)) :
    let d := {c with work := w}
    ∃ xs unpaid paid, State p g d xs unpaid ∧ Stack d.work xs ∧ Known p d x ∧
      Room g (remaining p (x :: xs) unpaid) ∧ Account r g d (x :: xs) v paid := by
  obtain ⟨ys,unpaid,paid,stack,state,room,account⟩ := prior
  cases ys with
  | nil => rw [Stack.nil stack] at pop; cases Result.ok_injective pop
  | cons y ys =>
    obtain ⟨_,run,tail⟩ := Stack.pop stack
    cases Result.ok_injective (run.symm.trans pop)
    refine ⟨ys,unpaid,paid,state.pop _,tail,?_,room,?_⟩
    · have first := state.known x List.mem_cons_self
      cases x <;> exact first
    exact ⟨account.once,account.inside,account.mapped,account.seen,account.visits,
      account.bodies,account.members,account.nodes,account.links,account.rows⟩

/-- The active prefix of the stack fixes the task list, even when the
storage beyond its cursor is reused. Thus the original job theorems
supply the state and room for exactly the tasks we charge. -/
private theorem ready {due} (next : Next p h d due) (stack : Stack d.work xs)
    (account : Account r h d xs v paid) : Ready p r h d v := by
  obtain ⟨ys,left,other,state,room,_⟩ := next
  obtain ⟨_,one⟩ := RustM3.Slots.data stack
  obtain ⟨_,two⟩ := RustM3.Slots.data other
  have eq : xs.reverse = ys.reverse := List.append_inj_left (one.symm.trans two)
    (by rw [List.length_reverse,List.length_reverse,←RustM3.Slots.size stack,
      RustM3.Slots.size other])
  have same : xs = ys := by simpa using congrArg List.reverse eq
  subst ys
  exact ⟨xs,left,paid,stack,state,room,account⟩

private theorem Ready.enter {w i} (prior : Ready p r g c v) (domain : p.domain = b.domain)
    (pop : walk.Pending.pop c.work = .ok (some (.Body i),w))
    (call : Copies.enter {c with work := w} g text i = .ok (d,h)) : Ready p r h d v := by
  obtain ⟨xs,unpaid,paid,state,stack,known,room,account⟩ := prior.pop pop
  obtain ⟨_,_,run,next⟩ := enter_job (i := i) source_copy_destinations state stack known room
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans run))
  rw [remaining_cons] at room
  obtain ⟨inside,_⟩ := known
  obtain ⟨x,_,u,t,read,saved,opens,output,members,children,_,charge,_⟩ := p.bodies i inside
  have sub : nested_bodies g x ⊆ p.domain := by
    rw [state.kept.nested members]
    exact children
  have space : xs.length + 1 + t.val.length + u.val.length +
      (nested_bodies g x).length ≤ Usize.max := by
    have old := stack_size p.cost xs
    have add := stack_size p.cost (bodyTasks i u.val t.val)
    simp only [bodyTasks,List.length_append,List.length_map,List.length_singleton] at add charge
    rw [nested_bodies,List.length_append,List.length_map]
    have := List.length_filterMap_le (fun m => g.members.val[m.val]?.map (·.body)) x.properties.val
    have bound := room.stack
    unfold remaining at bound
    omega
  obtain ⟨_,_,js,enter,step,subset,once,_⟩ :=
    copy_enter state.ok stack saved (at_old state.kept.rows output) (at_old state.kept.rows opens)
      (at_old state.kept.bodies read)
      (fun m mem => (members m mem).imp fun _ get => at_old state.kept.members get)
      (fun j mem => p.read state.kept j (sub mem)) (by have := room.bodies; omega) space
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans enter))
  have eq : b.roots i = u.val ++ t.val := by
    obtain ⟨_,_,_,_,_,o,l,k,_,_,roots,_⟩ := b.bodies i (by rwa [←domain])
    cases Option.some.inj (o.symm.trans saved)
    cases Option.some.inj (l.symm.trans opens)
    cases Option.some.inj (k.symm.trans output)
    exact roots
  have within : js ⊆ b.domain := by
    rw [←domain]
    exact fun {_} m => sub (subset.subset m)
  have scheduled : Enqueued g {c with work := w} h d (bodyTasks i u.val t.val ++ xs) js := by
    simpa only [bodyTasks,List.append_assoc,List.singleton_append] using step
  exact ready next scheduled.pending ((account.enter eq).enqueue scheduled within once)

private theorem Ready.visit {w n} (prior : Ready p r g c v) (domain : p.domain = b.domain)
    (pop : walk.Pending.pop c.work = .ok (some (.Visit n),w))
    (call : Copies.visit {c with work := w} g n = .ok (d,h)) : Ready p r h d (v + 1) := by
  obtain ⟨xs,unpaid,paid,state,stack,known,room,account⟩ := prior.pop pop
  obtain ⟨_,_,run,next⟩ := visit_job (n := n) source_copy_destinations state stack known room
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans run))
  rw [remaining_cons] at room
  obtain ⟨e,es,get,children,block,_,charge⟩ := p.nodes n known
  have add := stack_size p.cost (nodeTasks n es)
  have len : (nodeTasks n es).length = es.length + 1 := by simp [nodeTasks]
  rw [len] at add
  have old := stack_size p.cost xs
  have limit := room.stack
  unfold remaining at limit
  obtain ⟨_,_,visit,step⟩ :=
    copy_visit state.ok stack (at_old state.kept.nodes get)
      (state.kept.children children) (by omega)
      (fun i eq => ⟨p.read state.kept i (block i eq),by have := room.bodies; omega,by omega⟩)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans visit))
  have seen : n ∈ r.seen := account.seen (by simp [inputs])
  have eq : b.children n = es.map Prod.fst := by
    obtain ⟨_,_,read,kids,_,eq⟩ := b.nodes n (r.prices.used seen)
    cases Option.some.inj (read.symm.trans get)
    cases Option.some.inj (kids.symm.trans children)
    exact eq
  cases step with
  | hit => exact ready next stack account.hit
  | ordinary _ _ st =>
    have step : Enqueued g {c with work := w} h d (nodeTasks n es ++ xs) [] := by
      simpa only [nodeTasks,List.append_assoc,List.singleton_append] using st
    exact ready next step.pending ((account.visit eq).enqueue step (List.nil_subset _) .nil)
  | @block _ _ js i _ _ term _ st sub _ =>
    have zero : es = [] := by
      rw [term,Ownership.children] at children
      exact (Option.some.inj children).symm
    subst es
    have within : js ⊆ b.domain := by
      intro j m
      cases List.mem_singleton.mp (sub.subset m)
      rw [←domain]
      exact block _ term
    exact ready next st.pending
      ((account.visit eq).enqueue st within ((List.nodup_singleton _).sublist sub))

private theorem Ready.close {w i} (prior : Ready p r g c v) (domain : p.domain = b.domain)
    (pop : walk.Pending.pop c.work = .ok (some (.Close i),w))
    (call : Copies.close {c with work := w} g text i = .ok (d,h)) : Ready p r h d v := by
  obtain ⟨xs,unpaid,paid,state,stack,known,room,account⟩ := prior.pop pop
  obtain ⟨_,_,run,next⟩ := close_job (i := i) state stack known room
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans call))
  rw [remaining_cons] at room
  obtain ⟨inside,j,mapped⟩ := known
  obtain ⟨x,o,_,_,get,saved,opens,output,members,_,_,_,price⟩ := p.bodies i inside
  obtain ⟨_,y,target,width⟩ := state.dest.mapped i j mapped
  have space := room.members
  have lists : CloseLists g o :=
    ⟨fun _ => ⟨_,at_old state.kept.rows opens⟩,
      fun _ => ⟨_,at_old state.kept.rows output⟩,by have := room.rows; omega⟩
  obtain ⟨_,close,_,step⟩ := copy_close state.ok.toCopyIndex saved
    (at_old state.kept.bodies get) mapped target lists
    (fun m mem => (members m mem).imp fun _ read => at_old state.kept.members read)
    (by omega) (by omega)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (close.symm.trans call))
  obtain ⟨_,_,_,_,read,_,_,_,_,_,_,props,_⟩ := b.bodies i (by rwa [←domain])
  cases Option.some.inj (read.symm.trans get)
  exact ready next stack (account.close step props)

private theorem Ready.leave {w n} (prior : Ready p r g c v)
    (pop : walk.Pending.pop c.work = .ok (some (.Leave n),w))
    (call : Copies.leave {c with work := w} g n = .ok (d,h)) : Ready p r h d v := by
  obtain ⟨xs,unpaid,paid,state,stack,known,room,account⟩ := prior.pop pop
  obtain ⟨_,_,run,next⟩ := leave_job (n := n) state stack known room
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (run.symm.trans call))
  rw [remaining_cons] at room
  obtain ⟨_,_,get,children,_,_,_⟩ := p.nodes n known
  obtain ⟨_,_,leave,_,frame,_,_,_,_,growth,shape,added⟩ :=
    copy_leave state.ok.toCopyIndex (at_old state.kept.nodes get)
      (term_space (state.kept.children children) room) (by have := room.nodes; omega)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (leave.symm.trans call))
  exact ready next (by rw [frame]; exact stack)
    (account.leave (by rw [frame]) growth shape added)

private theorem Prefix.ready (history : Prefix a text roots g c v)
    (domain : p.domain = b.domain) (inside : roots.val ⊆ b.domain)
    (space : a.bodies.val.length + roots.val.length ≤ Usize.max)
    (room : Room a (reserve p.cost p.domain)) : Ready p r g c v := by
  induction history with
  | start make loop => exact SourceCopyExtent.start domain inside space room make loop
  | enter _ pop call ih => exact ih.enter domain pop call
  | close _ pop call ih => exact ih.close domain pop call
  | visit _ pop call ih => exact ih.visit domain pop call
  | leave _ pop call ih => exact ih.leave pop call

private theorem Prefix.account (history : Prefix a text roots g c v) (b : Catalog a text)
    (inside : roots.val ⊆ b.domain)
    (space : a.bodies.val.length + roots.val.length ≤ Usize.max) (room : Room a b.space) :
    ∃ rates : Rates b, ∃ xs paid, Stack c.work xs ∧ Account rates g c xs v paid := by
  obtain ⟨plan,domain,le⟩ := b.budget
  obtain ⟨f,seen,prices⟩ := price_rows b.supply
  let rates : Rates b := ⟨f,seen,prices⟩
  obtain ⟨xs,_,paid,stack,_,_,acc⟩ :=
    history.ready (r := rates) domain inside space (room.reduce le)
  exact ⟨rates,xs,paid,stack,acc⟩

private theorem weighted {is₀ : List graph.Instance}
    (part : paid.Subperm is₀) (weight : graph.Instance → Nat) :
    (paid.map weight).sum ≤ (is₀.map weight).sum := by
  obtain ⟨_,perm,sub⟩ := part
  rw [← (perm.map weight).sum_eq]
  exact (sub.map weight).sum_le_sum fun _ _ => Nat.zero_le _

private theorem collected (b : Catalog a text) (f : graph.Node → Nat)
    (is₀ : List graph.Instance) :
    ((is₀.flatMap b.roots).map f).sum = (is₀.map fun i => ((b.roots i).map f).sum).sum := by
  induction is₀ with
  | nil => rfl
  | cons i is₀ ih => rw [List.flatMap_cons,List.map_append,List.sum_append,ih,
      List.map_cons,List.sum_cons]

/-- At every step the body growth is the size of a distinct list of
mapped sources. Only their properties can be charged, even when a
member or a block requests a body that is already on the stack. -/
theorem Prefix.extent (history : Prefix a text roots g c v) (b : Catalog a text)
    (inside : roots.val ⊆ b.domain)
    (space : a.bodies.val.length + roots.val.length ≤ Usize.max) (room : Room a b.space) :
    v ≤ b.expressions.length ∧
    ∃ paid : List graph.Instance, paid.Nodup ∧ paid ⊆ b.domain ∧
      (∀ i ∈ paid, ∃ j, Ownership.Entry c.bodies i 0#usize j) ∧
      g.bodies.val.length = a.bodies.val.length + paid.length ∧
      g.members.val.length ≤ a.members.val.length + (paid.map b.properties).sum ∧
      g.nodes.val.length ≤ a.nodes.val.length + v ∧
      g.links.val.length ≤ a.links.val.length + v ∧
      g.rows.val.length ≤ a.rows.val.length + v + 2 * paid.length := by
  obtain ⟨rates,xs,paid,_,acc⟩ := history.account b inside space room
  -- Taking a subpermutation preserves multiplicities in the rows of each body.
  have part := acc.once.subperm acc.inside
  have limit := rates.prices.bound
  have visits := acc.visits
  rw [collected] at limit visits
  have sub := weighted part (fun i => ((b.roots i).map rates.price).sum)
  refine ⟨by omega,paid,acc.once,acc.inside,acc.mapped,acc.bodies,?_,?_,?_,?_⟩
  · have := acc.members
    omega
  · have := acc.nodes
    omega
  · have := acc.links
    omega
  have := acc.rows
  omega

open Access.Root

/-- Follow the four branches of the extracted loop to its last pop. -/
private theorem walked (b : Catalog a text) (inside : roots.val ⊆ b.domain)
    (space : a.bodies.val.length + roots.val.length ≤ Usize.max) (room : Room a b.space) :
    ∀ g c, Returns (fun out =>
      ∀ v, Prefix a text roots g c v → ∃ k, Prefix a text roots out.1
        ⟨out.2.1,out.2.2.1,out.2.2.2.1,out.2.2.2.2⟩ k ∧ Stack out.2.2.2.2 [])
      (Copies.of_loop1 g text c) := by
  apply Copies.of_loop1.fixpoint_induct text (motive := fun loop => ∀ g c, Returns (fun out =>
      ∀ v, Prefix a text roots g c v → ∃ k, Prefix a text roots out.1
        ⟨out.2.1,out.2.2.1,out.2.2.2.1,out.2.2.2.2⟩ k ∧ Stack out.2.2.2.2 [])
      (loop g c))
  · frame_admissible
  intro loop ih g c out call v prior
  obtain ⟨⟨o,w⟩,pop,call⟩ := returned call
  cases o with
  | none =>
    cases Result.ok_injective call
    obtain ⟨_,xs,_,stack,_⟩ := prior.account b inside space room
    cases xs with
    | nil =>
      cases Result.ok_injective ((Stack.nil stack).symm.trans pop)
      exact ⟨v,prior,stack⟩
    | cons =>
      obtain ⟨_,step,_⟩ := Stack.pop stack
      cases Result.ok_injective (step.symm.trans pop)
  | some task =>
    cases task <;> obtain ⟨⟨_,_⟩,step,call⟩ := returned call
    · exact ih _ _ _ call _ (prior.enter pop step)
    · exact ih _ _ _ call _ (prior.close pop step)
    · exact ih _ _ _ call _ (prior.visit pop step)
    · exact ih _ _ _ call _ (prior.leave pop step)

/-- The actual return has one pair per written node. The total visit
count also covers lookups that found a copy and skipped the write. -/
theorem source_copy_visits (b : Catalog g text) (inside : roots.val ⊆ b.domain)
    (space : g.bodies.val.length + roots.val.length ≤ Usize.max)
    (room : Room g b.space) :
    ∃ c h v, Copies.of g text roots = .ok (c,h) ∧ Prefix g text roots h c v ∧
      Stack c.work [] ∧ c.pairs.val.length ≤ v ∧ v ≤ b.expressions.length := by
  obtain ⟨plan,domain,le⟩ := b.budget
  obtain ⟨c,h,call,_⟩ := copy_of (b := plan) source_copy_destinations
    (by rwa [domain] : roots.val ⊆ plan.domain) space (room.reduce le)
  have trace : ∃ v, Prefix g text roots h c v ∧ Stack c.work [] := by
    unfold Copies.of at call
    obtain ⟨_,make,call⟩ := returned call
    obtain ⟨_,iter,call⟩ := returned call
    cases Result.ok_injective iter
    obtain ⟨⟨_,_⟩,seed,call⟩ := returned call
    obtain ⟨⟨_,_,_,_,_⟩,rest,call⟩ := returned call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact walked b inside space room _ _ _ rest _ (.start make seed)
  obtain ⟨v,history,empty⟩ := trace
  obtain ⟨limit,_,_,_,_,_,_,nodes,_⟩ := history.extent b inside space room
  rw [source_copy_growth call] at nodes
  exact ⟨c,h,v,call,history,empty,by omega,limit⟩

/-- Each table pays only for the corresponding writes. The roots may
repeat or share bodies, and the domain need not be duplicate-free. -/
theorem source_copy_extent (b : Catalog g text) (inside : roots.val ⊆ b.domain)
    (space : g.bodies.val.length + roots.val.length ≤ Usize.max)
    (room : Room g b.space) :
    ∃ c h, Copies.of g text roots = .ok (c,h) ∧
      h.nodes.val.length ≤ g.nodes.val.length + b.expressions.length ∧
      h.bodies.val.length ≤ g.bodies.val.length + b.domain.length ∧
      h.rows.val.length ≤ g.rows.val.length + b.expressions.length + 2 * b.domain.length ∧
      h.links.val.length ≤ g.links.val.length + b.expressions.length ∧
      h.members.val.length ≤ g.members.val.length + (b.domain.map b.properties).sum := by
  obtain ⟨c,h,v,call,history,_,_,limit⟩ := source_copy_visits b inside space room
  obtain ⟨_,paid,once,sub,_,bodies,members,nodes,links,rows⟩ :=
    history.extent b inside space room
  have part := once.subperm sub
  have count := part.length_le
  have props := weighted part b.properties
  exact ⟨c,h,call,by omega,by omega,by omega,by omega,by omega⟩

end RustM4.Configured.SourceCopyExtent
