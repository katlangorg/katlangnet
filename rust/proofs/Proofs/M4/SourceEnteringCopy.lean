import Proofs.M4.SourceEnteringGrowth

/-! The whole run of the copier. At each step every expression that was copied has its
children as copies, every body is either still empty and waiting or closed with the copy
of its contents, and the tables stay within the price of the clause. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses Clauses.CopyWalk
open materialization.copy
open SourceAdmission.SourceBranches (GraphAccess)

/-- What one more entry costs in the tables that a host walk visits. -/
def seats (g : graph.Graph) : Nat :=
  g.bodies.val.length + g.nodes.val.length + 2 * g.rows.val.length

/-- The size of the tables against the work that is left. -/
structure Fill (a g : graph.Graph) (due busy limit : Nat) : Prop where
  nodes : g.nodes.val.length + due ≤ a.nodes.val.length + limit
  rows : g.rows.val.length + due ≤ a.rows.val.length + limit
  links : g.links.val.length + due ≤ a.links.val.length + limit
  members : g.members.val.length + due ≤ a.members.val.length + limit
  bodies : g.bodies.val.length + due ≤ a.bodies.val.length + limit
  seats : (2 * seats g : Nat) + 3 * due + 3 * busy ≤ (2 * seats a : Nat) + 3 * limit

variable {a : graph.Graph} {text : Slice materialization.Original} {b : Budget a text}
  {g h : graph.Graph} {c d : Copies} {xs : List Step} {limit : Nat}
  {unpaid : List graph.Instance}

/-- The tables that the copier never writes. -/
def Same (a g : graph.Graph) : Prop :=
  g.levels = a.levels ∧ g.names = a.names ∧ g.patterns = a.patterns ∧
    g.next_identity = a.next_identity

structure Copying (b : Budget a text) (g : graph.Graph) (c : Copies) (xs : List Step)
    (limit : Nat) (unpaid : List graph.Instance) : Prop where
  state : State b g c xs unpaid
  same : Same a g
  placed : ∀ n m, Placed c n m → Expressed a g c n m
  nodes : ∀ e ∈ g.nodes.val, Handled g e.term ∧
    ∃ es, Ownership.children g e.term = some es ∧ es.length ≤ Usize.max
  rows : ∀ r ∈ g.rows.val, ∀ i ∈ r.val, i.val < g.nodes.val.length
  chains : ∀ v ∈ g.links.val, v.val.length < Usize.max ∧
    ∀ l ∈ v.val, l.operand.val < g.nodes.val.length
  members : ∀ m ∈ g.members.val, m.body.val < g.bodies.val.length
  backed : Backed a text c (fun n => ∃ m, Placed c n m) xs
  once : (waiting xs).Nodup
  homes : ∀ i j, Housed c i j → i ∈ waiting xs ∧ (∃ x, a.bodies.val[i.val]? = some x ∧
      g.bodies.val[j.val]? = some (blank x)) ∨
    i ∉ waiting xs ∧ ∃ x o y, Finished a text g c i j x o y
  single : ∀ i k j : graph.Instance, Housed c i j → Housed c k j → i = k
  onto : ∀ k, a.bodies.val.length ≤ k → k < g.bodies.val.length →
    ∃ i j : graph.Instance, j.val = k ∧ Housed c i j
  fill : Fill a g (CopyWalk.remaining b xs unpaid) (leaves xs) limit

/-- The step is done, and less work is left. -/
def Advanced (b : Budget a text) (limit : Nat) (h : graph.Graph) (d : Copies) (prior : Nat) :
    Prop :=
  ∃ ys left, Stack d.work ys ∧ Copying b h d ys limit left ∧ CopyWalk.remaining b ys left < prior

theorem Copying.room (run : Copying b g c xs limit unpaid) (room : Room a limit) :
    Room g (CopyWalk.remaining b xs unpaid) := by
  have kept := run.state.kept
  have := kept.nodes.length_le
  obtain ⟨_,_,_,_,_,_⟩ := room
  obtain ⟨_,_,_,_,_,_⟩ := run.fill
  constructor <;> omega

private theorem small (run : Copying b g c xs limit unpaid) {n m} (hit : Placed c n m) :
    m.val < g.nodes.val.length := by
  obtain ⟨_,_,_,_,_,place,_⟩ := run.placed n m hit
  exact (List.getElem?_eq_some_iff.mp place).choose

private theorem weight (b : Budget a text) (xs ys : List Step) (unpaid : List graph.Instance) :
    CopyWalk.remaining b (ys ++ xs) unpaid = CopyWalk.remaining b xs unpaid + work b.cost ys := by
  simp only [CopyWalk.remaining,work,List.map_append,List.sum_append]
  omega

/-- New tasks on the stack, with the instances that they will fill. -/
private theorem Copying.queue {x : Step} {ys : List Step} {js : List graph.Instance} {w}
    (run : Copying b g c (x :: xs) limit unpaid)
    (step : Enqueued g {c with work := w} h d (ys ++ xs) js)
    (new : Cloned g {c with work := w} h d js) (valid : js ⊆ b.domain) (once : js.Nodup)
    (dest : Destinations a.bodies.val.length h d) (known : ∀ y ∈ ys, Known b c y)
    (price : CopyWalk.remaining b xs unpaid + work b.cost ys < CopyWalk.remaining b (x :: xs) unpaid)
    (same : waiting ys = waiting [x]) (few : leaves ys ≤ leaves [x] + 1)
    (backed : Backed a text d (fun n => ∃ m, Placed d n m) (ys ++ xs)) :
    Advanced b limit h d (CopyWalk.remaining b (x :: xs) unpaid) := by
  have popped := run.state.pop w
  have prior : State b g {c with work := w} (ys ++ xs) unpaid :=
    ⟨popped.ok,popped.kept,popped.dest,popped.paid,fun y mem =>
      (List.mem_append.mp mem).elim (known y) (popped.known y)⟩
  obtain ⟨left,paid,_,eq⟩ := transfer b.cost prior.paid step valid once
  have index : d.nodes = c.nodes := (congrArg Copies.nodes step.table :)
  have shape := step.frame
  have nodes : h.nodes = g.nodes := by rw [shape]
  have rows : h.rows = g.rows := by rw [shape]
  have links : h.links = g.links := by rw [shape]
  have members : h.members = g.members := by rw [shape]
  have keep : Onward g c h d :=
    ⟨by rw [nodes],by rw [rows],by rw [links],by rw [members],step.prefixBefore.length_le,
      by rw [shape],fun n m hit => by rw [Placed,index]; exact hit,step.old⟩
  have stack : waiting (js.reverse.map materialization.copy.Task.Body ++ (ys ++ xs)) =
      js.reverse ++ waiting (x :: xs) := by
    rw [waiting_append,waiting_bodies,waiting_append,same,← waiting_append]
    rfl
  have state : State b h d (js.reverse.map materialization.copy.Task.Body ++ (ys ++ xs)) left := by
    refine ⟨step.ok,prior.kept.enqueued step,dest,paid,?_⟩
    intro y m
    rcases List.mem_append.mp m with fresh | old
    · obtain ⟨i,rev,rfl⟩ := List.mem_map.mp fresh
      have mem := List.mem_reverse.mp rev
      exact ⟨valid mem,(step.fresh i mem).2⟩
    have known := prior.known y old
    cases y with
    | Body i | Close i =>
      obtain ⟨hit,j,get⟩ := known
      exact ⟨hit,j,step.old _ _ get⟩
    | Visit | Leave => exact known
  have less : CopyWalk.remaining b (js.reverse.map materialization.copy.Task.Body ++ (ys ++ xs)) left +
      js.length = CopyWalk.remaining b xs unpaid + work b.cost ys := by
    rw [← weight]
    exact eq
  have busy : leaves (js.reverse.map materialization.copy.Task.Body ++ (ys ++ xs)) =
      leaves ys + leaves xs := by
    rw [leaves_append,leaves_bodies,leaves_append,Nat.zero_add]
  have before : leaves (x :: xs) = leaves [x] + leaves xs := leaves_append [x] xs
  have housed : ∀ i ∈ waiting (x :: xs), ∃ j, Housed c i j := by
    intro i mem
    obtain ⟨y,at_,eq⟩ := List.mem_filterMap.mp mem
    have known := run.state.known y at_
    cases y with
    | Body k | Close k =>
      cases Option.some.inj eq
      exact known.2
    | Visit | Leave => cases eq
  refine ⟨_,left,step.pending,⟨state,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,by omega⟩
  · rw [Same,shape]
    exact run.same
  · intro n m hit
    rw [Placed,index] at hit
    exact (run.placed n m hit).later keep
  · rw [nodes]
    intro e mem
    obtain ⟨valid,es,read,short⟩ := run.nodes e mem
    exact ⟨keep.reads valid,es,keep.children read,short⟩
  · rw [nodes,rows]
    exact run.rows
  · rw [nodes,links]
    exact run.chains
  · rw [members]
    exact fun m mem => (run.members m mem).trans_le keep.bodies
  · exact .queue (fun y mem => .inr ((List.mem_map.mp mem).imp fun _ hit => hit.2.symm))
      (backed.later (fun _ hit => .inl hit) fun _ _ => id)
  · rw [stack]
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr once,run.once,?_⟩
    rintro i left _ right rfl
    exact (step.fresh i (List.mem_reverse.mp left)).1 (housed i right)
  · intro i j hit
    rcases new.entries i j hit with old | ⟨mem,_,x,source,place⟩
    · rcases run.homes i j old with ⟨wait,x,source,place⟩ | ⟨free,x,o,y,done⟩
      · refine .inl ⟨?_,x,source,at_old step.prefixBefore place⟩
        rw [stack]
        exact List.mem_append_right _ wait
      refine .inr ⟨?_,x,o,y,
        done.later keep (by rw [done.place,at_old step.prefixBefore done.place])⟩
      rw [stack]
      intro mem
      rcases List.mem_append.mp mem with mem | mem
      · exact (step.fresh i (List.mem_reverse.mp mem)).1 ⟨j,old⟩
      exact free mem
    refine .inl ⟨?_,x,?_,place⟩
    · rw [stack]
      exact List.mem_append_left _ (List.mem_reverse.mpr mem)
    obtain ⟨y,_,_,_,read,_⟩ := b.bodies i (valid mem)
    cases Option.some.inj ((at_old run.state.kept.bodies read).symm.trans source)
    exact read
  · intro i k j one two
    by_cases low : j.val < g.bodies.val.length
    · rcases new.entries i j one with one | ⟨_,high,_⟩
      · rcases new.entries k j two with two | ⟨_,high,_⟩
        · exact run.single i k j one two
        omega
      omega
    exact new.single i k j (Nat.le_of_not_lt low) one two
  · intro k low high
    by_cases early : k < g.bodies.val.length
    · obtain ⟨i,j,eq,hit⟩ := run.onto k low early
      exact ⟨i,j,eq,step.old _ _ hit⟩
    exact new.onto k (Nat.le_of_not_lt early) high
  have size := step.size
  obtain ⟨_,_,_,_,_,_⟩ := run.fill
  rw [busy]
  rw [before] at *
  constructor <;> simp only [seats,nodes,rows,links,members,size] at * <;> omega

/-- The step that writes the copy of one expression. -/
private theorem Copying.leave {n : graph.Node} {w} (run : Copying b g c (.Leave n :: xs) limit unpaid)
    (stack : Stack w xs) (room : Room a limit) (empty : Ownership.containsRows a 0#usize []) :
    ∃ d h, Copies.leave {c with work := w} g n = .ok (d,h) ∧
      Advanced b limit h d (CopyWalk.remaining b (.Leave n :: xs) unpaid) := by
  have space := run.room room
  have state := run.state
  rw [remaining_cons] at space ⊢
  obtain ⟨e,es,source,children,blocks,_,_⟩ := b.nodes n (state.known _ List.mem_cons_self)
  have read := at_old state.kept.nodes source
  have kids := state.kept.children children
  have rooms := term_space kids space
  have low : g.nodes.val.length < Usize.max := by have := space.nodes; omega
  obtain ⟨x,t,term,growth⟩ :=
    copy_term (c := {c with work := w}) state.ok.nodes state.ok.bodies rooms
  have blank0 : Ownership.containsRows g 0#usize [] :=
    empty.imp fun _ hit => ⟨at_old state.kept.rows hit.1,hit.2⟩
  obtain ⟨soon,inner⟩ := run.backed.1 e es source children
  obtain ⟨image,lists,reads⟩ := term_image (c := {c with work := w}) state.ok.nodes blank0 rooms
    term kids soon
    (fun _ _ => small run) (fun i j call inside => by
      rcases body_answer state.ok.bodies call with hit | ⟨_,rfl⟩
      · exact state.ok.targets _ _ hit
      exact inside) (run.nodes e (List.mem_of_getElem? read)).1
  obtain ⟨fs,more,each⟩ := image.kids
  have nodes : t.nodes = g.nodes := by rw [growth.shape]
  have bodies : t.bodies = g.bodies := by rw [growth.shape]
  have members : t.members = g.members := by rw [growth.shape]
  obtain ⟨v,push,add⟩ := RustM2.push g.nodes {e with term := x} low
  have less := state.ok.pairs.trans_lt low
  obtain ⟨fresh,k,insert,aligned,first,added⟩ := Ownership.insert state.ok.nodes n 0#usize
    (alloc.vec.Vec.len g.nodes) (state.ok.unique.trans_lt less)
  obtain ⟨p,save,list⟩ := RustM2.push c.pairs (alloc.vec.Vec.len g.nodes,n) less
  have place : (alloc.vec.Vec.len g.nodes).val = g.nodes.val.length := alloc.vec.Vec.len_val _
  let d : Copies := {c with nodes := k, pairs := p, work := w}
  let h : graph.Graph := {t with nodes := v}
  have call : Copies.leave {c with work := w} g n = .ok (d,h) := by
    have get : graph.Graph.expr g n = .ok e := (Admit.expr_iff ..).mpr read
    simp only [Copies.leave,get,term,nodes,push,insert,save,bind_ok,uncurry_apply_pair]
    rfl
  have entries : ∀ q m, Placed d q m → Placed c q m ∨ q = n ∧ m = alloc.vec.Vec.len g.nodes := by
    intro q m hit
    cases fresh
    · change k = _ at added
      change Ownership.Entry k q 0#usize m at hit
      rw [added] at hit
      exact .inl hit
    exact ((added.2 _ _ _).mp hit).imp_right fun new => ⟨new.1,new.2.2⟩
  have older : ∀ q m, Placed c q m → Placed d q m := by
    intro q m hit
    cases fresh
    · change k = _ at added
      change Ownership.Entry k q 0#usize m
      rw [added]
      exact hit
    exact (added.2 _ _ _).mpr (.inl hit)
  have self : ∃ m, Placed d n m := by
    cases fresh
    · have : ¬¬∃ y, Ownership.Entry c.nodes n 0#usize y := fun no => by cases first.mpr no
      obtain ⟨m,hit⟩ := not_not.mp this
      exact ⟨m,older n m hit⟩
    exact ⟨_,(added.2 _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩
  have toT : Onward g c t c := ⟨by rw [nodes],growth.rows,growth.links,by rw [members],
    by rw [bodies],by rw [growth.shape],fun _ _ => id,fun _ _ => id⟩
  have keep : Onward g c h d := ⟨⟨_,add.symm⟩,growth.rows,growth.links,toT.members,toT.bodies,
    toT.words,older,fun _ _ => id⟩
  have last : Onward t c h d := ⟨by rw [nodes]; exact ⟨_,add.symm⟩,List.prefix_rfl,
    List.prefix_rfl,List.prefix_rfl,le_rfl,rfl,older,fun _ _ => id⟩
  have wide : g.nodes.val.length ≤ v.val.length := by rw [add]; simp
  obtain ⟨d',h',again,ok,frame,_,_,_,_,growth',shape,new⟩ :=
    copy_leave (c := {c with work := w})
      ⟨state.ok.nodes,state.ok.bodies,state.ok.unique,state.ok.pairs⟩ read rooms low
  cases Result.ok_injective (again.symm.trans call)
  refine ⟨d,h,call,xs,unpaid,stack,⟨⟨⟨ok,?_,?_⟩,state.kept.leave growth rfl add,
    (state.pop w).dest.leave growth rfl rfl,state.paid,fun y mem => ?_⟩,?_,?_,?_,?_,?_,?_,?_,
    run.once,?_,run.single,?_,?_⟩,by omega⟩
  · change c.bodies.entries.val.length ≤ t.bodies.val.length
    rw [bodies]
    exact state.ok.small
  · change ∀ i j, Ownership.Entry c.bodies i 0#usize j → j.val < t.bodies.val.length
    rw [bodies]
    exact state.ok.targets
  · have old := state.known y (List.mem_cons_of_mem _ mem)
    cases y <;> exact old
  · have same : Same a t := by
      rw [growth.shape]
      exact run.same
    exact same
  · intro q m hit
    rcases entries q m hit with old | ⟨rfl,rfl⟩
    · exact (run.placed q m old).later keep
    refine ⟨e,{e with term := x},es,fs,source,?_,children,last.children more,
      each.imp fun _ _ hit => ⟨older _ _ hit.1,hit.2⟩,fun i term => ?_,image.plain⟩
    · change v.val[_]? = _
      rw [add,place,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    obtain ⟨j,eq,run⟩ := image.block i term
    refine ⟨j,eq,(body_answer state.ok.bodies run).imp id fun miss => ⟨miss.2,?_⟩⟩
    intro y get none
    exact miss.1 (inner i y term get none)
  · intro f mem
    change f ∈ v.val at mem
    rw [add] at mem
    rcases List.mem_append.mp mem with old | new
    · obtain ⟨valid,es,read,short⟩ := run.nodes f old
      exact ⟨keep.reads valid,es,keep.children read,short⟩
    cases List.mem_singleton.mp new
    refine ⟨last.reads reads,fs,last.children more,?_⟩
    rw [← each.length_eq]
    obtain ⟨_,es',read',short⟩ := run.nodes e (List.mem_of_getElem? read)
    cases Option.some.inj (read'.symm.trans kids)
    exact short
  · intro r mem i inside
    change i.val < v.val.length
    change r ∈ t.rows.val at mem
    have old : r ∈ g.rows.val ∨ ∀ y ∈ r.val, ∃ x, Placed c x y := by
      rcases lists.rows with eq | ⟨u,eq,all⟩
      · exact .inl (by rwa [eq] at mem)
      rw [eq] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact .inl mem
      cases List.mem_singleton.mp mem
      exact .inr all
    rcases old with old | copies
    · exact (run.rows r old i inside).trans_le wide
    obtain ⟨_,hit⟩ := copies i inside
    exact (small run hit).trans_le wide
  · intro u mem
    change u ∈ t.links.val at mem
    have old : u ∈ g.links.val ∨ (∃ r ∈ g.links.val, u.val.length = r.val.length) ∧
        ∀ y ∈ u.val, ∃ x, Placed c x y.operand := by
      rcases lists.links with eq | ⟨z,eq,size,all⟩
      · exact .inl (by rwa [eq] at mem)
      rw [eq] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact .inl mem
      cases List.mem_singleton.mp mem
      exact .inr ⟨size,all⟩
    rcases old with old | ⟨⟨r,at_,size⟩,copies⟩
    · obtain ⟨short,all⟩ := run.chains u old
      exact ⟨short,fun l mem => (all l mem).trans_le wide⟩
    refine ⟨by rw [size]; exact (run.chains r at_).1,fun l mem => ?_⟩
    obtain ⟨_,hit⟩ := copies l mem
    exact (small run hit).trans_le wide
  · change ∀ m ∈ t.members.val, m.body.val < t.bodies.val.length
    rw [members,bodies]
    exact run.members
  · refine Backed.later (c := c) (d := d) ?_ (fun _ _ => id) run.backed.2
    rintro q (⟨m,hit⟩ | eq | eq)
    · exact ⟨m,older q m hit⟩
    · cases eq
    cases eq
    exact self
  · intro i j hit
    rcases run.homes i j hit with ⟨wait,x,get,at_⟩ | ⟨free,x,o,y,done⟩
    · refine .inl ⟨wait,x,get,?_⟩
      change t.bodies.val[j.val]? = _
      rw [bodies]
      exact at_
    exact .inr ⟨free,x,o,y,done.later keep (by change t.bodies.val[j.val]? = _; rw [bodies])⟩
  · intro k low high
    change k < t.bodies.val.length at high
    rw [bodies] at high
    exact run.onto k low high
  have count := lists.count
  have rows := growth.rows.length_le
  have links := growth.links.length_le
  have size : v.val.length = g.nodes.val.length + 1 := by rw [add]; simp
  have busy : leaves (.Leave n :: xs) = 1 + leaves xs := leaves_append [.Leave n] xs
  obtain ⟨_,_,_,_,_,_⟩ := run.fill
  rw [remaining_cons,busy] at *
  constructor <;> simp only [seats,h,members,bodies,size] at * <;> omega

/-- The step that writes the contents of one copied body. -/
private theorem Copying.close {i : graph.Instance} {w}
    (run : Copying b g c (.Close i :: xs) limit unpaid) (stack : Stack w xs)
    (room : Room a limit) (empty : Ownership.containsRows a 0#usize []) :
    ∃ d h, Copies.close {c with work := w} g text i = .ok (d,h) ∧
      Advanced b limit h d (CopyWalk.remaining b (.Close i :: xs) unpaid) := by
  have space := run.room room
  have state := run.state
  rw [remaining_cons] at space ⊢
  obtain ⟨inside,j,mapped⟩ := state.known _ List.mem_cons_self
  obtain ⟨x,o,us,vs,source,saved,opens,output,members,_,_,_,price⟩ := b.bodies i inside
  obtain ⟨fresh,_⟩ := state.dest.mapped i j mapped
  have once : i ∉ waiting xs ∧ (waiting xs).Nodup := List.nodup_cons.mp run.once
  have target : g.bodies.val[j.val]? = some (blank x) := by
    rcases run.homes i j mapped with ⟨_,y,get,place⟩ | ⟨free,_⟩
    · cases Option.some.inj (get.symm.trans source)
      exact place
    exact absurd List.mem_cons_self free
  obtain ⟨soon,inner⟩ := run.backed.1 x o us vs source saved opens output
  have blank0 : Ownership.containsRows g 0#usize [] :=
    empty.imp fun _ hit => ⟨at_old state.kept.rows hit.1,hit.2⟩
  have answers : ∀ i j, Copies.body {c with work := w} i = .ok j → i.val < g.bodies.val.length →
      j.val < g.bodies.val.length := fun i j call inside => by
    rcases body_answer state.ok.bodies call with hit | ⟨_,rfl⟩
    · exact state.ok.targets _ _ hit
    exact inside
  have valid : ∀ m ∈ x.properties.val, ∃ p, g.members.val[m.val]? = some p ∧
      ∀ i, Copies.body {c with work := w} p.body = .ok i → i.val < g.bodies.val.length := by
    intro m mem
    obtain ⟨p,read⟩ := members m mem
    have get := at_old state.kept.members read
    exact ⟨p,get,fun i call => answers _ _ call (run.members p (List.mem_of_getElem? get))⟩
  obtain ⟨h,y,call,index,closed,full,lists,sound⟩ := close_image (c := {c with work := w})
    (P := fun i => i.val < g.bodies.val.length)
    ⟨state.ok.nodes,state.ok.bodies,state.ok.unique,state.ok.pairs⟩ saved
    (at_old state.kept.bodies source) mapped target rfl (at_old state.kept.rows opens)
    (at_old state.kept.rows output) (by have := space.rows; omega) soon blank0 valid
    (by have := space.members; omega)
  have nodes : h.nodes = g.nodes := by rw [closed.shape]
  have links : h.links = g.links := by rw [closed.shape]
  have keep : Onward g c h {c with work := w} := ⟨by rw [nodes],closed.rows,by rw [links],
    closed.members,closed.bodies.ge,by rw [closed.shape],fun _ _ => id,fun _ _ => id⟩
  have settled : ∀ k l, k ∈ nested_bodies a x → Copies.body {c with work := w} k = .ok l →
      Settles a c k l := by
    intro k l mem answer
    refine (body_answer state.ok.bodies answer).imp id fun miss => ⟨miss.2,?_⟩
    intro z get none
    exact miss.1 (inner k mem z get none)
  refine ⟨_,h,call,xs,unpaid,stack,⟨⟨⟨index,?_,?_⟩,state.kept.close fresh closed,
    (state.pop w).dest.close target closed,state.paid,fun y mem => ?_⟩,?_,?_,?_,?_,?_,?_,?_,
    once.2,?_,run.single,?_,?_⟩,by omega⟩
  · change c.bodies.entries.val.length ≤ _
    rw [closed.bodies]
    exact state.ok.small
  · change ∀ i j, Ownership.Entry c.bodies i 0#usize j → j.val < _
    rw [closed.bodies]
    exact state.ok.targets
  · have old := state.known y (List.mem_cons_of_mem _ mem)
    cases y <;> exact old
  · rw [Same,closed.shape]
    exact run.same
  · exact fun n m hit => (run.placed n m hit).later keep
  · rw [nodes]
    intro e mem
    obtain ⟨valid,es,read,short⟩ := run.nodes e mem
    exact ⟨keep.reads valid,es,keep.children read,short⟩
  · rw [nodes]
    intro r mem i inside
    rcases lists r mem with old | copies
    · exact run.rows r old i inside
    obtain ⟨_,hit⟩ := copies i inside
    exact small run hit
  · rw [nodes,links]
    exact run.chains
  · rw [closed.bodies]
    intro q mem
    exact (sound q mem).elim (run.members q) id
  · refine Backed.later (c := c) (d := {c with work := w}) ?_ (fun _ _ => id) run.backed.2
    rintro q (hit | eq | eq)
    · exact hit
    · cases eq
    cases eq
  · intro k l hit
    by_cases same : k = i
    · subst same
      cases same_answer state.ok.bodies hit mapped
      refine .inr ⟨once.1,x,o,y,⟨source,saved,full.place,full.kind,full.parameters,full.parent,
        ?_,?_,?_,?_⟩⟩
      · obtain ⟨ws,at_,each⟩ := full.opens
        exact ⟨us,ws,opens,at_,each⟩
      · obtain ⟨ws,at_,each⟩ := full.output
        exact ⟨vs,ws,output,at_,each⟩
      · refine ((List.forall₂_and_left _ _).mpr ⟨fun p (mem : p ∈ x.arms.val) => mem,
          full.arms⟩).imp ?_
        rintro p q ⟨mem,shape,answer⟩
        exact ⟨by rw [shape],settled _ _ (List.mem_append_right _ (List.mem_map_of_mem mem)) answer⟩
      refine ((List.forall₂_and_left _ _).mpr ⟨fun p (mem : p ∈ x.properties.val) => mem,
        full.properties⟩).imp ?_
      rintro m k ⟨mem,p,q,read,place,owner,answer⟩
      obtain ⟨p',get⟩ := members m mem
      cases Option.some.inj ((at_old state.kept.members get).symm.trans read)
      exact ⟨_,q,get,place,owner,settled _ _ (List.mem_append_left _
        (List.mem_filterMap.mpr ⟨m,mem,by rw [get]; rfl⟩)) answer⟩
    have apart : l ≠ j := fun eq => same (run.single k i j (eq ▸ hit) mapped)
    have other := closed.others l apart
    rcases run.homes k l hit with ⟨wait,z,get,at_⟩ | ⟨free,z,p,q,done⟩
    · exact .inl ⟨(List.mem_cons.mp wait).resolve_left same,z,get,other.trans at_⟩
    exact .inr ⟨fun mem => free (List.mem_cons_of_mem _ mem),z,p,q,done.later keep other⟩
  · rw [closed.bodies]
    exact run.onto
  have rows := closed.rowCount
  have more := closed.memberCount
  have same := closed.bodies
  have busy : leaves (.Close i :: xs) = 0 + leaves xs := leaves_append [.Close i] xs
  have two : row_slots o.opens + row_slots o.output ≤ 2 := by
    unfold row_slots
    split_ifs <;> omega
  obtain ⟨_,_,_,_,_,_⟩ := run.fill
  rw [remaining_cons,busy] at *
  constructor <;> simp only [seats,nodes,links,rows,more,same] at * <;> omega

/-- The step that puts the contents of a body on the stack. -/
private theorem Copying.enter (places : Allocations) {i : graph.Instance} {w}
    (run : Copying b g c (.Body i :: xs) limit unpaid) (stack : Stack w xs)
    (room : Room a limit) :
    ∃ d h, Copies.enter {c with work := w} g text i = .ok (d,h) ∧
      Advanced b limit h d (CopyWalk.remaining b (.Body i :: xs) unpaid) := by
  have space := run.room room
  have state := run.state
  have popped := state.pop w
  have gap := remaining_cons b (.Body i) xs unpaid
  obtain ⟨inside,hit⟩ := state.known _ List.mem_cons_self
  obtain ⟨x,o,u,v,read,saved,opens,output,members,children,terms,charge,_⟩ := b.bodies i inside
  have inner : nested_bodies g x = nested_bodies a x := state.kept.nested members
  have valid : ∀ m ∈ x.properties.val, ∃ p, g.members.val[m.val]? = some p := fun m mem =>
    (members m mem).imp fun _ get => at_old state.kept.members get
  have long : xs.length + 1 + v.val.length + u.val.length +
      (nested_bodies g x).length ≤ Usize.max := by
    have old := stack_size b.cost xs
    have add := stack_size b.cost (bodyTasks i u.val v.val)
    simp only [bodyTasks,List.length_append,List.length_map,List.length_singleton] at add charge
    rw [nested_bodies,List.length_append,List.length_map]
    have fields := List.length_filterMap_le (fun m => g.members.val[m.val]?.map (·.body))
      x.properties.val
    have bound := space.stack
    rw [gap] at bound
    unfold CopyWalk.remaining at bound
    omega
  obtain ⟨d,h,js,call,step,new,subset,once,mapped⟩ :=
    enter_clones popped.ok stack saved (at_old state.kept.rows output)
      (at_old state.kept.rows opens) (at_old state.kept.bodies read) valid
      (fun j mem => b.read state.kept j (children (by rwa [inner] at mem)))
      (by have := space.bodies; rw [gap] at this; omega) long
  refine ⟨d,h,call,run.queue (ys := bodyTasks i u.val v.val) ?_ new
    (fun {_} mem => children (by rw [← inner]; exact subset.subset mem)) once
    (places.enter popped.ok popped.dest call) ?_ (by omega) ?_ ?_ ?_⟩
  · simpa only [bodyTasks,List.append_assoc,List.singleton_append] using step
  · intro t mem
    rw [bodyTasks,← List.map_append] at mem
    rcases List.mem_append.mp mem with row | done
    · obtain ⟨_,m,rfl⟩ := List.mem_map.mp row
      exact terms m
    cases List.mem_singleton.mp done
    exact ⟨inside,hit⟩
  · rw [bodyTasks,waiting_append,waiting_append,waiting_visits,waiting_visits]
    rfl
  · rw [bodyTasks,leaves_append,leaves_append,leaves_visits,leaves_visits]
    exact Nat.zero_le _
  rw [bodyTasks,← List.map_append,List.append_assoc]
  refine .queue (fun y mem => .inl ((List.mem_map.mp mem).imp fun _ hit => hit.2.symm)) ⟨?_,?_⟩
  · intro x' o' us vs source' saved' opens' output'
    cases Option.some.inj (read.symm.trans source')
    cases Option.some.inj (saved.symm.trans saved')
    cases Option.some.inj (opens.symm.trans opens')
    cases Option.some.inj (output.symm.trans output')
    refine ⟨fun n mem => .inr (List.mem_map_of_mem mem),fun k mem z get own => ?_⟩
    exact mapped k (by rw [inner]; exact mem) z (at_old state.kept.bodies get) own
  have index : d.nodes = c.nodes := (congrArg Copies.nodes step.table :)
  refine Backed.later (c := c) (d := d) ?_ step.old run.backed.2
  rintro q (⟨m,hit⟩ | eq | eq)
  · exact .inl (.inl ⟨m,by rw [Placed,index]; exact hit⟩)
  · cases eq
  cases eq

/-- The step that puts the children of an expression on the stack. -/
private theorem Copying.visit (places : Allocations) {n : graph.Node} {w}
    (run : Copying b g c (.Visit n :: xs) limit unpaid) (stack : Stack w xs)
    (room : Room a limit) :
    ∃ d h, Copies.visit {c with work := w} g n = .ok (d,h) ∧
      Advanced b limit h d (CopyWalk.remaining b (.Visit n :: xs) unpaid) := by
  have space := run.room room
  have state := run.state
  have popped := state.pop w
  have gap := remaining_cons b (.Visit n) xs unpaid
  have inside : n ∈ b.expressions := state.known _ List.mem_cons_self
  obtain ⟨e,es,source,children,block,sources,charge⟩ := b.nodes n inside
  have add := stack_size b.cost (nodeTasks n es)
  have len : (nodeTasks n es).length = es.length + 1 := by simp [nodeTasks]
  rw [len] at add
  have old := stack_size b.cost xs
  have bound := space.stack
  have bodies := space.bodies
  rw [gap] at bound bodies
  unfold CopyWalk.remaining at bound
  have read := at_old state.kept.nodes source
  have kids := state.kept.children children
  have past : ∀ {near : graph.Node → Prop} {d : Copies}, (∀ i j, Housed c i j → Housed d i j) →
      (∀ m, (∃ k, Placed c m k) → near m) → near n → Backed a text d near xs := by
    intro near d held more self
    refine Backed.later (c := c) (d := d) ?_ held run.backed.2
    rintro q (hit | eq | eq)
    · exact more q hit
    · cases eq
      exact self
    cases eq
  obtain ⟨found,get,spec⟩ := Ownership.indexed state.ok.nodes n 0#usize
  cases found with
  | some k =>
    have hit : Placed c n k := (spec k).mp rfl
    have call : Copies.visit {c with work := w} g n = .ok ({c with work := w},g) := by
      simp [Copies.visit,get]
    exact ⟨_,_,call,run.queue (ys := []) (js := []) (.same popped.ok stack) (.same popped.ok)
      (List.nil_subset _) .nil popped.dest (by simp) (by simp only [work,List.map_nil,List.sum_nil]; omega)
      rfl (Nat.zero_le _) (past (fun _ _ => id) (fun _ => id) ⟨k,hit⟩)⟩
  | none =>
    have absent : ¬∃ k, Placed c n k := by
      rintro ⟨k,hit⟩
      cases (spec k).mpr hit
    by_cases nested : ∃ i, e.term = .Block i
    · obtain ⟨i,term⟩ := nested
      obtain ⟨x,body⟩ := b.read state.kept i (block i term)
      obtain ⟨d,h,call,_⟩ := copy_visit popped.ok stack read kids (by omega)
        (fun i eq => ⟨b.read state.kept i (block i eq),by omega,by omega⟩)
      obtain ⟨js,step,new,sub,housed⟩ :=
        block_clone popped.ok call read absent term body stack (by omega) (by omega)
      have zero : es = [] := by
        rw [term,Ownership.children] at children
        exact (Option.some.inj children).symm
      subst zero
      have index : d.nodes = c.nodes := (congrArg Copies.nodes step.table :)
      refine ⟨d,h,call,run.queue (ys := [.Leave n]) step new ?_
        ((List.nodup_singleton _).sublist sub) (places.visit popped.ok popped.dest call) ?_ ?_
        rfl (by simp [leaves]) ⟨?_,?_⟩⟩
      · intro j m
        cases List.mem_singleton.mp (sub.subset m)
        exact block _ term
      · intro y m
        cases List.mem_singleton.mp m
        exact inside
      · change work b.cost [.Leave n] ≤ _ at charge
        omega
      · intro e' es' source' children'
        cases Option.some.inj (source.symm.trans source')
        cases Option.some.inj (children.symm.trans children')
        refine ⟨by simp,fun k y eq at_ own => ?_⟩
        cases term.symm.trans eq
        cases Option.some.inj ((at_old state.kept.bodies at_).symm.trans body)
        exact housed own
      refine past step.old (fun m hit => .inl (hit.imp fun k at_ => ?_)) (.inr (.inr rfl))
      rw [Placed,index]
      exact at_
    have ordinary : ∀ i, e.term ≠ .Block i := fun i h => nested ⟨i,h⟩
    obtain ⟨z,call,tasks⟩ := source_copy_children (c := {c with work := w}) get read ordinary kids
      stack (by omega)
    have ready : CopyState g {c with work := z} := ⟨⟨popped.ok.nodes,popped.ok.bodies,
      popped.ok.unique,popped.ok.pairs⟩,popped.ok.small,popped.ok.targets⟩
    have step : Enqueued g {c with work := w} g {c with work := z} (nodeTasks n es ++ xs) [] := by
      refine ⟨ready,rfl,rfl,List.prefix_refl _,rfl,?_,fun _ _ h => h,by simp⟩
      simpa only [nodeTasks,List.append_assoc,List.singleton_append,List.reverse_nil,List.map_nil,
        List.nil_append] using tasks
    have same := Cloned.same popped.ok
    refine ⟨_,g,call,run.queue (ys := nodeTasks n es) (js := []) step
      ⟨same.entries,same.single,same.onto⟩ (List.nil_subset _) .nil
      (places.visit popped.ok popped.dest call) ?_ (by omega) ?_ ?_ ?_⟩
    · intro x m
      rcases List.mem_append.mp m with child | leave
      · obtain ⟨y,mem,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp child)
        exact sources y mem
      cases List.mem_singleton.mp leave
      exact inside
    · rw [nodeTasks,waiting_append,← List.map_reverse]
      have : (es.reverse.map fun a => materialization.copy.Task.Visit a.1) =
          (es.reverse.map Prod.fst).map materialization.copy.Task.Visit := by simp
      rw [this,waiting_visits]
      rfl
    · rw [nodeTasks,leaves_append,← List.map_reverse]
      have : (es.reverse.map fun a => materialization.copy.Task.Visit a.1) =
          (es.reverse.map Prod.fst).map materialization.copy.Task.Visit := by simp
      rw [this,leaves_visits]
      simp [leaves]
    rw [nodeTasks,List.append_assoc]
    refine .queue (fun y mem => .inl ?_) ⟨?_,?_⟩
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
      exact ⟨_,rfl⟩
    · intro e' es' source' children'
      cases Option.some.inj (source.symm.trans source')
      cases Option.some.inj (children.symm.trans children')
      refine ⟨fun y mem => .inr (List.mem_reverse.mpr (List.mem_map.mpr ⟨y,mem,rfl⟩)),
        fun k _ eq => absurd eq (ordinary k)⟩
    exact past (fun _ _ => id) (fun m hit => .inl (.inl hit)) (.inr (.inr rfl))

/-- The copier returns, and its result describes the whole copy. -/
private theorem drained (places : Allocations) (empty : Ownership.containsRows a 0#usize [])
    (room : Room a limit) (run : Copying b g c xs limit unpaid) (stack : Stack c.work xs) :
    ∃ h d left, Copies.of_loop1 g text c = .ok (h,d.bodies,d.nodes,d.pairs,d.work) ∧
      Copying b h d [] limit left := by
  generalize count : CopyWalk.remaining b xs unpaid = due
  induction due using Nat.strongRecOn generalizing g c xs unpaid with
  | ind due ih =>
    rw [Copies.of_loop1]
    cases xs with
    | nil =>
      exact ⟨g,c,unpaid,by simp only [Stack.nil stack,bind_ok,uncurry_apply_pair],run⟩
    | cons x xs =>
      obtain ⟨w,pop,tail⟩ := Stack.pop stack
      have again (d : Copies) (h : graph.Graph)
          (step : Advanced b limit h d (CopyWalk.remaining b (x :: xs) unpaid)) :
          ∃ t, ∃ z : Copies, ∃ left, Copies.of_loop1 h text d =
            .ok (t,z.bodies,z.nodes,z.pairs,z.work) ∧ Copying b t z [] limit left := by
        obtain ⟨ys,left,work,next,less⟩ := step
        rw [count] at less
        exact ih _ less next work rfl
      rw [pop,bind_ok]
      cases x with
      | Body i =>
        obtain ⟨d,h,call,step⟩ := run.enter places tail room
        simp only [uncurry_apply_pair,call,bind_ok]
        exact again d h step
      | Close i =>
        obtain ⟨d,h,call,step⟩ := run.close tail room empty
        simp only [uncurry_apply_pair,call,bind_ok]
        exact again d h step
      | Visit n =>
        obtain ⟨d,h,call,step⟩ := run.visit places tail room
        simp only [uncurry_apply_pair,call,bind_ok]
        exact again d h step
      | Leave n =>
        obtain ⟨d,h,call,step⟩ := run.leave tail room empty
        simp only [uncurry_apply_pair,call,bind_ok]
        exact again d h step

/-- Copying one body of a program with valid handles returns, and every copied expression
and body is described next to its source. -/
theorem copy_run (places : Allocations) (b : Budget a text) {roots : Slice graph.Instance}
    {i : graph.Instance} (one : roots.val = [i]) (inside : i ∈ b.domain) (access : GraphAccess a)
    (empty : Ownership.containsRows a 0#usize []) (room : Room a limit) (some : 0 < limit)
    (price : reserve b.cost b.domain ≤ limit) :
    ∃ d h left, Copies.of a text roots = .ok (d,h) ∧ Copying b h d [] limit left := by
  obtain ⟨x,read⟩ := b.read (.start a) i inside
  obtain ⟨c,d,h,js,make,loop,_,bare,vacant,step,added,rfl⟩ :=
    start_clones one read (by have := room.bodies; omega)
  have sub : [i] ⊆ b.domain := List.cons_subset.mpr ⟨inside,List.nil_subset _⟩
  have all : Covered c b.domain b.domain := fun _ m => .inl m
  obtain ⟨left,paid,_,eq⟩ := transfer b.cost all step sub (List.nodup_singleton i)
  have index : d.nodes = c.nodes := (congrArg Copies.nodes step.table :)
  have shape := step.frame
  have nodes : h.nodes = a.nodes := by rw [shape]
  have rows : h.rows = a.rows := by rw [shape]
  have links : h.links = a.links := by rw [shape]
  have members : h.members = a.members := by rw [shape]
  have keep : Onward a c h d :=
    ⟨by rw [nodes],by rw [rows],by rw [links],by rw [members],step.prefixBefore.length_le,
      by rw [shape],fun n m hit => absurd hit (bare n m),step.old⟩
  have state : State b h d [.Body i] left := by
    refine ⟨step.ok,(Retained.start a).enqueued step,places.roots make loop,paid,?_⟩
    intro y mem
    cases List.mem_singleton.mp mem
    exact ⟨inside,(step.fresh i (List.mem_singleton_self _)).2⟩
  have fresh : ∀ k j, Housed d k j → k = i ∧ a.bodies.val.length ≤ j.val ∧
      ∃ x, a.bodies.val[k.val]? = Option.some x ∧ h.bodies.val[j.val]? = Option.some (blank x) := by
    intro k j hit
    rcases added.entries k j hit with old | ⟨mem,rest⟩
    · exact absurd old (vacant k j)
    exact ⟨List.mem_singleton.mp mem,rest⟩
  have start : Copying b h d [.Body i] limit left := by
    refine ⟨state,?_,?_,?_,?_,?_,?_,⟨trivial,trivial⟩,List.nodup_singleton i,?_,?_,added.onto,?_⟩
    · rw [Same,shape]
      exact ⟨rfl,rfl,rfl,rfl⟩
    · intro n m hit
      rw [Placed,index] at hit
      exact absurd hit (bare n m)
    · rw [nodes]
      intro e mem
      obtain ⟨es,read,short⟩ := access.safe.terms e mem
      exact ⟨keep.reads (access.edges.termsAt e mem),es,keep.children read,short⟩
    · rw [nodes,rows]
      exact access.edges.rows
    · rw [nodes,links]
      exact fun v mem => ⟨access.edges.room.links v mem,access.edges.chains v mem⟩
    · rw [members]
      exact fun m mem => (access.edges.members m mem).trans_le keep.bodies
    · intro k j hit
      obtain ⟨rfl,_,x,source,place⟩ := fresh k j hit
      exact .inl ⟨List.mem_singleton_self _,x,source,place⟩
    · intro k l j one two
      exact (fresh k j one).1.trans (fresh l j two).1.symm
    have size := step.size
    have less : CopyWalk.remaining b [.Body i] left + 1 = reserve b.cost b.domain := eq
    have idle : leaves [.Body i] = 0 := rfl
    rw [List.length_singleton] at size
    constructor <;> simp only [seats,nodes,rows,links,members,size,idle] <;> omega
  obtain ⟨t,z,left,finish,done⟩ := drained places empty room start step.pending
  refine ⟨z,t,left,?_,done⟩
  simp only [Copies.of,make,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,loop,
    uncurry_apply_pair,finish]

end RustM4.Configured.SourceEntering
