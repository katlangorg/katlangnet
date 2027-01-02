import Proofs.M4.SourceFinalSurveyQueries
import Proofs.M4.RewritePlacement

/-! Follow expression addresses and detected forms through the ordered
rewrite. The only new plain dot with a receiver is a copy made while
remapping children. Its receiver already has an output at that point. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas.Std katlang_kernel RustM2 Access.Root
open SourceScheduledRewriting (Chained Holds place_edit)
open Access.Placement.Pass (Output uncurryPair)

private abbrev Nodes := List graph.Expression

private structure Places (a : Analysis) (ns : Nodes) (m : overlay.Map) : Prop where
  length : m.places.val.length = ns.length
  target : ∀ p ∈ m.places.val, p.rewritten.val < ns.length
  origin : ∀ p ∈ m.places.val, ∀ n, p.origin = .Written n → n.val < a.program.nodes.val.length
  dots : Chained ns

private structure Step (ns : Nodes) (m : overlay.Map) (xs : Nodes) (u : overlay.Map) : Prop where
  nodes : ns <+: xs
  holds : Holds m u
  placed : ∀ a, Places a ns m → Places a xs u

variable {ns xs ys : Nodes} {m u v : overlay.Map} {a : Analysis} {n i : graph.Node}
  {g h : graph.Graph} {p q : overlay.Place} {e : graph.Expression}

private theorem Step.refl (ns m) : Step ns m ns m := ⟨List.prefix_rfl,.refl _,fun _ => id⟩

private theorem Step.trans (one : Step ns m xs u) (two : Step xs u ys v) : Step ns m ys v :=
  ⟨one.nodes.trans two.nodes,one.holds.trans two.holds,fun a => (two.placed a) ∘ (one.placed a)⟩

private theorem Step.low (one : Step ns m xs u) (low : n.val < ns.length) :
    n.val < xs.length := low.trans_le one.nodes.length_le

private theorem at_place (call : overlay.Map.at m n = .ok p) : p ∈ m.places.val := by
  simp only [overlay.Map.at,deref_val,fetch,bind_ok] at call
  cases h : m.places.val[n.val]? with
  | none => simp [h] at call
  | some _ =>
    rw [h] at call
    cases Result.ok_injective call
    exact List.mem_of_getElem? h

private theorem set_place (hit : m.places.val[n.val]? = some p)
    (origin : q.origin = p.origin) (detected : q.detected = p.detected)
    (low : ∀ a, Places a ns m → q.rewritten.val < ns.length) :
    Step ns m ns {m with places := RustM3.write m.places n q} := by
  refine ⟨List.prefix_rfl,Holds.set (RustM3.write_val _ _ _) hit origin detected,fun a old =>
    ⟨by simp [RustM3.write_val,old.length],?_,?_,old.dots⟩⟩
  · exact SourceChoosing.written_all (v := m.places) old.target (low a old)
  · refine SourceChoosing.written_all (v := m.places) old.origin ?_
    rw [origin]
    exact old.origin p (List.mem_of_getElem? hit)

private theorem nothing (m : overlay.Map) (n : graph.Node) :
    (⟨m.places.slice.set_opt n none⟩ : alloc.vec.Vec overlay.Place) = m.places := by
  apply congrArg alloc.vec.Vec.mk
  apply Slice.ext
  rw [Slice.set_opt_val_eq,SourceLocating.unset]

private theorem stamp (ns) {r f} (run : overlay.Map.stamp m n r f = .ok u) :
    Step ns m ns u := by
  simp only [overlay.Map.stamp,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,place_edit] at run
  cases hit : m.places.val[n.val]? with
  | none =>
    rw [hit] at run
    cases Result.ok_injective run
    rw [nothing]
    exact .refl _ _
  | some p =>
    rw [hit] at run
    cases Result.ok_injective run
    exact set_place (q := {p with route := r, fallback := f}) hit rfl rfl
      (fun _ z => z.target p (List.mem_of_getElem? hit))

private theorem confirm (ns) (run : overlay.Map.confirm m n = .ok u) : Step ns m ns u := by
  simp only [overlay.Map.confirm,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,place_edit] at run
  cases hit : m.places.val[n.val]? with
  | none =>
    rw [hit] at run
    cases Result.ok_injective run
    rw [nothing]
    exact .refl _ _
  | some p =>
    rw [hit] at run
    cases Result.ok_injective run
    exact set_place (q := {p with confirmed := true}) hit rfl rfl
      (fun _ z => z.target p (List.mem_of_getElem? hit))

private theorem replace (run : overlay.Map.replace m n i = .ok u) :
    Holds m u ∧ ∀ ns : Nodes, i.val < ns.length → Step ns m ns u := by
  simp only [overlay.Map.replace,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,place_edit] at run
  cases hit : m.places.val[n.val]? with
  | none => simp [hit] at run
  | some p =>
    rw [hit] at run
    cases Result.ok_injective run
    refine ⟨Holds.set (p := {p with rewritten := i}) (RustM3.write_val _ _ _) hit rfl rfl,?_⟩
    intro ns low
    exact set_place (q := {p with rewritten := i}) hit rfl rfl (fun _ _ => low)

private def Earlier (ns : Nodes) (term : graph.Term) : Prop :=
  ∀ r w z f, term = .Dot r w z none f → r.val < ns.length

private theorem appended_dot (old : Chained ns) (prior : Earlier ns e.term) :
    Chained (ns ++ [e]) := by
  obtain ⟨rank,down⟩ := old
  let height := match e.term with
    | .Dot r _ _ _ _ => rank r.val + 1
    | _ => 0
  refine ⟨fun i => if i = ns.length then height else rank i,?_⟩
  intro j x r w z f read dot
  by_cases low : j < ns.length
  · rw [List.getElem?_append_left low] at read
    obtain ⟨inside,smaller⟩ := down j x r w z f read dot
    simp only [ite_eq_right inside.ne,ite_eq_right low.ne]
    exact ⟨by simp; omega,smaller⟩
  have eq : j = ns.length := by
    have := (List.getElem?_eq_some_iff.mp read).1
    simp at this
    omega
  subst j
  simp at read
  subst x
  have inside := prior _ _ _ _ dot
  simp [inside.ne,height,dot,inside.le]

private theorem associate {origin} (more : xs = ns ++ [e]) (addr : n.val = ns.length)
    (dot : ∀ a, Places a ns m → Earlier ns e.term)
    (source : ∀ a, Places a ns m → ∀ i, origin = .Written i → i.val < a.program.nodes.val.length)
    (run : overlay.Map.associate m n origin = .ok u) :
    Step ns m xs u ∧ n.val < xs.length := by
  unfold overlay.Map.associate at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨ps,push,run⟩ := returned run
  have added := appended push
  cases Result.ok_injective run
  subst xs
  refine ⟨⟨List.prefix_append ..,?_,fun a old => ⟨?_,?_,?_,appended_dot old.dots (dot a old)⟩⟩,by simp [addr]⟩
  · intro j p hit
    refine ⟨p,?_,rfl,rfl⟩
    change ps.val[j]? = some p
    rw [added,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1,hit]
  · change ps.val.length = _
    simp [added,old.length]
  · intro p hit
    change p ∈ ps.val at hit
    rw [added] at hit
    rcases List.mem_append.mp hit with prev | here
    · exact (old.target p prev).trans_le (List.prefix_append ..).length_le
    · rw [List.mem_singleton.mp here]; simp [addr]
  · intro p hit
    change p ∈ ps.val at hit
    rw [added] at hit
    rcases List.mem_append.mp hit with prev | here
    · exact old.origin p prev
    · rw [List.mem_singleton.mp here]; exact source a old

private theorem copied {term} (dot : ∀ a, Places a g.nodes.val m → Earlier g.nodes.val term)
    (call : overlay.Map.from m g n term = .ok (i,u,h)) :
    Step g.nodes.val m h.nodes.val u ∧ i.val < h.nodes.val.length := by
  unfold overlay.Map.from at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨_,read,call⟩ := returned call
  obtain ⟨_,record,call⟩ := returned call
  obtain ⟨_,update,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨one,low⟩ := associate (appended push) rfl dot
    (fun _ z => z.origin _ (at_place read)) record
  exact ⟨one.trans (stamp _ update),low⟩

private theorem new_node {term site origin}
    (dot : Earlier g.nodes.val term) (no : ∀ j, origin ≠ overlay.Origin.Written j)
    (node : graph.Graph.expression g term site = .ok (i,h))
    (mark : overlay.Map.associate m i origin = .ok u) :
    Step g.nodes.val m h.nodes.val u ∧ i.val < h.nodes.val.length := by
  unfold graph.Graph.expression at node
  obtain ⟨_,push,node⟩ := returned node
  cases Result.ok_injective node
  exact associate (appended push) rfl (fun _ _ => dot) (fun _ _ j eq => (no j eq).elim) mark

private theorem spread_at {marker} (call : overlay.Map.spread m g n marker = .ok (i,u,h)) :
    Step g.nodes.val m h.nodes.val u ∧ i.val < h.nodes.val.length := by
  unfold overlay.Map.spread at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,node,call⟩ := returned call
  obtain ⟨_,mark,call⟩ := returned call
  cases Result.ok_injective call
  exact new_node (by intro _ _ _ _ eq; cases eq) (by intro _ eq; cases eq) node mark

private theorem invoked {args} (call : rewrite.invoke g m n args = .ok (i,h,u)) :
    Step g.nodes.val m h.nodes.val u ∧ i.val < h.nodes.val.length := by
  unfold rewrite.invoke at call
  obtain ⟨x,_,call⟩ := returned call
  obtain ⟨term,kind,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,copy,call⟩ := returned call
  cases Result.ok_injective call
  apply copied _ copy
  intro _ _ r w z f eq
  cases atX : x.term <;> rw [atX] at kind <;> cases Result.ok_injective kind <;> cases eq

private theorem output {j} (call : overlay.Map.output m n = .ok j) (ok : Places a ns m) :
    j.val < ns.length := by
  unfold overlay.Map.output at call
  obtain ⟨_,read,call⟩ := returned call
  cases Result.ok_injective call
  exact ok.target _ (at_place read)

variable {α β : Type}

private abbrev Quiet (g : graph.Graph) [Output α] (call : Result α) :=
  Returns (fun p => (Output.arena p).nodes = g.nodes) call

private theorem quiet_skip [Output β] {r : Result α} {k : α → Result β}
    (tail : ∀ a, Quiet g (k a)) : Quiet g (Aeneas.Std.bind r k) := by
  intro p run
  obtain ⟨a,_,step⟩ := returned run
  exact tail a _ step

private theorem quiet_on [Output α] [Output β] {r : Result α} {k : α → Result β}
    (first : Quiet g r) (tail : ∀ a, Quiet (Output.arena a) (k a)) :
    Quiet g (Aeneas.Std.bind r k) := by
  intro p run
  obtain ⟨a,run,step⟩ := returned run
  exact (tail a _ step).trans (first _ run)

private theorem quiet_edit [Output β] {id}
    {k : graph.Algorithm × (graph.Algorithm → graph.Graph) → Result β}
    (tail : ∀ b, Quiet g (k (b,Lowering.put g id))) :
    Quiet g (Aeneas.Std.bind (graph.Graph.edit g id) k) := by
  intro p run
  obtain ⟨⟨b,back⟩,call,step⟩ := returned run
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  exact tail b _ step

private theorem quiet_end [Output α] {p : α} (same : (Output.arena p).nodes = g.nodes) :
    Quiet g (.ok p) := by
  intro q call
  cases Result.ok_injective call
  exact same

local macro "quiet_step" : tactic => `(tactic| first
  | (apply quiet_end; first | rfl | apply_assumption)
  | (apply quiet_edit; intro)
  | (apply quiet_on; rotate_left; port_arg)
  | (apply quiet_skip; port_arg)
  | simp only [uncurryPair]
  | split)

private theorem rows (g r) : Quiet g (graph.Graph.bundle g r) := by
  unfold graph.Graph.bundle
  repeat' quiet_step

private theorem bundle (m g r) : Quiet g (overlay.Map.bundle m g r) := by
  unfold overlay.Map.bundle
  repeat' first | apply rows | quiet_step

private theorem comparison (m g t) : Quiet g (overlay.Map.comparison m g t) := by
  unfold overlay.Map.comparison
  repeat' quiet_step

private theorem publish (m g id) : Quiet g (overlay.Map.publish m g id) := by
  unfold overlay.Map.publish
  repeat' first | apply bundle | quiet_step

private theorem putNode (g container n) : Quiet g (rewrite.put g container n) := by
  unfold rewrite.put
  repeat' quiet_step

private theorem install (self g c i m) : Quiet g (rewrite.Rewrites.install self g c i m) := by
  unfold rewrite.Rewrites.install
  repeat' quiet_step

private theorem alias_body (g m f c i) : Quiet g (rewrite.alias g m f c i) := by
  unfold rewrite.alias
  repeat' quiet_step

private theorem children (call : overlay.Map.children m g n = .ok (i,u,h)) :
    Step g.nodes.val m h.nodes.val u ∧ ∀ a, Places a g.nodes.val m → i.val < h.nodes.val.length := by
  unfold overlay.Map.children at call
  obtain ⟨x,read,call⟩ := returned call
  have low := (List.getElem?_eq_some_iff.mp ((Admit.expr_iff ..).mp read)).1
  cases kind : x.term <;> rw [kind] at call
  case Grace =>
    obtain ⟨_,get,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨.refl _ _,fun _ z => output get z⟩
  case Dot r w z args f =>
    obtain ⟨⟨k,slots⟩,row,call⟩ := returned call
    obtain ⟨j,out,call⟩ := returned call
    obtain ⟨l,_,call⟩ := returned call
    have same : k.nodes = g.nodes := by
      cases args with
      | none => cases Result.ok_injective row; rfl
      | some _ =>
        obtain ⟨⟨_,_⟩,run,row⟩ := returned row
        cases Result.ok_injective row
        exact bundle _ _ _ _ run
    have prior : ∀ a, Places a k.nodes.val m → Earlier k.nodes.val
        (.Dot j w z slots l) := by
      intro _ placed _ _ _ _ eq
      cases eq
      exact output out placed
    obtain ⟨step,bound⟩ := copied prior call
    exact ⟨same ▸ step,fun _ _ => bound⟩

  case Call | Select =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,k⟩,row,call⟩ := returned call
    have same : k.nodes = g.nodes := bundle _ _ _ _ row
    obtain ⟨step,bound⟩ := copied (by intro _ _ _ _ _ _ eq; cases eq) call
    exact ⟨same ▸ step,fun _ _ => bound⟩
  case Capture | List =>
    obtain ⟨⟨_,k⟩,row,call⟩ := returned call
    have same : k.nodes = g.nodes := bundle _ _ _ _ row
    obtain ⟨step,bound⟩ := copied (by intro _ _ _ _ _ _ eq; cases eq) call
    exact ⟨same ▸ step,fun _ _ => bound⟩
  case Comparison =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,k⟩,row,call⟩ := returned call
    have same : k.nodes = g.nodes := comparison _ _ _ _ row
    obtain ⟨step,bound⟩ := copied (by intro _ _ _ _ _ _ eq; cases eq) call
    exact ⟨same ▸ step,fun _ _ => bound⟩
  case Binary =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨step,bound⟩ := copied (by intro _ _ _ _ _ _ eq; cases eq) call
    exact ⟨step,fun _ _ => bound⟩
  case Spread | Unary =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨step,bound⟩ := copied (by intro _ _ _ _ _ _ eq; cases eq) call
    exact ⟨step,fun _ _ => bound⟩
  all_goals cases Result.ok_injective call; exact ⟨.refl _ _,fun _ _ => low⟩

private class Ending (α : Type) where
  map : α → overlay.Map

private instance : Ending overlay.Map := ⟨id⟩
private instance {β : Type} : Ending (overlay.Map × β) := ⟨Prod.fst⟩
private instance (priority := low) {α β : Type} [Ending β] : Ending (α × β) :=
  ⟨fun p => Ending.map p.2⟩

private abbrev Flow (g : graph.Graph) (m : overlay.Map) [Output α] [Ending α] (call : Result α) :=
  Returns (fun p => Step g.nodes.val m (Output.arena p).nodes.val (Ending.map p)) call

private theorem flow_skip [Output β] [Ending β] {r : Result α} {k : α → Result β}
    (tail : ∀ a, Flow g m (k a)) : Flow g m (Aeneas.Std.bind r k) := by
  intro p run
  obtain ⟨a,_,step⟩ := returned run
  exact tail a _ step

private theorem flow_quiet [Output α] [Output β] [Ending β] {r : Result α} {k : α → Result β}
    (first : Quiet g r) (tail : ∀ a, Flow (Output.arena a) m (k a)) :
    Flow g m (Aeneas.Std.bind r k) := by
  intro p run
  obtain ⟨a,run,step⟩ := returned run
  rw [← first _ run]
  exact tail a _ step

private theorem flow_on [Output α] [Output β] [Ending α] [Ending β] {r : Result α} {k : α → Result β}
    (first : Flow g m r) (tail : ∀ a, Flow (Output.arena a) (Ending.map a) (k a)) :
    Flow g m (Aeneas.Std.bind r k) := by
  intro p run
  obtain ⟨a,run,step⟩ := returned run
  exact (first _ run).trans (tail a _ step)

private theorem flow_end [Output α] [Ending α] {p : α}
    (same : Step g.nodes.val m (Output.arena p).nodes.val (Ending.map p)) :
    Flow g m (.ok p) := by
  intro q call
  cases Result.ok_injective call
  exact same

local macro "flow_step" : tactic => `(tactic| first
  | (apply flow_end; exact .refl _ _)
  | (apply flow_on; rotate_left; port_arg)
  | (apply flow_quiet; rotate_left; port_arg)
  | (apply flow_skip; port_arg)
  | simp only [uncurryPair]
  | split)

private theorem generated (g m term origin) (dot : Earlier g.nodes.val term)
    (no : ∀ j, origin ≠ overlay.Origin.Written j) :
    Flow g m (rewrite.generated g m term origin) := by
  intro x call
  unfold rewrite.generated at call
  obtain ⟨⟨_,_⟩,node,call⟩ := returned call
  obtain ⟨_,mark,call⟩ := returned call
  cases Result.ok_injective call
  exact (new_node dot no node mark).1

set_option maxHeartbeats 1200000 in
private theorem emit : ∀ self arena map kind own parent,
    Flow arena map (rewrite.Builder.emit self arena map kind own parent) := by
  intro self arena map kind own parent
  unfold rewrite.Builder.emit
  repeat' first | (apply generated <;> simp [Earlier]) | apply putNode | apply rows | flow_step

set_option maxHeartbeats 680000 in
private theorem grouped : ∀ arena map items list,
    Flow arena map (rewrite.group arena map items list) := by
  intro arena map items list
  unfold rewrite.group
  repeat' first | (apply generated <;> simp [Earlier]) | flow_step

set_option maxHeartbeats 1200000 in
private theorem builderLoop (patterns «until») : ∀ self arena map,
    Flow arena map (rewrite.Builder.part_loop self arena map patterns «until») := by
  apply rewrite.Builder.part_loop.fixpoint_induct patterns «until»
    (motive := fun loop => ∀ self arena map, Flow arena map (loop self arena map))
  · frame_admissible
  · intro loop ih self arena map
    dsimp only
    repeat' first | apply ih | apply emit | apply grouped | apply putNode | flow_step

private theorem part : ∀ self arena map patterns «from» «until»,
    Flow arena map (rewrite.Builder.part self arena map patterns «from» «until») := by
  intro self arena map patterns «from» «until»
  unfold rewrite.Builder.part
  repeat' first | apply rows | apply builderLoop | flow_step

private theorem build : ∀ self arena map patterns,
    Flow arena map (rewrite.Builder.build self arena map patterns) := by
  intro self arena map patterns
  unfold rewrite.Builder.build
  repeat' first | apply part | flow_step

private theorem suffix : ∀ self arena map b patterns t,
    Flow arena map (rewrite.Rewrites.suffix self arena map b patterns t) := by
  intro self arena map b patterns t
  unfold rewrite.Rewrites.suffix
  repeat' first | apply part | flow_step

private theorem composedLoop (first tail) : ∀ arena j,
    Quiet arena (rewrite.Rewrites.composed_loop arena first tail j) := by
  apply rewrite.Rewrites.composed_loop.fixpoint_induct first tail
    (motive := fun loop => ∀ arena j, Quiet arena (loop arena j))
  · frame_admissible
  · intro loop ih arena j
    dsimp only
    repeat' first | apply ih | apply putNode | quiet_step

private theorem composed : ∀ self arena map b patterns t,
    Flow arena map (rewrite.Rewrites.composed self arena map b patterns t) := by
  intro self arena map b patterns t
  unfold rewrite.Rewrites.composed
  repeat' first | apply part | apply suffix | apply composedLoop | flow_step

set_option maxHeartbeats 680000 in
private theorem share : ∀ self arena map builder choices owner d,
    Flow arena map (rewrite.Rewrites.share self arena map builder choices owner d) := by
  intro self arena map builder choices owner d
  unfold rewrite.Rewrites.share
  repeat' first | apply build | apply composed | flow_step

set_option maxHeartbeats 680000 in
private theorem demanded : ∀ self arena map scopes choices «at» meter,
    Flow arena map (rewrite.Rewrites.demanded self arena map scopes choices «at» meter) := by
  intro self arena map scopes choices «at» meter
  unfold rewrite.Rewrites.demanded
  repeat' first | apply share | flow_step

private abbrev Points (g : graph.Graph) (m : overlay.Map) (n : graph.Node) [Output β] [Ending β]
    (call : Result (graph.Node × β)) :=
  Returns (fun p => Step g.nodes.val m (Output.arena p.2).nodes.val (Ending.map p.2) ∧
    (p.1 = n ∨ p.1.val < (Output.arena p.2).nodes.val.length)) call

private theorem point_skip [Output β] [Ending β] {r : Result α} {k : α → Result (graph.Node × β)}
    (tail : ∀ a, Points g m n (k a)) : Points g m n (Aeneas.Std.bind r k) := by
  intro p run
  obtain ⟨a,_,step⟩ := returned run
  exact tail a _ step

private theorem point_on [Output α] [Ending α] [Output β] [Ending β] {r : Result α}
    {k : α → Result (graph.Node × β)} (first : Flow g m r)
    (tail : ∀ a, Points (Output.arena a) (Ending.map a) n (k a)) :
    Points g m n (Aeneas.Std.bind r k) := by
  intro p run
  obtain ⟨a,run,step⟩ := returned run
  obtain ⟨more,addr⟩ := tail a _ step
  exact ⟨(first _ run).trans more,addr⟩

private theorem point_rows [Output β] [Ending β] {items}
    {k : graph.Rows × graph.Graph → Result (graph.Node × β)}
    (tail : ∀ r h, Points h m n (k (r,h))) :
    Points g m n (Aeneas.Std.bind (graph.Graph.bundle g items) k) := by
  intro p run
  obtain ⟨⟨r,h⟩,call,step⟩ := returned run
  have same : h.nodes = g.nodes := rows _ _ _ call
  obtain ⟨more,addr⟩ := tail r h _ step
  exact ⟨same ▸ more,addr⟩

private theorem point_invoke [Output β] [Ending β] {args}
    {k : graph.Node × graph.Graph × overlay.Map → Result (graph.Node × β)}
    (tail : ∀ (j : graph.Node) (h : graph.Graph) u, j.val < h.nodes.val.length → Points h u n (k (j,h,u))) :
    Points g m n (Aeneas.Std.bind (rewrite.invoke g m i args) k) := by
  intro p run
  obtain ⟨⟨j,h,u⟩,call,step⟩ := returned run
  obtain ⟨first,low⟩ := invoked call
  obtain ⟨more,addr⟩ := tail j h u low _ step
  exact ⟨first.trans more,addr⟩

private theorem point_copy [Output β] [Ending β] {callee args}
    {k : graph.Node × overlay.Map × graph.Graph → Result (graph.Node × β)}
    (tail : ∀ (j : graph.Node) u (h : graph.Graph), j.val < h.nodes.val.length → Points h u n (k (j,u,h))) :
    Points g m n (Aeneas.Std.bind (overlay.Map.from m g i (.Call callee args)) k) := by
  intro p run
  obtain ⟨⟨j,u,h⟩,call,step⟩ := returned run
  obtain ⟨first,low⟩ := copied (by intro _ _ _ _ _ _ eq; cases eq) call
  obtain ⟨more,addr⟩ := tail j u h low _ step
  exact ⟨first.trans more,addr⟩

private theorem point_end [Output β] [Ending β] {p : graph.Node × β}
    (same : Step g.nodes.val m (Output.arena p.2).nodes.val (Ending.map p.2))
    (low : p.1 = n ∨ p.1.val < (Output.arena p.2).nodes.val.length) :
    Points g m n (.ok p) := by
  intro q call
  cases Result.ok_injective call
  exact ⟨same,low⟩

private theorem spread (m g i j) : Flow g m (overlay.Map.spread m g i j) := by
  rintro ⟨_,_,_⟩ call
  exact (spread_at call).1

local macro "point_step" : tactic => `(tactic| first
  | (apply point_end; exact .refl _ _; first | exact .inl rfl | exact .inr (by assumption))
  | (apply point_invoke; intro; intro; intro; intro)
  | (apply point_copy; intro; intro; intro; intro)
  | (apply point_rows; intro; intro)
  | (apply point_on; rotate_left; port_arg)
  | (apply point_skip; port_arg)
  | simp only [uncurryPair]
  | split)

set_option maxHeartbeats 3200000 in
private theorem receiver (g m choices n out) :
    Points g m out (rewrite.Rewrites.lifted_receiver g m choices n out) := by
  unfold rewrite.Rewrites.lifted_receiver
  repeat' first | apply spread | point_step

set_option maxHeartbeats 1300000 in
private theorem forward (self g m scopes choices owner n meter) :
    Points g m n (rewrite.forward.Rewrites.forward self g m scopes choices (owner,n) meter) := by
  unfold rewrite.forward.Rewrites.forward
  dsimp only
  apply point_skip
  intro usage
  split
  · apply point_end; exact .refl _ _; exact .inl rfl
  apply point_skip
  intro closed p run
  obtain ⟨⟨j,lone⟩,check,run⟩ := returned run
  have same : n = j := by
    split at check
    swap
    · exact (Prod.mk.inj (Result.ok_injective check)).1
    obtain ⟨_,_,check⟩ := returned check
    split at check
    swap
    · exact (Prod.mk.inj (Result.ok_injective check)).1
    obtain ⟨_,_,check⟩ := returned check
    obtain ⟨opt,_,check⟩ := returned check
    cases opt with
    | none => exact (Prod.mk.inj (Result.ok_injective check)).1
    | some row =>
      obtain ⟨_,_,check⟩ := returned check
      exact (Prod.mk.inj (Result.ok_injective check)).1
  subst j
  refine (show Points g m n _ from ?_) p run
  simp only [uncurryPair]
  repeat' first | apply build | point_step

private theorem insert {self id d args result}
    (call : rewrite.Rewrites.insert_call self g m id d n args = .ok (i,result,h,u)) :
    Step g.nodes.val m h.nodes.val u ∧ i.val < h.nodes.val.length := by
  unfold rewrite.Rewrites.insert_call at call
  obtain ⟨⟨_,_,_⟩,invoke,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact invoked invoke

set_option maxHeartbeats 550000 in
private theorem occurrence (self g m scopes choices owner n meter) :
    Flow g m (rewrite.Rewrites.occurrence self g m scopes choices (owner,n) meter) := by
  intro out run
  unfold rewrite.Rewrites.occurrence at run
  obtain ⟨usage,_,run⟩ := returned run
  obtain ⟨⟨m1,flag⟩,check,run⟩ := returned run
  have one : Step g.nodes.val m g.nodes.val m1 := by
    split at check
    · cases Result.ok_injective check; exact .refl _ _
    obtain ⟨_,_,check⟩ := returned check
    split at check
    · obtain ⟨_,change,check⟩ := returned check
      cases Result.ok_injective check
      exact confirm _ change
    cases Result.ok_injective check
    exact .refl _ _
  obtain ⟨⟨j,_,g1,m2,_⟩,start,run⟩ := returned run
  obtain ⟨two,loc⟩ := forward _ _ _ _ _ _ _ _ _ start
  obtain ⟨⟨g2,m3,k⟩,remap,run⟩ := returned run
  have placed : Step g1.nodes.val m2 g2.nodes.val m3 ∧
      ∀ a, Places a g1.nodes.val m2 → k.val < g2.nodes.val.length := by
    split at remap
    · obtain ⟨⟨_,_,_⟩,applyChildren,remap⟩ := returned remap
      cases Result.ok_injective remap
      exact children applyChildren
    rename_i no
    cases Result.ok_injective remap
    exact ⟨.refl _ _,fun _ _ => loc.resolve_left no⟩
  obtain ⟨m4,edit,run⟩ := returned run
  have four : Step g2.nodes.val m3 g2.nodes.val m4 := by
    split at edit
    · obtain ⟨_,_,edit⟩ := returned edit
      obtain ⟨_,_,edit⟩ := returned edit
      exact stamp _ edit
    cases Result.ok_injective edit
    exact .refl _ _
  obtain ⟨⟨o,_,g3,m5,_⟩,ask,run⟩ := returned run
  have five : Step g2.nodes.val m4 g3.nodes.val m5 := demanded _ _ _ _ _ _ _ _ ask
  obtain ⟨⟨_,g4,m6,r⟩,install,run⟩ := returned run
  have six : Step g3.nodes.val m5 g4.nodes.val m6 ∧ (r = k ∨ r.val < g4.nodes.val.length) := by
    cases o with
    | none => cases Result.ok_injective install; exact ⟨.refl _ _,.inl rfl⟩
    | some p =>
      obtain ⟨⟨_,_,_,_⟩,create,install⟩ := returned install
      cases Result.ok_injective install
      obtain ⟨more,low⟩ := insert create
      exact ⟨more,.inr low⟩
  obtain ⟨⟨z,g5,m7⟩,lifted,run⟩ := returned run
  obtain ⟨seven,found⟩ := receiver _ _ _ _ _ _ lifted
  obtain ⟨⟨g6,m8,w⟩,wrap,run⟩ := returned run
  have eight : Step g5.nodes.val m7 g6.nodes.val m8 ∧ (w = z ∨ w.val < g6.nodes.val.length) := by
    split at wrap
    · cases Result.ok_injective wrap; exact ⟨.refl _ _,.inl rfl⟩
    obtain ⟨_,_,wrap⟩ := returned wrap
    split at wrap
    swap
    · cases Result.ok_injective wrap; exact ⟨.refl _ _,.inl rfl⟩
    obtain ⟨src,_,wrap⟩ := returned wrap
    cases src with
    | none => cases Result.ok_injective wrap; exact ⟨.refl _ _,.inl rfl⟩
    | some _ =>
      obtain ⟨_,_,wrap⟩ := returned wrap
      obtain ⟨_,_,wrap⟩ := returned wrap
      split at wrap
      · obtain ⟨⟨_,_,_⟩,spread,wrap⟩ := returned wrap
        cases Result.ok_injective wrap
        obtain ⟨step,low⟩ := spread_at spread
        exact ⟨step,.inr low⟩
      cases Result.ok_injective wrap
      exact ⟨.refl _ _,.inl rfl⟩
  obtain ⟨m9,last,run⟩ := returned run
  cases Result.ok_injective run
  have all := ((((((one.trans two).trans placed.1).trans four).trans five).trans six.1).trans seven).trans eight.1
  have finish : ∀ a, Places a g.nodes.val m → w.val < g6.nodes.val.length := by
    intro a good
    rcases eight.2 with eq | low
    · rw [eq]
      apply eight.1.low
      rcases found with eq | low
      · change z = r at eq
        rw [eq]
        apply Step.low seven
        rcases six.2 with eq | low
        · rw [eq]
          exact six.1.low (five.low (placed.2 _ ((one.trans two).placed a good)))
        exact low
      exact low
    exact low
  exact ⟨all.nodes,all.holds.trans (replace last).1,
    fun a good => ((replace last).2 _ (finish a good)).placed a (all.placed a good)⟩

private theorem earlierRows (map i) : ∀ iter arena i1,
    Quiet arena (rewrite.Rewrites.body_loop0 iter arena map i i1) := by
  apply rewrite.Rewrites.body_loop0.fixpoint_induct map i
    (motive := fun loop => ∀ iter arena i1, Quiet arena (loop iter arena i1))
  · frame_admissible
  · intro loop ih iter arena i1
    dsimp only
    repeat' first | apply ih | apply publish | quiet_step

set_option maxHeartbeats 1200000 in
private theorem bodyLoop (scopes b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o i5 order) : ∀
    self arena map meter j,
    Flow arena map (rewrite.Rewrites.body_loop1 self arena map scopes b v v1 i v2 v3 v4 v5 v6 v7 i1 t
      i2 v8 v9 v10 v11 i3 i4 o i5 meter order j) := by
  apply rewrite.Rewrites.body_loop1.fixpoint_induct scopes b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10
    v11 i3 i4 o i5 order
    (motive := fun loop => ∀ self arena map meter j, Flow arena map (loop self arena map meter j))
  · frame_admissible
  · intro loop ih self arena map meter j
    dsimp only
    repeat' first | apply ih | apply occurrence | flow_step

private theorem laterRows (map i) : ∀ iter arena i1,
    Quiet arena (rewrite.Rewrites.body_loop2 iter arena map i i1) := by
  apply rewrite.Rewrites.body_loop2.fixpoint_induct map i
    (motive := fun loop => ∀ iter arena i1, Quiet arena (loop iter arena i1))
  · frame_admissible
  · intro loop ih iter arena i1
    dsimp only
    repeat' first | apply ih | apply publish | quiet_step

set_option maxHeartbeats 680000 in
private theorem rewritten : ∀ self arena map scopes choices id meter,
    Flow arena map (rewrite.Rewrites.body self arena map scopes choices id meter) := by
  intro self arena map scopes choices id meter
  unfold rewrite.Rewrites.body
  repeat' first
    | apply install
    | apply earlierRows
    | apply publish
    | apply bodyLoop
    | apply laterRows
    | flow_step

set_option maxHeartbeats 680000 in
private theorem path {env facts c w z ids} (steps : Applied.Process env facts c w ids z) :
    Step w.program.nodes.val w.map z.program.nodes.val z.map ∧
    Access.Placement.Stable w.program z.program ∧ z.program.patterns = w.program.patterns := by
  induction steps with
  | nil => exact ⟨.refl _ _,.refl _,rfl⟩
  | skipped _ _ _ ih => exact ih
  | @cons a i rest z spent r g m b next level _ _ _ write convert _ ih =>
    have pass : Step a.program.nodes.val a.map g.nodes.val m := rewritten _ _ _ _ _ _ _ _ write
    have same : next.nodes = g.nodes := alias_body _ _ _ _ _ _ convert
    have first := Access.Placement.Keep.rewritten _ _ _ _ _ _ _ _ write
    have second := Access.Placement.Keep.aliasBody _ _ _ _ _ _ convert
    rw [← same] at pass
    exact ⟨pass.trans ih.1,(first.toStable.trans second.toStable).trans ih.2.1,
      ih.2.2.trans (second.patterns.trans first.patterns)⟩

/-- All recorded positions, including skipped regions and the original
source associated with each detected address, survive the rewrite. -/
theorem rewrite_addresses {s f c w out t} (run : rewrite.apply g m s f c w = .ok (out,h,u,t))
    (complete : out.complete = true) (start : Receivers a g ⟨s,f,m⟩)
    (low : ∀ p ∈ m.places.val, p.rewritten.val < g.nodes.val.length) :
    Access.Placement.Stable g h ∧ g.nodes.val <+: h.nodes.val ∧ h.patterns = g.patterns ∧
      Holds m u ∧ Receivers a h ⟨s,f,u⟩ := by
  obtain ⟨_,_,_,_,_,_,_,steps,_⟩ := Applied.all run complete
  obtain ⟨step,stable,same⟩ := path steps
  have final := step.placed a ⟨start.length,low,start.origins,start.chained⟩
  exact ⟨stable,step.nodes,same,step.holds,final.length,final.origin,final.dots⟩

end RustM4.Configured.SourceFinalSurvey
