import Proofs.M4.SourceScheduledReportsWalk
import Proofs.M4.SourceScanZone
import Proofs.M4.DottedHead

/-! The parts below one body of finite depth. The walk ends on them, and
their number does not depend on the row lists that no part uses. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas.Std katlang_kernel RustM2 Structural Completion ParentGraph Admit.Walk Host.Storage
open SourceAdmission.Scan (Local)

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g : graph.Graph} {d : Diagram} {q : Profile} {root : Part}

private theorem spine (layout : Layout g q d) {p m} (here : p ∈ d.nodes) (below : Below d p m)
    (n : graph.Node) (eq : p = .Expr n) :
    ∃ h ns e, HostRules.Spine g n h ns ∧ g.nodes.val[h.val]? = some e := by
  induction below generalizing n with
  | @node p m _ _ _ ih =>
    subst p
    have edges : Children g false (.Expr n) (d.edges (.Expr n)) := layout.arcs _ here
    obtain ⟨e,get,child⟩ : ∃ e, g.nodes.val[n.val]? = some e ∧
        ∀ r k slot f, e.term = .Dot r k slot none f → rowEdge r ∈ d.edges (.Expr n) := by
      generalize d.edges (.Expr n) = arcs at edges ⊢
      cases edges with
      | @expr _ e _ read _ => exact ⟨e,read,fun r k slot f shape => by simp [shape,termEdges]⟩
    by_cases path : ∃ r k slot f, e.term = .Dot r k slot none f
    · obtain ⟨r,k,slot,f,shape⟩ := path
      have mem := child _ _ _ _ shape
      obtain ⟨h,ns,e',path,last⟩ := ih _ mem (layout.closed _ here _ mem) r rfl
      exact ⟨h,_,e',.dot get shape path,last⟩
    · exact ⟨n,[],e,.head get fun r k s f eq => path ⟨r,k,s,f,eq⟩,get⟩

private theorem head (layout : Layout g q d) {i : graph.Instance} {m} (here : .Body i ∈ d.nodes)
    (depth : Below d (.Body i) m) : ∃ o, admission.order.alias_head g i = .ok o := by
  have arcs : Children g false (.Body i) (d.edges (.Body i)) := layout.arcs _ here
  obtain ⟨a,read,child⟩ : ∃ a, g.bodies.val[i.val]? = some a ∧
      ∀ t b c, a.kind = .Alias t b c → rowEdge t ∈ d.edges (.Body i) := by
    generalize d.edges (.Body i) = es at arcs ⊢
    cases arcs with
    | @body _ a _ slot => exact ⟨a,slot,fun t b c shape => by simp [bodyEdges,contents,payload,shape]⟩
  have found := (Admit.body_iff ..).mpr read
  cases shape : a.kind with
  | Alias target ref flag =>
    have edge := child _ _ _ shape
    obtain ⟨_,_,e,path,term⟩ :=
      spine layout (layout.closed _ here _ edge) (depth.drop edge).2 target rfl
    simp only [admission.order.alias_head,found,bind_ok,shape,head_loop path,
      (Admit.expr_iff ..).mpr term]
    cases e.term <;> exact ⟨_,rfl⟩
  | _ => exact ⟨none,by simp [admission.order.alias_head,found,shape]⟩

private theorem slot {p : Part} (empty : g.levels.val = []) (locality : Local g d root)
    (live : Reached ⟨d.nodes,d.edges⟩ root p) :
    (group g p).Nodup ∧ ∀ m ∈ group g p, ∃ a, g.members.val[m.val]? = some a ∧
      p = .Body a.owner := by
  cases p with
  | Body i =>
    cases hit : g.bodies.val[i.val]? with
    | none => simp [group,Admit.Walk.stored,hit]
    | some a =>
      obtain ⟨once,record⟩ := locality _ live a hit
      have eq : group g (.Body i) = a.properties.val := by simp [group,Admit.Walk.stored,hit]
      rw [eq]
      refine ⟨once,?_⟩
      intro m mem
      obtain ⟨x,read,owns⟩ := record m mem
      exact ⟨x,read,by rw [owns]⟩
  | Level => simp [group,Admit.Walk.stored,empty]
  | _ => simp [group,Admit.Walk.stored]

private theorem unique {xs : List Part} (empty : g.levels.val = []) (locality : Local g d root)
    (one : xs.Nodup) (seen : ∀ p ∈ xs, Reached ⟨d.nodes,d.edges⟩ root p) :
    (xs.flatMap (group g)).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons p xs ih =>
    obtain ⟨first,tail⟩ := List.nodup_cons.mp one
    obtain ⟨hit,after⟩ := List.forall_mem_cons.mp seen
    obtain ⟨once,owner⟩ := slot empty locality hit
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨once,ih tail after,?_⟩
    intro m mem n later eq
    subst n
    obtain ⟨q,prior,again⟩ := List.mem_flatMap.mp later
    obtain ⟨a,read,whereAt⟩ := owner m mem
    obtain ⟨b,get,whereNext⟩ := (slot empty locality (after q prior)).2 m again
    cases Option.some.inj (read.symm.trans get)
    exact first ((whereAt.trans whereNext.symm).symm ▸ prior)

private theorem bill {xs : List Part} (empty : g.levels.val = []) (locality : Local g d root)
    (one : xs.Nodup) (seen : ∀ p ∈ xs, Reached ⟨d.nodes,d.edges⟩ root p) :
    count g xs ≤ Usize.max := by
  have inside : xs.flatMap (group g) ⊆ addresses g.members := by
    intro m mem
    obtain ⟨p,h,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,read,_⟩ := (slot empty locality (seen p h)).2 m hit
    exact (covered _ _).mpr (List.getElem?_eq_some_iff.mp read).choose
  have small := (unique empty locality one seen).length_le_of_subset inside
  rw [addresses,List.length_ofFn] at small
  exact small.trans g.members.property

private theorem deep {n p} (depth : Below d root n)
    (path : Reached ⟨d.nodes,d.edges⟩ root p) : ∃ m, Below d p m := by
  induction path with
  | here => exact ⟨n,depth⟩
  | next _ step ih =>
    obtain ⟨m,low⟩ := ih
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp step
    exact ⟨_,(low.drop mem).2⟩

/-- The walk below one body of finite depth ends. -/
theorem whole (layout : Layout g q d) (empty : g.levels.val = []) (locality : Local g d root)
    (here : root ∈ d.nodes) {n} (depth : Below d root n) :
    ∃ r : Network, Whole g r ∧ root ∈ r.nodes ∧
      ∀ p ∈ r.nodes, p ∈ d.nodes ∧ Reached ⟨d.nodes,d.edges⟩ root p := by
  classical
  have each (p : Part) : ∃ xs, p ∈ d.nodes → Children g true p xs ∧ xs.Perm (d.edges p) := by
    by_cases inside : p ∈ d.nodes
    · obtain ⟨xs,read⟩ := Host.Storage.parent_last (layout.arcs p inside)
      exact ⟨xs,fun _ => read⟩
    exact ⟨[],fun hit => (inside hit).elim⟩
  choose arcs order using each
  let net : Network := ⟨d.nodes,d.edges⟩
  let r : Network := ⟨d.nodes.filter (fun p => decide (Reached net root p)),arcs⟩
  have member (p : Part) : p ∈ r.nodes ↔ p ∈ d.nodes ∧ Reached net root p :=
    List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)
  have size : r.nodes.length ≤ d.nodes.length := List.length_filter_le _ _
  have closed : ∀ p ∈ r.nodes, ∀ e ∈ r.children p, e.part ∈ r.nodes := by
    intro p h e edge
    obtain ⟨inside,path⟩ := (member p).mp h
    have follows := (order p inside).2.mem_iff.mp edge
    exact (member _).mpr ⟨layout.closed p inside e follows,.next path (List.mem_map_of_mem follows)⟩
  have carry {p t} (way : Descends (plain r) p t) : p ∈ r.nodes → Descends d p t := by
    induction way with
    | edge mem => exact fun h => .edge ((order _ ((member _).mp h).1).2.mem_iff.mp mem)
    | through mem _ ih =>
      exact fun h => .through ((order _ ((member _).mp h).1).2.mem_iff.mp mem) (ih (closed _ h _ mem))
  refine ⟨r,⟨?_,fun p h => (order p ((member p).mp h).1).1,?_,closed,empty,?_,?_,?_⟩,
    (member _).mpr ⟨here,.here⟩,fun p h => (member p).mp h⟩
  · have := layout.capacity
    omega
  · intro p h
    have := (order p ((member p).mp h).1).2.length_eq
    change (arcs p).length ≤ _
    rw [this]
    exact layout.bounded p ((member p).mp h).1
  · exact fun _ one subset => bill empty locality one fun p h => ((member p).mp (subset h)).2
  · intro i h
    obtain ⟨m,low⟩ := deep depth ((member _).mp h).2
    exact head layout ((member _).mp h).1 low
  · intro p h cycle
    obtain ⟨m,low⟩ := deep depth ((member _).mp h).2
    exact low.no_cycle (carry cycle h)

/-- The row lists that a part uses. -/
def lists (g : graph.Graph) : List Part :=
  g.bodies.val.flatMap (fun a => [.Rows a.opens false,.Rows a.output false]) ++
    g.nodes.val.flatMap (fun e => match e.term with
      | .Capture r => [.Rows r false]
      | .List r => [.Rows r true]
      | .Call _ r => [.Rows r false]
      | .Select _ r => [.Rows r true]
      | .Dot _ _ _ (some r) _ => [.Rows r false]
      | _ => [])

private theorem listed {last p es} (read : Children g last p es) (empty : g.levels.val = [])
    {e : Arc} (hit : e ∈ es) {r b} (form : e.part = .Rows r b) : .Rows r b ∈ lists g := by
  cases read with
  | @body i a ms get props _ =>
    have own : .Rows r b ∈ [preflight.Part.Rows a.opens false,.Rows a.output false] := by
      have kinds : e ∈ contents a ms ∨ e ∈ parents a := by
        cases last <;> simp only [bodyEdges,↓reduceIte,Bool.false_eq_true] at hit
        · exact (List.mem_append.mp hit).symm
        exact List.mem_append.mp hit
      rcases kinds with hit | hit
      · rcases List.mem_cons.mp hit with rfl | hit
        · simp only [bare] at form
          simp [form]
        rcases List.mem_append.mp hit with hit | hit
        · obtain ⟨m,_,edge⟩ := List.mem_iff_getElem.mp hit
          have := (List.forall₂_iff_get.mp props).2 m (by
            rwa [props.length_eq]) (by assumption)
          obtain ⟨_,_,_,_,eq⟩ := this
          simp only [List.get_eq_getElem,edge] at eq
          rw [eq] at form
          cases form
        · unfold payload at hit
          split at hit
          · obtain ⟨_,_,one⟩ := List.mem_flatMap.mp hit
            simp only [List.mem_cons,List.not_mem_nil,or_false] at one
            rcases one with rfl | rfl <;> cases form
          · cases List.mem_singleton.mp hit
            cases form
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
          rcases hit with rfl | rfl
          · simp only [bare] at form
            simp [form]
          cases form
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
      cases form
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨a,List.mem_of_getElem? get,own⟩)
  | level get => simp [empty] at get
  | @expr n x xs get _ =>
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,List.mem_of_getElem? get,?_⟩)
    cases shape : x.term with
    | Block | Capture | List =>
      simp only [termEdges,shape,List.mem_cons,List.not_mem_nil,or_false] at hit
      subst hit
      first | (cases form; done) | (cases form; exact List.mem_cons_self)
    | Call | Select =>
      simp only [termEdges,shape,List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl | rfl <;> cases form
      exact List.mem_cons_self
    | Dot _ _ _ args _ =>
      cases args with
      | none =>
        simp only [termEdges,shape,Option.toList_none,List.map_nil,List.mem_cons,
          List.not_mem_nil,or_false] at hit
        rcases hit with rfl | rfl <;> cases form
      | some _ =>
        simp only [termEdges,shape,Option.toList_some,List.map_cons,List.map_nil,List.mem_cons,
          List.not_mem_nil,or_false] at hit
        rcases hit with rfl | rfl | rfl <;> cases form
        exact List.mem_cons_self
    | _ =>
      simp only [termEdges,shape] at hit
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
      cases form
  | rows | patterns =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    cases form
  | head =>
    cases List.mem_singleton.mp hit
    cases form

/-- All parts that a walk can meet below a body. -/
def parts (g : graph.Graph) : List Part :=
  (addresses g.bodies).map .Body ++ (addresses g.nodes).map .Expr ++
    (addresses g.patterns).map .Head ++ (addresses g.patterns).map .Patterns ++ lists g

private theorem lists_size (g : graph.Graph) :
    (lists g).length ≤ 2 * g.bodies.val.length + g.nodes.val.length := by
  have one : ∀ xs : List graph.Algorithm,
      (xs.flatMap (fun a => [preflight.Part.Rows a.opens false,.Rows a.output false])).length =
        2 * xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,List.length_nil]; omega
  unfold lists
  rw [List.length_append,one]
  refine Nat.add_le_add_left ?_ _
  induction g.nodes.val with
  | nil => exact le_rfl
  | cons e _ ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem parts_size (g : graph.Graph) : (parts g).length ≤
    3 * g.bodies.val.length + (2 * g.nodes.val.length + 2 * g.patterns.val.length) := by
  have := lists_size g
  simp only [parts,List.length_append,List.length_map,addresses,List.length_ofFn]
  omega

theorem reached_parts (layout : Layout g q d) (all : d.nodes = vertices g)
    (empty : g.levels.val = []) {i : graph.Instance} (inside : .Body i ∈ d.nodes) {p}
    (path : Reached ⟨d.nodes,d.edges⟩ (.Body i) p) : p ∈ parts g ∧ p ∈ d.nodes := by
  have known : ∀ p, p ∈ d.nodes → (∀ r b, p ≠ .Rows r b) → p ∈ parts g := by
    intro p hit other
    rw [all] at hit
    have range := (within g p).mp hit
    cases p with
    | Body j => simp only [InRange] at range; simp [parts,(covered _ _).mpr range]
    | Expr j => simp only [InRange] at range; simp [parts,(covered _ _).mpr range]
    | Head j => simp only [InRange] at range; simp [parts,(covered _ _).mpr range]
    | Patterns j => simp only [InRange] at range; simp [parts,(covered _ _).mpr range]
    | Level j => simp [InRange,empty] at range
    | Rows r b => exact (other r b rfl).elim
  induction path with
  | here => exact ⟨known _ inside (by simp),inside⟩
  | next _ step ih =>
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp step
    have next := layout.closed _ ih.2 _ mem
    refine ⟨?_,next⟩
    by_cases rows : ∃ r b, e.part = .Rows r b
    · obtain ⟨r,b,form⟩ := rows
      rw [form]
      exact List.mem_append_right _ (listed (layout.arcs _ ih.2) empty mem form)
    exact known _ next fun r b eq => rows ⟨r,b,eq⟩

end RustM4.Configured.SourceScheduledReports
