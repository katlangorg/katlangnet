import Proofs.M4.SourceClauseArrivalCopy

/-! A scan of the copy visits only newly allocated expressions. Follow the
original pending clause (including its stored header), rather than the
possibly rewritten opens and output of the accepted graph. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses Clauses.CopyWalk
open materialization.copy SourceEntering
open SourceAdmission SourceAdmission.SourceBranches SourceImage SourceImage.Discovery

variable {g a h : graph.Graph} {root i j : graph.Instance}
  {text : Slice materialization.Original} {b : Budget a text}
  {c : Copies} {limit : Nat} {left : List graph.Instance}

/-- Recover also the no-module invariant of the waiting tree, before its
projection to the cost of the scan in `waiting_trees`. -/
theorem waiting_grove {t cap profile ops policy table d l}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (call : acquire t d profile ops policy (some table) = .ok l)
    {x} (place : l.program.bodies.val[root.val]? = some x) (wait : x.pending = true) :
    Grove l.program root ∧ Absent.Readable l.program := by
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_documents
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage,_⟩ := initial_more (left := Resources.count table.resources.val)
    (ops := ops) first budget (Resources.sufficient (allocation_room read) fit)
  obtain ⟨_,_,base,slot,atEnd⟩ := single.single.recovery live fit legal read clean stage call
  dsimp only at atEnd
  obtain ⟨_,_,_,_,_,path,_⟩ := atEnd
  have wood := (prior% SourceEnteringClauses Configured.SourceEntering.travelled) single.single path
  have old : ∃ z, base.bodies.val[root.val]? = some z ∧ z.pending = true := by
    have given := slot
    simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at given
    obtain ⟨v,push,given⟩ := returned given
    obtain ⟨_,eq⟩ := Prod.mk.inj (Result.ok_injective given)
    rw [← eq] at place
    change v.val[root.val]? = some x at place
    rw [Host.pushedAny push] at place
    by_cases low : root.val < base.bodies.val.length
    · rw [List.getElem?_append_left low] at place
      exact ⟨x,place,wait⟩
    rw [List.getElem?_append_right (Nat.le_of_not_lt low)] at place
    cases List.mem_singleton.mp (List.mem_of_getElem? place)
    cases wait
  have tree := (prior% SourceEnteringClauses Configured.SourceEntering.Wood.groves) wood root (.inl old)
  exact ⟨(tree.move path.access.safe
    ((prior% SourceEnteringClauses Configured.SourceEntering.Calm.slot) path.access.safe slot)).1,
    ((Absent.Growth.fresh slot).holds (path.registered.safe path.access)).readable
      (PropertyOwners.acquisition_positions call).1⟩

theorem resolved (lists : BodyLists g a) (tree : Grove g root)
    (safe : Absent.Readable g) (live : Needed g root (.body i)) (hit : Settles a c i j) : Housed c i j := by
  refine hit.resolve_right fun miss => ?_
  have other := congrArg (·[i.val]?) lists.fields
  simp only [List.getElem?_map] at other
  obtain ⟨x,read⟩ : ∃ x, g.bodies.val[i.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem ((tree.stored safe).1 i live)⟩
  rw [read,Option.map_some] at other
  obtain ⟨v,found,eq⟩ := Option.map_eq_some_iff.mp other
  have module : v.module = x.module := (congrArg (·.module) eq :)
  exact miss.2 v found (module.trans (tree.own i _ live read))

private theorem body_children (done : Copying b h c [] limit left)
    (lists : BodyLists g a) (tables : Tables g a) (saved : Headers g text)
    (tree : Grove g root) (safe : Absent.Readable g) (live : Needed g root (.body i))
    (head : Housed c i j) {y} (place : h.bodies.val[j.val]? = some y) :
    ∃ x, g.bodies.val[i.val]? = some x ∧
      List.Forall₂ (Follows c) (contents g x) (contents h y) := by
  rcases done.homes i j head with ⟨wait,_⟩ | ⟨_,z,o,v,full⟩
  · simp [waiting] at wait
  have eq := Option.some.inj (place.symm.trans full.place)
  subst y
  obtain ⟨x,read⟩ : ∃ x, g.bodies.val[i.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem ((tree.stored safe).1 i live)⟩
  cases Option.some.inj (full.saved.symm.trans (saved i x read))
  have fields : Access.Placement.retained z = Access.Placement.retained x := by
    have same := congrArg (·[i.val]?) lists.fields
    simp only [List.getElem?_map,read,full.source,Option.map_some] at same
    exact Option.some.inj same
  have props : z.properties = x.properties := (congrArg (·.properties) fields :)
  have arms : z.arms = x.arms := (congrArg (·.arms) fields :)
  have mem := List.mem_of_getElem? read
  have first := (prior% SourceEnteringResult Configured.SourceEntering.rows_follow) tables
    (List.getElem?_eq_getElem (safe.opens x mem)) full.opens
  have last := (prior% SourceEnteringResult Configured.SourceEntering.rows_follow) tables
    (List.getElem?_eq_getElem (safe.outputs x mem)) full.output
  have settle : ∀ {p q : graph.Instance}, .body p ∈ contents g x → Settles a c p q →
      Housed c p q := fun hit =>
    resolved lists tree safe (.next (.body read) live hit)
  have kind : v.kind = x.kind := full.kind
  refine ⟨x,read,?_⟩
  unfold Discovery.contents at settle ⊢
  refine List.rel_append first ?_
  have clauses : x.kind = .Family → List.Forall₂ (Follows c) (x.arms.val.map armJob)
      (v.arms.val.map armJob) := by
    intro eq
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    have each := full.arms
    rw [arms] at each
    refine ((List.forall₂_and_left _ _).mpr
      ⟨fun p (mem : p ∈ x.arms.val) => mem,each⟩).imp ?_
    rintro p q ⟨hit,_,pair⟩
    refine settle ?_ pair
    simp only [eq]
    exact List.mem_append_right _ (List.mem_map_of_mem hit)
  have others : x.kind ≠ .Family →
      List.Forall₂ (Follows c) (x.properties.val.map (propJob g) ++ rowJobs g x.output)
        (v.properties.val.map (propJob h) ++ rowJobs h v.output) := by
    intro ne
    refine List.rel_append ?_ last
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    have each := full.properties
    rw [props] at each
    refine ((List.forall₂_and_left _ _).mpr
      ⟨fun p (mem : p ∈ x.properties.val) => mem,each⟩).imp ?_
    rintro p q ⟨hit,u,w,source,place,_,pair⟩
    rw [lists.members] at source
    have one : propJob g p = .body u.body := by simp only [propJob,source]
    have two : propJob h q = .body w.body := by simp only [propJob,place]
    rw [one,two]
    refine settle ?_ pair
    have at_ : Job.body u.body ∈ x.properties.val.map (propJob g) :=
      List.mem_map.mpr ⟨p,hit,one⟩
    cases family : x.kind <;> first
      | exact absurd family ne
      | exact List.mem_append_right _ (List.mem_append_left _ at_)
  rw [kind]
  cases family : x.kind <;> first
    | exact clauses family
    | exact others (by rw [family]; exact fun no => by cases no)

private theorem operands {es fs : List Ownership.Address} (each : List.Forall₂ (Moves c) es fs) :
    List.Forall₂ (Follows c) (es.flatMap target) (fs.flatMap target) := by
  induction each with
  | nil => exact .nil
  | @cons x y _ _ pair _ ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    refine List.rel_append ?_ ih
    obtain ⟨n,p⟩ := x
    obtain ⟨m,q⟩ := y
    obtain ⟨hit,same⟩ := pair
    change q = p at same
    subst q
    rcases p with p | p
    · exact .cons hit .nil
    cases p <;> first | exact .nil | exact .cons hit .nil

private theorem row_children (done : Copying b h c [] limit left)
    (lists : BodyLists g a) (tables : Tables g a) (tree : Grove g root)
    (safe : Absent.Readable g) {n m : graph.Node} (live : Needed g root (.row n))
    (head : Placed c n m) {f fs} (place : h.nodes.val[m.val]? = some f)
    (order : Ownership.children h f.term = some fs) :
    ∃ e es, g.nodes.val[n.val]? = some e ∧ Ownership.children g e.term = some es ∧
      List.Forall₂ (Follows c) (expression n es e.term).below (expression m fs f.term).below := by
  obtain ⟨e,read⟩ : ∃ e, g.nodes.val[n.val]? = some e :=
    ⟨_,List.getElem?_eq_getElem ((tree.stored safe).2 n live)⟩
  obtain ⟨es,old,_⟩ := safe.terms e (List.mem_of_getElem? read)
  obtain ⟨e',f',es',fs',source,dest,kids,more,pairs,block,plain⟩ := done.placed n m head
  cases Option.some.inj ((at_old tables.nodes read).symm.trans source)
  cases Option.some.inj (place.symm.trans dest)
  cases Option.some.inj (order.symm.trans more)
  cases Option.some.inj ((children_later tables.rows tables.links old).symm.trans kids)
  refine ⟨e,es,read,old,?_⟩
  by_cases inner : ∃ i, e.term = .Block i
  · obtain ⟨i,term⟩ := inner
    obtain ⟨j,same,hit⟩ := block i term
    rw [term,same]
    refine .cons (resolved lists tree safe ?_ hit) .nil
    exact .next (.row read old) (by rw [term]; exact live)
      (by rw [term]; exact List.mem_singleton_self _)
  have leaf : ∀ i, e.term ≠ .Block i := fun i eq => inner ⟨i,eq⟩
  have below : ∀ (n : graph.Node) es (t : graph.Term), (∀ i, t ≠ .Block i) →
      (expression n es t).below = es.flatMap target := by
    intro n es t no
    cases t <;> first | rfl | exact absurd rfl (no _)
  rw [below n es _ leaf,below m fs _ (plain leaf)]
  exact operands pairs

private theorem row_head (n : graph.Node) es t : (expression n es t).head = .row n := by
  cases t <;> rfl

/-- Each discovered job has an original in the pending clause. -/
theorem traced (done : Copying b h c [] limit left)
    (lists : BodyLists g a) (tables : Tables g a) (saved : Headers g text)
    (tree : Grove g root) (safe : Absent.Readable g) (start : Housed c root j)
    {job} (need : Needed h j job) :
    ∃ old, Needed g root old ∧ Follows c old job := by
  induction need with
  | start => exact ⟨_,.start,start⟩
  | @next r z written _ hit ih =>
    obtain ⟨old,live,pair⟩ := ih
    cases written with
    | body read =>
      cases old with
      | row | rest => exact pair.elim
      | body i =>
        obtain ⟨x,orig,each⟩ := body_children done lists tables saved tree safe live pair read
        obtain ⟨y,mem,step⟩ :=
          (prior% SourceEnteringResult Configured.SourceEntering.right_member) each z hit
        exact ⟨y,.next (.body orig) live mem,step⟩
    | @row m f fs read order =>
      rw [row_head] at pair
      cases old with
      | body | rest => exact pair.elim
      | row n =>
        obtain ⟨e,es,orig,kids,each⟩ := row_children done lists tables tree safe live pair read order
        obtain ⟨y,mem,step⟩ :=
          (prior% SourceEnteringResult Configured.SourceEntering.right_member) each z hit
        exact ⟨y,.next (.row orig kids) (by rw [row_head]; exact live) mem,step⟩

/-- Removing the waiting flag and installing resource names changes no scan edge. -/
theorem before_open {item : modules.source.PendingBody} {x} {n : graph.Names} {job}
    (read : g.bodies.val[item.body.val]? = some x)
    (need : Needed (opened {g with names := n} item x) item.body job) :
    Needed g item.body job := by
  induction need with
  | start => exact .start
  | @next r z written _ hit ih =>
    cases written with
    | @body id y get =>
      unfold opened at get
      by_cases same : id = item.body
      · subst id
        have at_ : ({g with names := n} : graph.Graph).bodies.val[item.body.val]? = some x := read
        rw [Lowering.put_self at_] at get
        cases Option.some.inj get
        exact .next (.body read) ih hit
      rw [Lowering.put_other _ same] at get
      exact .next (.body get) ih hit
    | row get order =>
      exact .next (.row get (children_later List.prefix_rfl List.prefix_rfl order)) ih hit

end RustM4.Configured.SourceClauseArrival
