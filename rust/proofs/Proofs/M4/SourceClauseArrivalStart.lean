import Proofs.M4.SourceClauseArrivalCopyMass

/-! The link from the accepted analysis to the first scan of the new clause. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Clauses Clauses.CopyWalk
open materialization.copy SourceEntering
open SourceAdmission SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion
open SourceImage SourceImage.Discovery
open SourceScheduledSettlement (Reads)

variable {source a g : graph.Graph} {item : modules.source.PendingBody}

/-- Both kinds of write locations of an import lie beyond the accepted tables. -/
structure Outside (a : graph.Graph) (x : modules.discover.Load) : Prop where
  node : a.nodes.val.length ≤ x.node.val
  member : ∀ m, x.holder = some m → a.members.val.length ≤ m.val

private theorem outside_of_node {x} (edges : Ownership.Edges a) (keep : Preserved a g)
    {key start loads} (scan : modules.discover.sites g key start = .ok loads)
    (hit : x ∈ loads.val) (fresh : a.nodes.val.length ≤ x.node.val) : Outside a x := by
  refine ⟨fresh,fun m sel => Nat.le_of_not_gt fun low => ?_⟩
  exact Nat.not_lt_of_ge fresh
    ((source_earlier_holder edges keep).1 m x.node low (source_load_holder scan x hit m sel)).2

structure First (source a g : graph.Graph) (item : modules.source.PendingBody) : Prop where
  prior : Ownership.Edges a
  saved : Preserved a g
  reads : Reads g
  body : item.body.val = a.bodies.val.length
  fresh : ∀ n : graph.Node, Needed g item.body (.row n) → a.nodes.val.length ≤ n.val
  few : g.bodies.val.length ≤ 234881024
  distributed : Ownership.Distributed g
  props : g.members.val.length ≤ 234881024
  nodes : g.nodes.val.length ≤ a.nodes.val.length + 201326592
  distinct : PropertyOwners.Distinct g
  price : Ownership.total (Ownership.bodyCost g) g.bodies.val ≤
    Ownership.total (Ownership.bodyCost a) a.bodies.val + 301989888
  patterns : g.patterns = a.patterns
  copied : ∀ k y, a.bodies.val.length ≤ k → g.bodies.val[k]? = some y →
    LocalBody a g y ∧ (∀ id, y.parameters = id ∨ (∃ z ∈ y.arms.val, z.patterns = id) →
      Ownership.DeclaredHead source id)

theorem First.opened_keep (first : First source a g item) {n : graph.Names} {x}
    (names : Words.Embeds g.names n) : Preserved a (opened {g with names := n} item x) := by
  obtain ⟨nodes,members,bodies,links,rows,patterns,old,levels⟩ := first.saved
  refine ⟨nodes,members,fun i y read => ?_,links,rows,patterns,old.trans names,levels⟩
  have low := (List.getElem?_eq_some_iff.mp read).choose
  change (RustM3.write g.bodies item.body {x with pending := false}).val[i]? = some y
  rw [RustM3.write_val,List.getElem?_set_ne (by have := first.body; omega)]
  exact bodies i y read

theorem First.outside (first : First source a g item) {n : graph.Names} {x}
    (names : Words.Embeds g.names n) (read : g.bodies.val[item.body.val]? = some x)
    (access : GraphAccess (opened {g with names := n} item x))
    {key loads} (scan : modules.discover.sites (opened {g with names := n} item x) key
      (selected_sites item) = .ok loads) :
    ∀ y ∈ loads.val, Outside a y := by
  intro y hit
  apply outside_of_node first.prior (first.opened_keep names) scan hit
  exact first.fresh _ (before_open read (source_site_reachable access.edges access.safe scan y hit).1)

private theorem wrapped_reads {i} (good : Schedule.Handles g)
    (nodes : a.nodes.val = g.nodes.val ++ [⟨.Block i,none,none⟩])
    (shape : a = {g with nodes := a.nodes, levels := a.levels}) : Reads a := by
  intro e mem k read
  rw [nodes] at mem
  rcases List.mem_append.mp mem with old | new
  · have term := good.terms e old
    rw [read] at term
    rw [shape]
    cases term with
    | ordinary bound => exact bound
  cases List.mem_singleton.mp new
  cases read

/-- Open the real first resolution, the gate, and the copier. Only the
retained lists are used to compare the accepted graph to the original. -/
theorem first_copy (room : Roomy) (facts : SourceScheduledChecks.Standings) (slim : Slim)
    {t cap profile ops policy table} (fit : CallerTables.Fits ops (some table))
    (legal : ¬Loading.Over t (some table)) {a : Analysis}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (admitted : a.admission = some .Admitted) {i r} (arm : EnteredArm a i r)
    (body : r.item.body = i) {s d : Analysis} (start : materialization.begin a r = .ok s)
    (made : materialization.copied s r.item = .ok (item,d)) :
    ∀ l, acquire t a.document profile ops policy (some table) = .ok l →
      First l.program a.program d.program item := by
  intro original acquired
  subst body
  obtain ⟨program,deferred⟩ := (prior% SourceEnteringCopied Configured.SourceEntering.begun) start
  obtain ⟨c,copy,place⟩ := (prior% SourceEnteringCopied Configured.SourceEntering.made_graph) made
  rw [program,deferred] at copy
  obtain ⟨l,load,saved,v,get,pending⟩ := Headers.entered call admitted arm
  have original_eq := Result.ok_injective (acquired.symm.trans load)
  subst original
  obtain ⟨f₀,held₀,small₀⟩ := request_catalog fit legal call admitted arm load
  obtain ⟨_,_,_,y,_,_,_,again,pass,ready,pub',root',_,_,_,check⟩ :=
    Access.source_entry call admitted
  cases Result.ok_injective (again.symm.trans load)
  have same : y.document = a.document := by
    obtain ⟨_,_,_,_,eq,_⟩ := Route.on_root pub' ready root'
    rw [eq]
  have parsed := (Route.entry call legal).1
  have load' := load
  rw [← same] at parsed load'
  obtain ⟨good,short,lists,_⟩ := sound_of facts slim _ _ _ _ _ _ _ _ fit legal parsed load' pass ready
  have input := passes_input fit legal parsed load' pass ready
  obtain ⟨_,_,again',built,_,_,x,fam,k,level,ingress⟩ := request_source call admitted arm
  cases Result.ok_injective (again'.symm.trans load)
  obtain ⟨_,_,_,_,_,_,_,_,_,sole,inside'⟩ :=
    (prior% SourceEnteringPaid Configured.SourceEntering.entered_regions) input pass ready built
  have own := own_arms_lasting.loaded fit legal parsed load'
  obtain ⟨zero',_,direct⟩ := SourceRecording.loaded_empty input
  obtain ⟨f,held,less,locality⟩ :=
    local_catalog f₀ saved sole own zero' direct held₀ (inside' _ x fam k level ingress).2
  have small := less.trans small₀
  obtain ⟨base,solved,stamped,P⟩ := SourceRecording.passed ParserJobs.source_parser_actions
    input pass ready
  obtain ⟨old,init⟩ := P.start
  have state : SourceScheduledChecks.Stamped l base solved stamped y.program :=
    ⟨⟨input,P.start,P.run,P.trace.clear,facts _ input _ old init _ P.run P.trace.clear⟩,P.stamped⟩
  have size := state.sized
  have platform := RustM3.Driver.platform
  have arena := size.arena.size
  have prior : ∀ b, passes l = .ok b → Eligible b → Tables l.program b.program := by
    intro b pass' yes
    cases Result.ok_injective (pass.symm.trans pass')
    exact source_request_tables _ _ _ _ _ _ _ _ fit legal parsed load' pass yes
  obtain ⟨current,tables⟩ := published_tables call admitted load prior
  obtain ⟨levels,nodes,shape,_⟩ := Access.admission_frame check
  have stable := size.stable
  have listed := PropertyOwners.acquired load
  have flat : y.program.levels.val = [] := by rw [stable.levels]; exact listed.1
  have empty : a.program.levels.val = [] :=
    List.eq_nil_of_length_eq_zero (by rw [levels,flat]; rfl)
  have edges : Ownership.Edges l.program := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩ := input
    exact edges
  have before : GraphAccess y.program := by
    obtain ⟨sum,fields⟩ :=
      (prior% SourceEnteringCopied Configured.SourceEntering.few_fields) input stable
    refine handled_access edges stable size.listed good short lists ?_ (by omega)
    intro x mem
    obtain ⟨_,_⟩ := fields x mem
    omega
  have access : GraphAccess a.program :=
    (prior% SourceEnteringCopied Configured.SourceEntering.wrapped) c before empty flat nodes shape
      ((prior% SourceEnteringCopied Configured.SourceEntering.rooted) pass ready root')
      (by omega)
  have zero : Ownership.containsRows a.program 0#usize [] := by
    obtain ⟨u,at_,none⟩ := (SourceRecording.loaded_empty input).1
    exact ⟨u,at_old tables.rows at_,none⟩
  obtain ⟨space,links⟩ := request_room room fit legal call admitted
  have roomy : CopyWalk.Room a.program 201326592 := by
    obtain ⟨_,_,_,_,_,_,_⟩ := space
    exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  have cost := Catalog.transport_space f current tables
  obtain ⟨w,domain,price⟩ := (f.transport current tables).budget
  have inside : r.item.body ∈ w.domain := by rw [domain]; exact held
  obtain ⟨c',p,left,again',done⟩ := copy_run (limit := 201326592) source_copy_destinations w
    (roots := Array.to_slice (Array.make 1#usize [r.item.body])) (i := r.item.body) rfl inside
    access zero roomy (by omega) (price.trans (by rw [cost]; exact small))
  cases Result.ok_injective (again'.symm.trans copy)
  have fresh := (made_copy made).2.2.1
  rw [program] at fresh
  have count : a.program.bodies.val.length + a.program.members.val.length ≤ 33554432 := by
    rw [shape]
    exact size.count
  have housed : Housed c r.item.body item.body := by
    refine (body_answer done.state.ok.bodies place).resolve_right fun miss => ?_
    have low := (List.getElem?_eq_some_iff.mp get).choose
    have length : a.program.bodies.val.length = l.program.bodies.val.length := by
      rw [shape]
      exact stable.fixed.length
    rw [← length,← fresh,miss.2] at low
    exact Nat.lt_irrefl _ low
  obtain ⟨tree,safe⟩ := waiting_grove fit legal parsed ready.1 load' get pending
  have keep := done.state.kept
  have fixed := done.same
  have stay : Preserved a.program d.program := by
    refine ⟨fun _ _ => at_old keep.nodes,fun _ _ => at_old keep.members,
      fun _ _ => at_old keep.bodies,fun _ _ => at_old keep.links,fun _ _ => at_old keep.rows,
      ?_,?_,fixed.1⟩
    · rw [fixed.2.2.1]
      exact fun _ _ h => h
    rw [fixed.2.1]
    exact .refl _
  have distributed : Ownership.Distributed a.program := by
    have walk := size.walk
    rw [Admit.Walk.total,List.length_flatMap] at walk
    rw [shape]
    exact walk
  obtain ⟨indexed,paid,counts⟩ := copy_distributed distributed (f.transport current tables)
    (roots := Array.to_slice (Array.make 1#usize [r.item.body]))
    (by change [r.item.body] ⊆ f.domain; exact List.cons_subset.mpr ⟨held,List.nil_subset _⟩)
    (by change a.program.bodies.val.length + 1 ≤ Usize.max; omega)
    (roomy.reduce (by rw [cost]; exact small)) copy done
  have once : PropertyOwners.Distinct a.program := by
    rw [shape]
    have separate := SourceFields.distinct load stable
    exact separate
  obtain ⟨single,tags⟩ := copied_tags copy access.edges once
  have fill := done.fill
  refine ⟨access.edges,stay,copied_reads copy fixed.2.1 (wrapped_reads good nodes shape),
    fresh,?_,by have := fill.bodies; omega,indexed,by have := fill.members; omega,
    by have := fill.nodes; omega,single,?_,fixed.2.2.1,?_⟩
  case refine_2 =>
    have bound := copy_cost tags done current tables saved tree safe edges
      (fun i j h => locality i (paid i j h)) counts
    rw [old_cost access.edges stay] at bound
    exact bound.trans (Nat.add_le_add (le_refl _) (initial_total input))
  case refine_3 =>
    exact fun k y low hit => fresh_copy done current tables saved tree safe zero' direct
      (fun i j h => locality i (paid i j h)) k y low hit
  intro n need
  obtain ⟨old,_,pair⟩ := traced done current tables saved tree safe housed need
  cases old with
  | body | rest => exact pair.elim
  | row m => exact placed_after copy m n pair

end RustM4.Configured.SourceClauseArrival
