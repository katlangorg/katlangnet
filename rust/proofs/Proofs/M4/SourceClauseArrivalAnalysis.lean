import Proofs.M4.SourceClauseArrivalRewrite
import Proofs.M4.SourceClauseArrivalText

/-! Connect the width argument to the accepted return. The scope test
refers to the old ingress flags, also after settlement and completion. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas Aeneas.Std Result katlang_kernel RustM3.Projection Access.Root
open SourceAdmission SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion
open SourceEntering SourceRecording Ownership

private theorem parent_at {s t : scope.Scopes} (track : Settlement.Tracks t s) (i) :
    hasParent s i ↔ hasParent t i := by
  have same := congrArg (·[i.val]?) track.levels
  simp only [List.getElem?_map] at same
  unfold hasParent
  cases x : s.levels.val[i.val]? <;> cases y : t.levels.val[i.val]? <;> rw [x,y] at same
  · cases same
  · cases same
  have eq := congrArg scope.Level.ingress (Option.some.inj same)
  simp only [Settlement.position] at eq
  simp [eq]

private theorem order_empty {c : signature.Selection} (start : signature.Selection.empty = .ok c) :
    c.system.order.val = [] := by
  simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,
    catalog.Catalog.new,bind_ok] at start
  cases Result.ok_injective start
  rfl

structure Analyzed (l : Loaded) (a : Analysis) : Prop where
  input : Schedule.Input l
  patterns : l.program.patterns.val <+: a.program.patterns.val
  same : Clauses.CopyWalk.BodyLists l.program a.program
  cost : Prices (hasParent a.scopes) l.program a.program
  listed : ∀ y ∈ a.program.bodies.val, ¬DeclaredHead l.program y.parameters →
    ∃ i ∈ a.scopes.order.val, a.program.bodies.val[i.val]? = some y ∧
      ∃ ps, NamesAt a.program y.parameters ps
  free : ∀ i, hasParent a.scopes i → ¬Access.Placement.Holder l.program i.val
  original : ∃ s, scope.build l.program l.prelude l.root = .ok s ∧
    ∀ i, hasParent a.scopes i ↔ hasParent s i

private theorem stamp {g h v : graph.Graph} {O}
    (p : Prices O g h) (stamp : Access.Placement.Stamped h v)
    (rows : h.rows = v.rows) : Prices O g v := by
  constructor
  intro i x read
  obtain ⟨y,hit,kind,left,right⟩ := p.body i x read
  have fields := congrArg (·[i.val]?) stamp.fields
  simp only [List.getElem?_map,hit,Option.map_some] at fields
  obtain ⟨z,at_,eq⟩ := Option.map_eq_some_iff.mp fields
  have first : z.opens = y.opens := (congrArg (·.opens) eq :)
  have last : z.output = y.output := (congrArg (·.output) eq :)
  have keep : ∀ (j : Nat) w, h.rows.val[j]? = some w → v.rows.val[j]? = some w := by rw [rows]; simp
  have param : z.parameters = y.parameters := (congrArg graph.Algorithm.parameters eq :)
  have tag : z.kind = y.kind := (congrArg graph.Algorithm.kind eq :)
  refine ⟨z,at_,fun h => ⟨tag.trans (kind h).1,param.trans (kind h).2⟩,?_,?_⟩
  · rw [first]
    exact left.keep keep
  rw [last]
  exact right.keep keep

private theorem index_of {g : graph.Graph} {j} (low : j < g.bodies.val.length) :
    ∃ i : Usize, i.val = j :=
  ⟨Usize.ofNatCore j (by have := g.bodies.property; scalar_tac),by simp⟩

theorem analyzed (facts : SourceScheduledChecks.Standings) {t cap profile ops policy table}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table)) {a : Analysis}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (admitted : a.admission = some .Admitted) {l}
    (load : acquire t a.document profile ops policy (some table) = .ok l) : Analyzed l a := by
  have actions := ParserJobs.source_parser_actions
  have read := (Route.entry call legal).1
  obtain ⟨_,_,_,b,_,_,_,again,pass,ok,pub,root,_,_,_,check⟩ := Access.source_entry call admitted
  cases Result.ok_injective (again.symm.trans load)
  obtain ⟨_,_,_,_,eq,_⟩ := Route.on_root pub ok root
  have document : a.document = b.document := by rw [eq]
  have scopes : a.scopes = b.scopes := by rw [eq]
  rw [document] at read
  have input := passes_input fit legal read (by rw [← document]; exact load) pass ok
  obtain ⟨x,r,d,P⟩ := SourceRecording.passed actions input pass ok
  obtain ⟨old,start⟩ := P.start
  have state : SourceScheduledChecks.Stamped l x r d b.program :=
    ⟨⟨input,P.start,P.run,P.trace.clear,facts _ input _ old start _ P.run P.trace.clear⟩,P.stamped⟩
  obtain ⟨k,budget,m,g,h,charged,initial,log,last,settle,_,extend,detect,choose,new,steps,_⟩ :=
    P.trace.stages
  have settled : Schedule.Settled l x r.scopes r.facts k budget := ⟨input,P.start,settle⟩
  have track := (Settlement.updates settle).tracks (.refl _)
  obtain ⟨_,cover,whole⟩ := state.covered
  cases Result.ok_injective (cover.symm.trans P.covered)
  have parents : hasParent a.scopes = hasParent r.scopes := by
    funext i
    unfold hasParent
    rw [scopes,show b.scopes.levels = r.scopes.levels by rw [whole.frame]]
  obtain ⟨_,_,_,_,_,begun,_,_,empty,_⟩ := Access.inspected pass
  cases Result.ok_injective (start.symm.trans begun)
  obtain ⟨_,_,initial',first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (initial'.symm.trans start)
  obtain ⟨same,_,built⟩ := SourceScheduledSettlement.opened start
  have edges : Edges x.program := by
    rw [same]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,links,_⟩ := input
    exact links
  have frame := (Access.admission_frame check).2.2.1
  have slots := Schedule.identity_storage P.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  have ground := state.facts.ground
  have low : ∀ l ∈ r.scopes.levels.val, ∀ n ∈ l.occurrences.val,
      n.val < x.program.nodes.val.length := by
    intro l mem n hit
    exact (ground.occurrences l mem n hit).low
  obtain ⟨⟨v0,at0,empty0⟩,_⟩ := loaded_empty input
  rw [← same] at at0
  have zero : ∀ N g, Longer x.program g → Row (fun _ => False) N Shut g 0#usize :=
    fun N g w => ⟨not_false,v0,w.rows _ _ not_false at0,by rw [empty0]; nofun⟩
  have P0 : Sited (fun _ => False) x.program.nodes.val.length Shut x.program x.map := by
    have blank := SourceScheduledRewriting.blank_map input start
    refine ⟨le_rfl,nofun,nofun,fun i p read => ?_⟩
    unfold overlay.Map.empty at blank
    obtain ⟨_,_,blank⟩ := returned blank
    rw [← Result.ok_injective blank] at read
    simp at read
  have one := detected_pass (P0.extend extend) (zero _ _ (.refl _)) low detect
  -- Selection.
  obtain ⟨nodes,rows,links,filled⟩ := selection_same choose ((prior% SourceEnteringTables Configured.SourceEntering.empty_rows) empty)
  have mid : Longer g h := ⟨by rw [nodes],by rw [links],fun _ _ _ read => by rwa [rows],by rw [rows]⟩
  -- Rewriting.
  have P1 := one.placed.grow mid.any
  have P2 : Sited (fun _ => False) h.nodes.val.length Shut h m :=
    ⟨le_rfl,nofun,nofun,fun n p read => ⟨nofun,fun late => (P1.outs n p read).2 (P1.size.trans late)⟩⟩

  have firstPaid := detection (O := fun i => i ∈ r.scopes.order.val) (P0.extend extend) (zero _ _ (.refl _))
    low (fun _ h => h) (Prices.start edges) detect
  obtain ⟨bs,sub⟩ := Selection.fields (Selection.branching settled) (order_empty empty) choose
  have selected := firstPaid.keep bs (fun _ _ => mid.rows _ _ not_false)
  have entered : ∀ i ∈ r.scopes.order.val, hasParent r.scopes i := by
    intro i hit
    exact (parent_at track i).mp ((SourceScheduledRewriting.housed first.owners).taken i
      (track.order ▸ hit))
  have no : Priced h 0#usize 0 := ⟨v0,(one.longer.trans mid).rows _ _ not_false at0,
    by rw [empty0]; exact Nat.le_refl _⟩
  have done := rewriting P2 (zero _ _ (one.longer.trans mid)) no
    (by rw [nodes]; exact filled) (fun _ hit => sub hit) selected new steps
  have booked := stamp done (Access.Placement.identity_stamp P.stamped) slots.2.1
  have saved := Access.Placement.checked pass ok
  have work : Prices (fun i => i ∈ r.scopes.order.val) l.program a.program := by
    rw [frame,← same]
    exact booked.keep rfl (fun _ _ h => h)
  refine ⟨input,?_,?_,work.weaken ?_,?_,?_,x.scopes,built,fun i => ?_⟩
  · rw [frame]
    change l.program.patterns.val <+: b.program.patterns.val
    rw [← slots.2.2.1,← same]
    exact state.facts.patterns
  · rw [frame]
    exact ⟨saved.members,saved.fields⟩
  · rwa [parents]
  · intro y mem changed
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
    have low := (List.getElem?_eq_some_iff.mp at_).choose
    obtain ⟨i,rfl⟩ := index_of (g := a.program) low
    have site : b.program.bodies.val[i.val]? = some y := by rw [frame] at at_; exact at_
    have early := congrArg (·[i.val]?) saved.fields
    simp only [List.getElem?_map,site,Option.map_some] at early
    obtain ⟨z,readZ,_⟩ := Option.map_eq_some_iff.mp early.symm
    obtain ⟨_,atY,old,_,_⟩ := work.body i z readZ
    cases Option.some.inj (atY.symm.trans at_)
    have hit : i ∈ r.scopes.order.val := by
      by_contra absent
      exact changed ⟨z,List.mem_of_getElem? readZ,.inl (old absent).2.symm⟩
    obtain ⟨_,all,_⟩ := state.lists
    obtain ⟨_,v,ys,readY,readV,tree,_⟩ := all i hit
    cases Option.some.inj (readY.symm.trans site)
    refine ⟨i,by rw [scopes,whole.frame]; exact hit,at_,ys,?_⟩
    exact extend_heads (g := b.program) (r := a.program) (by rw [frame]) ⟨v,readV,tree⟩
  · rw [parents,← same]
    intro i hit held
    obtain ⟨l,at_,used⟩ := hit
    exact used ((SourceSettling.settled_forest settled edges.members).1.unused _ _ at_ held).1
  rw [parents]
  exact (parent_at track i).symm

end RustM4.Configured.SourceClauseArrival
