import Proofs.M4.SourceRecordingCarried

/-! No part of a resolved program lies below itself. The loaded program has a
finite depth below its root. A rewritten body leads to loaded parts of the same
body, to new expressions above them and to a short parameter list. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Structural SourceAdmission.SourceBranches
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (Elections)
open SourceScheduledChecks (Stood)

variable {S : graph.Node → Prop} {N : Nat} {g p : graph.Graph} {n : graph.Node} {r : graph.Rows}
  {l : Loaded} {a b : Analysis}

/-- The settlement lists and records only parts of a finite height. -/
theorem recorded {s f k m} (state : Schedule.Settled l a s f k m) :
    (∀ i ∈ s.order.val, Grounded a.program (.Body i)) ∧
      ∀ x ∈ s.levels.val, ∀ n ∈ x.occurrences.val, Grounded a.program (.Expr n) := by
  have actions := Expansion.ParserJobs.source_parser_actions
  obtain ⟨input,⟨old,start⟩,run⟩ := state
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨same,_,_⟩ := SourceScheduledSettlement.opened start
  obtain ⟨rows,_,direct⟩ := loaded_empty input
  have shape : SourceScheduledTables.Shape l.program := ⟨rows,direct⟩
  obtain ⟨_,_,_,_,_,_,_,i,_,_,read,root,_,image,edges,entered⟩ := input
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,_,top,kind,_⟩,⟨_,_,group,other,_⟩,_⟩ :=
    Idle.acquired_catalogue image
  have outside : ∀ b, l.program.bodies.val[l.prelude.owner.val]? = some b ∨
      l.program.bodies.val[l.prelude.math.val]? = some b → b.kind ≠ .Inferred := by
    rintro b (hit | hit)
    · cases Option.some.inj (top.symm.trans hit)
      simp [kind]
    cases Option.some.inj (group.symm.trans hit)
    simp [other]
  have enter : l.root = some i := by
    obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := image
    exact same.trans root
  obtain ⟨_,check,_,views⟩ := first_walk read image edges
  cases Result.ok_injective (check.symm.trans entered.2.2)
  obtain ⟨view,form,all,below,_⟩ := views i enter
  obtain ⟨last,track,_,order,levels⟩ := SourceScheduledSettlement.tracked shape outside
    first.owners form fun j hit => by
      cases Option.some.inj (enter.symm.trans hit)
      obtain ⟨_,_,_,stored⟩ := image.position read enter
      refine ⟨?_,below.mp rfl⟩
      rw [all]
      exact (Host.Storage.within ..).mpr (List.getElem?_eq_some_iff.mp stored).choose
  have kept := Ownership.Settlement.tracks run
  rw [same]
  refine ⟨fun j hit => ?_,fun x hit n use => ?_⟩
  · rw [kept.order,order] at hit
    obtain ⟨here,low⟩ := track.order j hit
    exact grounded_below form low here
  · obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp hit
    have place : (s.levels.val.map Ownership.Settlement.position)[j]? =
        some (Ownership.Settlement.position x) := by
      rw [List.getElem?_map,at_]
      rfl
    rw [kept.levels,List.getElem?_map] at place
    obtain ⟨y,was,eq⟩ := Option.map_eq_some_iff.mp place
    have uses : y.occurrences = x.occurrences := by
      have := congrArg (fun x : scope.Level => x.occurrences) eq
      simpa [Ownership.Settlement.position] using this
    obtain ⟨z,mem,more⟩ : ∃ z ∈ last.levels.val, y.occurrences = z.occurrences := by
      have low : j < last.levels.val.length := by
        rw [levels.length_eq]
        exact (List.getElem?_eq_some_iff.mp was).choose
      have pair := List.forall₂_iff_get.mp levels
      have := pair.2 j low (List.getElem?_eq_some_iff.mp was).choose
      simp only [List.get_eq_getElem] at this
      refine ⟨_,List.getElem_mem low,?_⟩
      rw [← this.2.2.2,(List.getElem?_eq_some_iff.mp was).choose_spec]
    obtain ⟨here,low⟩ := track.uses z mem n (more ▸ uses ▸ use)
    exact grounded_below form low here

private theorem Good.grounded (all : ∀ n, S n → Grounded p (.Expr n)) (good : Good S N Shut p n) :
    Grounded p (.Expr n) := by
  induction good with
  | old mem => exact all _ mem
  | new _ read plain _ parts _ ih =>
    exact grounded_expr read parts ih fun i eq => absurd eq (plain i)

private theorem Row.grounded (all : ∀ n, S n → Grounded p (.Expr n)) (row : Row S N Shut p r)
    (side : Bool) : Grounded p (.Rows r side) := by
  obtain ⟨_,v,read,good⟩ := row
  exact (grounded_rows read).mpr fun x hit => (good x hit).grounded all

/-- The expressions that are finite in both programs. -/
private abbrev Twice (g p : graph.Graph) (n : graph.Node) : Prop :=
  Grounded g (.Expr n) ∧ Grounded p (.Expr n)

private theorem both_closed (G : Longer g p) (n : graph.Node) (both : Twice g p n) :
    n.val < g.nodes.val.length ∧ ∃ e, g.nodes.val[n.val]? = some e ∧
      Fine (Twice g p) g.nodes.val.length Shut g e.term := by
  obtain ⟨one,two⟩ := both
  obtain ⟨e,es,read,parts,below,_⟩ := one.expr
  obtain ⟨e',es',read',parts',below',_⟩ := two.expr
  cases Option.some.inj ((prefix_read G.nodes read).symm.trans read')
  cases Option.some.inj ((children_grow G (fun _ _ => not_false) parts).symm.trans parts')
  exact ⟨(List.getElem?_eq_some_iff.mp read).choose,e,read,fun _ _ => not_false,es,parts,
    fun x hit => .old ⟨below x hit,below' x hit⟩⟩

private theorem both_row (one : Grounded g (.Rows r false)) (two : Grounded p (.Rows r false))
    (G : Longer g p) : Row (Twice g p) N Shut g r := by
  cases one with
  | intro read below =>
    cases read with
    | rows read =>
      have later := (grounded_rows (G.rows _ _ not_false read)).mp two
      exact ⟨not_false,_,read,fun x hit =>
        .old ⟨below (rowEdge x) (List.mem_map_of_mem hit),later x hit⟩⟩

private theorem stable_body (stable : Access.Placement.Stable g p) {i : Nat} {x : graph.Algorithm}
    (read : g.bodies.val[i]? = some x) :
    ∃ y, p.bodies.val[i]? = some y ∧ y.parent = x.parent ∧ y.properties = x.properties ∧
      y.arms = x.arms ∧ y.module = x.module := by
  have at_ := congrArg (·[i]?) stable.fields
  simp only [List.getElem?_map,read,Option.map_some,Option.map_eq_some_iff] at at_
  obtain ⟨y,read',eq⟩ := at_
  have one := congrArg graph.Algorithm.parent eq
  have two := congrArg graph.Algorithm.properties eq
  have three := congrArg graph.Algorithm.arms eq
  have four := congrArg graph.Algorithm.module eq
  exact ⟨y,read',one,two,three,four⟩

private theorem stable_members (stable : Access.Placement.Stable g p) {is ms}
    (rel : List.Forall₂ (memberEdge g) is ms) : List.Forall₂ (memberEdge p) is ms := by
  refine rel.imp fun i e edge => ?_
  obtain ⟨q,x,member,read,rfl⟩ := edge
  obtain ⟨y,read',_,_,_,module⟩ := stable_body stable read
  exact ⟨q,y,by rw [stable.members]; exact member,read',by rw [module]⟩

/-- What is finite in the loaded program is finite in the resolved one. -/
private theorem carried_over {N : Nat} (C : Carried (Twice g p) g.nodes.val.length g p)
    (stable : Access.Placement.Stable g p) (patterns : g.patterns.val <+: p.patterns.val)
    (direct : ∀ x ∈ g.bodies.val, SourceScheduledTables.Direct x)
    (rows : ∃ v, g.rows.val[(0#usize : Usize).val]? = some v ∧ v.val = [])
    (lists : ∃ v, g.patterns.val[(0#usize : Usize).val]? = some v ∧ v.val = [])
    (sized : Host.Storage.Addressed p N) {x : Part} (G : Grounded g x) : Grounded p x := by
  have zero : ∃ v, p.patterns.val[(0#usize : Usize).val]? = some v ∧ v.val = [] := by
    obtain ⟨v,read,empty⟩ := lists
    exact ⟨v,prefix_read patterns read,empty⟩
  have good {n} : Good (Twice g p) g.nodes.val.length Shut p n → Grounded p (.Expr n) :=
    Good.grounded fun _ both => both.2
  have row {r side} : Row (Twice g p) g.nodes.val.length Shut p r → Grounded p (.Rows r side) :=
    fun row => row.grounded (fun _ both => both.2) side
  induction G with
  | @intro x xs read below ih =>
    cases read with
    | @body i y ms read rel small =>
      obtain ⟨z,read',parent,properties,arms,_⟩ := stable_body stable read
      have mem := List.mem_of_getElem? read'
      have inside (e) (hit : e ∈ contents y ms) : e ∈ bodyEdges y ms false := by
        simp only [bodyEdges,Bool.false_eq_true,↓reduceIte,List.mem_append]
        exact .inr hit
      have open_ : bare (.Rows y.opens false) ∈ bodyEdges y ms false := inside _ (.head _)
      have opens := both_row (N := g.nodes.val.length) (below _ open_) (ih _ open_) C.longer
      refine .intro (.body read' (properties ▸ stable_members stable rel) ?_) ?_
      · have one := sized.room.arms z mem
        have two := Host.Storage.small_payload z
        have three := rel.length_eq
        rw [← properties] at three
        simp only [contents,List.length_cons,List.length_append]
        omega
      intro e hit
      simp only [bodyEdges,Bool.false_eq_true,↓reduceIte,contents,List.mem_append,List.mem_cons] at hit
      rcases hit with hit | rfl | hit | hit
      · refine ih e ?_
        simp only [bodyEdges,Bool.false_eq_true,↓reduceIte,List.mem_append]
        left
        simpa [parents,parent] using hit
      · exact row (C.opens i.val y z read read' opens)
      · exact ih e (inside e (by simp [contents,hit]))
      have direct := direct y (List.mem_of_getElem? read)
      have sound (kind : y.kind ≠ .Family) : Sound (Twice g p) g.nodes.val.length g y := by
        refine ⟨opens,?_,fun n a b eq => absurd eq (direct.2 n a b)⟩
        have mem : bare (.Rows y.output false) ∈ bodyEdges y ms false := by
          refine inside _ ?_
          cases form : y.kind with
          | Alias n a b => exact absurd form (direct.2 n a b)
          | Family => exact absurd form kind
          | _ => simp [contents,payload,form]
        exact both_row (below _ mem) (ih _ mem) C.longer
      have whole : Sound (Twice g p) g.nodes.val.length p z := by
        refine C.sound i.val y z read read' ?_
        by_cases kind : y.kind = .Family
        · refine ⟨opens,?_,fun n a b eq => absurd eq (direct.2 n a b)⟩
          obtain ⟨v,at_,empty⟩ := rows
          rw [direct.1 kind]
          exact ⟨not_false,v,at_,by rw [empty]; nofun⟩
        · exact sound kind
      obtain ⟨v,ys,list,flat,_⟩ := C.lists z mem
      have parameters : Grounded p (.Patterns z.parameters) := grounded_patterns zero list flat
      cases kind : z.kind
      case Alias n a b =>
        simp only [payload,kind,List.mem_singleton] at hit
        subst hit
        exact good (whole.target n a b kind)
      case Family =>
        have same : y.kind = .Family := by
          rcases C.kinds i.val y z read read' with eq | ⟨_,_,_,eq⟩
          · rw [← eq]
            exact kind
          · rw [kind] at eq
            cases eq
        refine ih e (inside e ?_)
        simp only [payload,kind] at hit
        simp only [contents,payload,same,List.mem_cons,List.mem_append]
        exact .inr (.inr (arms ▸ hit))
      all_goals
        simp only [payload,kind,List.mem_cons,List.not_mem_nil,or_false] at hit
        rcases hit with rfl | rfl
        · exact row whole.output
        · exact parameters
    | @level i w y ms at_ read rel small =>
      obtain ⟨z,read',parent,properties,_,_⟩ := stable_body stable read
      have mem := List.mem_of_getElem? read'
      have inside (e) (hit : e ∈ levelContents y ms) : e ∈ levelEdges y ms false := by
        simp only [levelEdges,Bool.false_eq_true,↓reduceIte,List.mem_append]
        exact .inr hit
      have open_ : bare (.Rows y.opens false) ∈ levelEdges y ms false := inside _ (.head _)
      have opens := both_row (N := g.nodes.val.length) (below _ open_) (ih _ open_) C.longer
      refine .intro (.level (by rw [stable.levels]; exact at_) read'
        (properties ▸ stable_members stable rel) small) ?_
      intro e hit
      simp only [levelEdges,Bool.false_eq_true,↓reduceIte,levelContents,List.mem_append,
        List.mem_cons] at hit
      rcases hit with hit | rfl | hit
      · refine ih e ?_
        simp only [levelEdges,Bool.false_eq_true,↓reduceIte,List.mem_append]
        left
        simpa [parents,parent] using hit
      · exact row (C.opens w.view.val y z read read' opens)
      · exact ih e (inside e (by simp [levelContents,hit]))
    | expr read parts =>
      exact .intro (.expr (prefix_read C.longer.nodes read)
        (children_grow C.longer (fun _ _ => not_false) parts)) ih
    | rows read => exact .intro (.rows (C.longer.rows _ _ not_false read)) ih
    | patterns read => exact .intro (.patterns (prefix_read patterns read)) ih
    | head => exact .intro .head ih

/-- What is finite in the loaded program is finite in the resolved program. -/
theorem source_carried (wide : Usize.max ≠ 4294967295) (narrow : NarrowRoom) (few : FallbackRoom)
    (elect : Elections) (short : Shortened) (state : Stood l a b) {x : Part}
    (G : Grounded a.program x) : Grounded b.program x := by
  obtain ⟨old,start⟩ := state.start
  obtain ⟨k,m,g,t,h,c,n,e,o,R⟩ :=
    reached wide narrow few elect state.input start state.run state.clear
  obtain ⟨rows,lists,direct⟩ := loaded_empty state.input
  have same := state.origin.1
  rw [← same] at rows lists direct
  have longer : Longer a.program b.program :=
    ⟨R.nodes,R.links,fun _ _ _ read => prefix_read R.rows read,R.rows.length_le⟩
  have C := R.carried short elect (both_closed longer) fun x hit n use =>
    ((recorded R.stages.toSettled).2 x hit n use).stored
  exact carried_over C R.stable R.patterns direct rows lists state.sized.addressed G

/-- The listed bodies and the recorded expressions are finite in the resolved program. -/
theorem source_grounded (wide : Usize.max ≠ 4294967295) (narrow : NarrowRoom)
    (few : FallbackRoom) (elect : Elections) (short : Shortened) (state : Stood l a b) :
    (∀ i ∈ b.scopes.order.val, Grounded b.program (.Body i)) ∧
      ∀ x ∈ b.scopes.levels.val, ∀ n ∈ x.occurrences.val, Grounded b.program (.Expr n) := by
  obtain ⟨old,start⟩ := state.start
  obtain ⟨k,m,g,t,h,c,n,e,o,R⟩ :=
    reached wide narrow few elect state.input start state.run state.clear
  obtain ⟨order,uses⟩ := recorded R.stages.toSettled
  have over {x} := source_carried wide narrow few elect short state (x := x)
  exact ⟨fun i hit => over (order i hit),fun x hit n use => over (uses x hit n use)⟩

/-- No part of the resolved program lies below itself. -/
theorem source_resolved_depth (wide : Usize.max ≠ 4294967295) (narrow : NarrowRoom)
    (few : FallbackRoom) (elect : Elections) (short : Shortened) (state : Stood l a b) :
    Founded b.scopes b.program := by
  obtain ⟨d,_,form,_,all,_⟩ := state.sized.addressed.profile .Source
  obtain ⟨order,uses⟩ := source_grounded wide narrow few elect short state
  exact founded form all order uses

end RustM4.Configured.SourceRecording
