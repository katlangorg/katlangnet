import Proofs.M4.SourceFinalSurveyDefs
import Proofs.M4.SourceFinalSurveyReturned

/-! A complete rewrite went through selection and preparation, with a
clean meter at both calls. Capture the returned values of these calls
before using the bounds proved for the selecting pass. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas.Std katlang_kernel RustM2
open SourceAdmission.SourceBranches.Expansion
open SourceScheduledRewriting (Chained Under Falls)

/-- The selected graph and tables at the entry to preparation, together
with the actual preparation and rewrite that produced `b`. -/
structure Run (b : Analysis) where
  loaded : Loaded
  first : Analysis
  layers : «structure».solve.Layers
  meter : budget.Meter
  detected : graph.Graph
  map : overlay.Map
  ready : graph.Graph
  choice : signature.Selection
  clock : budget.Meter
  picked : graph.Graph
  finished : signature.Selection
  charged : budget.Meter
  exit : budget.Meter
  mapped : Schedule.Mapped loaded first b.scopes b.facts layers meter detected map
  empty : signature.Selection.empty = .ok first.selection
  clean : meter.failure = none
  select : ∃ c y g m d,
    signature.Selection.reopen first.selection detected = .ok c ∧
    signature.equations.System.analyze c.system detected b.scopes b.facts meter = .ok (y,g,m) ∧
    signature.Selection.prepare {c with system := y} = .ok d ∧ m.failure = none ∧
    signature.select.Selection.select d g b.scopes b.facts map m = .ok (choice,ready,clock)
  prepare : signature.prepare_rewrite ready b.scopes b.facts map choice clock =
    .ok (picked,finished,charged)
  result : b.selection = {finished with finished := true}
  complete : b.rewrites.complete = true
  rewrite : rewrite.apply picked map b.scopes b.facts b.selection charged =
    .ok (b.rewrites,b.program,b.map,exit)

variable {a b : Analysis} {l : Loaded}

private theorem run_exists (input : Schedule.Input l) {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root))
    (route : Applied.Reported a l.root b) (active : b.rewrites.complete = true)
    (empty : signature.Selection.empty = .ok a.selection) : Nonempty (Run b) := by
  obtain ⟨exit,_,_,trace,_,_,_,_,_,k,m,t,g,h,n,x,settle,extend,detect,call,applyStep⟩ := route
  have done : b.selection.finished = true := trace.finished
  have accepted : Lifting.blocked b.selection 0#usize = false := trace.accepted
  have settled : b.facts.settled = true := trace.settled
  unfold signature.complete at call
  obtain ⟨c,one,call⟩ := returned call
  have idle := (SourceReplaying.reopened_fields one).2.2.2.1
  rw [settled,ite_eq_left rfl] at call
  dsimp only at call
  split at call
  · have eq := congrArg (fun z => z.2.1.finished) (Result.ok_injective call)
    exact absurd (eq.symm.trans idle) (by rw [done]; decide)
  next ok =>
  have clean : m.failure = none := by
    cases bad : m.failure with
    | none => rfl
    | some _ => simp [core.option.Option.is_some,bad] at ok
  have mapped : Schedule.Mapped l a b.scopes b.facts k m g t :=
    ⟨⟨input,⟨_,start⟩,settle⟩,x,extend,fun _ => detect,fun bad => (bad clean).elim⟩
  obtain ⟨⟨y,g1,m1⟩,two,call⟩ := returned call
  obtain ⟨d,three,call⟩ := returned call
  obtain ⟨⟨p,z,u⟩,phase,last⟩ := returned call
  obtain ⟨rfl,same⟩ := Prod.mk.inj (Result.ok_injective last)
  obtain ⟨result,rfl⟩ := Prod.mk.inj same
  rw [← result] at done accepted
  have clear : u.failure = none := by
    cases bad : u.failure with
    | none => rfl
    | some _ => simp [core.option.Option.is_none,bad] at done
  have final : b.selection = {z with finished := true} := by
    rw [← result,clear]; rfl
  split at phase
  swap
  · rename_i off
    cases Result.ok_injective phase
    simp [core.option.Option.is_none,clear] at off
  rename_i on
  have fresh : m1.failure = none := by
    cases bad : m1.failure with
    | none => rfl
    | some _ => simp [core.option.Option.is_none,bad] at on
  obtain ⟨⟨e,g2,m2⟩,select,phase⟩ := returned phase
  obtain ⟨flag,asked,phase⟩ := returned phase
  cases flag with
  | true =>
    simp only [↓reduceIte] at phase
    cases Result.ok_injective phase
    rw [Lifting.refusal_range] at asked
    have barred : Lifting.blocked z 0#usize = true := Result.ok_injective asked
    exact absurd barred (by rw [show Lifting.blocked z 0#usize = false from accepted]; decide)
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at phase
    split at phase
    · exact ⟨⟨l,a,k,m,g,t,g2,e,m2,p,z,u,exit,mapped,empty,clean,
        ⟨c,y,g1,m1,d,one,two,three,fresh,select⟩,phase,final,active,applyStep⟩⟩
    rename_i failed
    cases Result.ok_injective phase
    simp [core.option.Option.is_none,clear] at failed

/-- All the calls here are those of the production resolution. -/
theorem source_root_run : FromRoot fun b => Nonempty (Run b) := by
  intro t cap profile ops policy inputs fit within d l a first original root staged
    read rooted load call _ start step _ trace same active
  subst root
  obtain ⟨_,_,_,_,_,_,get,take,entry,solve,_,rwrt,_,_,_,_,empty,_⟩ := Applied.receipt call within
  cases Result.ok_injective (get.symm.trans read)
  cases Result.ok_injective (take.symm.trans load)
  obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective (entry.symm.trans start))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
  cases Result.ok_injective (solve.symm.trans step)
  obtain ⟨docs,blocked,live⟩ := ParserJobs.source_documents
  obtain ⟨image,edges⟩ := (SourceAdmission.SourceBranches.Expansion.start docs blocked live).addresses
    read fit within rooted load
  obtain ⟨i,head⟩ := Option.ne_none_iff_exists'.mp rooted
  exact run_exists ⟨_,_,_,_,_,_,_,i,fit,within,read,head,load,image,edges,
    passed_entry read within load call (by rw [rwrt]; exact active)⟩ start trace active empty
theorem Run.selected (x : Run b) :
    SourceChoosing.Adds x.detected x.ready ∧ Heads x.choice x.ready := by
  obtain ⟨_,_,_,_,_,one,two,three,clean,select⟩ := x.select
  exact selected_tables x.mapped x.clean x.empty one two three clean select

theorem extended {g h} (adds : SourceChoosing.Adds g h) : Under g h := by
  obtain ⟨ps,rfl⟩ : ∃ ps, h = {g with patterns := ps} := ⟨_,adds.program⟩
  exact ⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,adds.patterns⟩

private theorem chained {g : graph.Graph} (rank : Falls g)
    (terms : ∀ e ∈ g.nodes.val, Host.Storage.TermAddress g g.bodies.val.length e.term) :
    Chained g.nodes.val := by
  obtain ⟨height,down⟩ := rank
  refine ⟨height,fun i e q w z f read dot => ⟨?_,down i e q w z f read dot⟩⟩
  have term := terms e (List.mem_of_getElem? read)
  rw [dot] at term
  cases term with
  | ordinary ok => exact ok.1

theorem Run.prefix (x : Run b) {g : graph.Graph} {t : overlay.Map}
    (keep : Under x.detected g) : Prefix x.first g ⟨b.scopes,b.facts,t⟩ := by
  have prior := x.mapped.toSettled
  have firm := source_settled_facts prior x.clean
  have terms := (SourceFinalSurvey.ready prior x.clean).named
  have plain := (SourceReachedSettlement.Marks.input_ledger ParserJobs.source_parser_actions
    prior.input).1
  obtain ⟨_,opened⟩ := prior.start
  rw [← (SourceScheduledSettlement.opened opened).1] at plain
  have kept := (detected_under x.mapped x.clean).trans keep
  exact ⟨firm,kept.stable,kept.nodes,terms,plain⟩

theorem Run.before (x : Run b) :
    Receivers x.first x.detected ⟨b.scopes,b.facts,x.map⟩ := by
  have found := detected_of x.mapped x.clean
  have ground := (source_settled_facts x.mapped.toSettled x.clean).ground
  refine ⟨found.places,?_,chained (detected_falls x.mapped x.clean)
    (detected_inside x.mapped x.clean).terms⟩
  intro p hit n orig
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp hit
  rcases found.origins i p get n orig with ⟨rfl,low⟩ | ⟨l,atL,used⟩
  · exact low
  · exact (ground.occurrences l atL n used).low

private theorem group_after {g h : graph.Graph} (keep : g.patterns.val <+: h.patterns.val) {p xs} (old : Roles.Group g p xs) :
    Roles.Group h p xs := by
  obtain ⟨⟨v,read,walk⟩,size⟩ := old
  have same : ∀ (i : Nat) w, g.patterns.val[i]? = some w → h.patterns.val[i]? = some w := by
    intro i w get
    obtain ⟨_,eq⟩ := keep
    rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose,get]
  exact ⟨⟨v,same _ _ read,SourceChoosing.along same walk⟩,size⟩

/-- Only the stored lists at published addresses matter to the queries. -/
theorem Heads.after {c g h} (heads : Heads c g) (stable : Access.Placement.Stable g h)
    (keep : g.patterns.val <+: h.patterns.val) : Heads c h := by
  refine ⟨heads.signatures.trans stable.fixed.length.symm,heads.equations,?_,?_,?_⟩
  · intro p hit
    obtain ⟨xs,walk⟩ := heads.external p hit
    exact ⟨xs,group_after (g := g) (h := h) keep walk⟩
  · intro e hit
    obtain ⟨xs,walk⟩ := heads.own e hit
    exact ⟨xs,group_after (g := g) (h := h) keep walk⟩
  · intro a hit
    obtain ⟨xs,walk⟩ := heads.answers a hit
    exact ⟨xs,group_after (g := g) (h := h) keep walk⟩

end RustM4.Configured.SourceFinalSurvey
