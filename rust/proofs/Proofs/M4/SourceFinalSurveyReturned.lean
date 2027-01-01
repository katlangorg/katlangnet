import Proofs.M4.SourceFinalSurveyOrder
import Proofs.M4.SourceFinalSurveyQueries
import Proofs.M4.SourceReplayingLimits
import Proofs.M4.SourceSettlingFalling

/-! The selection lemmas pass two counter estimates through to settlement.
Replace their calls to that pass by the facts about returned calls proved
above. Keep the existing proofs of the bounds on words, tree sizes, and
list expansions, including their auxiliary lemmas. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas.Std katlang_kernel
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceSettling (Placed)
open SourceChoosing (World Planted)
open SourceSelecting (Branching)
open SourceScheduledRewriting (Detected Under Inside Falls DetectedTrees)

open Lean Elab Tactic Meta in
/-- Specialize an existing proof to returned calls. Each named replacement
has the same short name and arguments as the corresponding lemma in the
proof, omitting only the room estimates. Require that both estimates have
disappeared, and typecheck the resulting term before using it. -/
local elab "on_return " src:ident " [" replacements:ident,* "]" : tactic => withMainContext do
  let info ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo src)
  let some proof := info.value? true | throwError "expected a proof"
  let mut rules := #[]
  for id in replacements.getElems do
    let dest ← realizeGlobalConstNoOverloadWithInfo id
    let #[old] := proof.getUsedConstants.filter (fun n => n.getPrefix ++ id.getId == n)
      | throwError "expected one call to {id} in {src}"
    rules := rules.push (old, dest)
  let result ← forallTelescope info.type fun args _ => do
    let removed ← args.filterM fun x => do
      let ty ← inferType x
      return ty.isConstOf ``NarrowRoom || ty.isConstOf ``FallbackRoom
    let body := (mkAppN proof args).headBeta
    let term := body.replace fun e => do
      guard e.isApp
      guard (removed.contains e.appArg!)
      let .const decl _ := e.getAppFn | none
      let some (_,dest) := rules.find? (fun p => p.1 == decl) | none
      return mkAppN (mkConst dest) (e.getAppArgs.filter fun x => !removed.contains x)
    for x in removed do
      if term.containsFVar x.fvarId! then throwError "unresolved room estimate in {src}"
    mkLambdaFVars (args.filter fun x => !removed.contains x) term
  check result
  closeMainGoalUsing `on_return fun goal _ => do
    unless ← isDefEq (← inferType result) goal do throwError "result does not match the goal"
    return result

private theorem ended {s : scope.Scopes} {f : «structure».Facts} {l : Loaded} {a : Analysis}
    {k : «structure».solve.Layers} {m : budget.Meter} (state : Schedule.Settled l a s f k m)
    (clean : m.failure = none) : SourceScheduledRewriting.Ended a.program a.scopes s f :=
  (settled state clean).1

theorem ready : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter}, Schedule.Settled l a s f k m →
    m.failure = none → SourceScheduledRewriting.Ready a.program a.scopes s f := by
  on_return SourceScheduledRewriting.ready [ended]

private theorem source_scope_tree : ∀ {s : scope.Scopes} {l : Loaded} {a : Analysis}
    {f : «structure».Facts} {k : «structure».solve.Layers} {m : budget.Meter},
    Schedule.Settled l a s f k m → m.failure = none → Branching s := by
  on_return SourceSelecting.source_scope_tree []

private theorem settled_slim {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} (state : Schedule.Settled l a s f k m)
    (clean : m.failure = none) : SourceSettling.Slim f ∧ f.prelude = l.prelude :=
  (settled state clean).2

private theorem settled_supplied : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter}, Schedule.Settled l a s f k m →
    m.failure = none → SourceScheduledChecks.Supplied f := by
  on_return SourceSettling.settled_supplied [settled_slim]

theorem source_settled_facts : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter}, Schedule.Settled l a s f k m →
    m.failure = none → SourceSettling.Firm a s f := by
  on_return SourceSettling.source_settled_facts [ready, settled_slim, settled_supplied]

theorem detected_of : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map},
    Schedule.Mapped l a s f k m g t → m.failure = none → Detected a s g t := by
  on_return SourceScheduledRewriting.detected_of [ready]

private theorem settled_ready : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter}, Schedule.Settled l a s f k m →
    m.failure = none → SourceSettling.Ready a.program s := by
  on_return SourceSettling.settled_ready [ready]

open SourceSettling (Paid settled_built settled_forest begin_fields priced_rows)

private theorem settled_prices {l : Loaded} {a : Analysis} {s f k m}
    (state : Schedule.Settled l a s f k m) (clean : m.failure = none) :
    ∃ w : graph.Node → Nat,
      (∀ l ∈ s.levels.val, ∀ r ∈ l.written.val, Paid a.program (w r.value) r.value) ∧
      (s.levels.val.map fun l => (l.written.val.map fun r => w r.value).sum).sum ≤ 134217728 := by
  have base := ready state clean
  obtain ⟨bodies,nodes,side,up,write,part,built,_⟩ := settled_built state
  obtain ⟨form,_,listed,once⟩ := settled_forest state base.known.ground.members
  have actions := RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  obtain ⟨_,start⟩ := state.start
  obtain ⟨same,_,_⟩ := begin_fields start
  have ledger := SourceReachedSettlement.Marks.input_ledger actions state.input
  rw [← same] at ledger
  obtain ⟨w,paid,total⟩ := priced_rows part ledger.1 listed once built form
  refine ⟨w,paid,?_⟩
  have units := base.counts.1
  unfold HostRules.nodeUnits at units
  have sums : ∀ ls : List scope.Level,
      (ls.map fun l => (l.written.val.map fun r => w r.value).sum).sum =
        ((ls.flatMap fun l => l.written.val.map (·.value)).map w).sum := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,ih,
        List.map_map]
      rfl
  rw [sums]
  omega

private theorem source_detected_trees : DetectedTrees := by
  on_return SourceSettling.source_detected_trees [settled_prices, settled_ready]

theorem detected_under : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map},
    Schedule.Mapped l a s f k m g t → m.failure = none → Under a.program g := by
  on_return SourceSettling.detected_under [detected_of]

theorem detected_inside : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map},
    Schedule.Mapped l a s f k m g t → m.failure = none → Inside g := by
  on_return SourceSettling.detected_inside [ready]

theorem detected_falls : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map},
    Schedule.Mapped l a s f k m g t → m.failure = none → Falls g := by
  on_return SourceSettling.detected_falls [ready]

private theorem source_selection_world : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map},
    Schedule.Mapped l a s f k m g t → m.failure = none → World g s f t (Placed s) := by
  on_return SourceSettling.source_selection_world [ready, detected_under, detected_inside]

private theorem source_selection_rows : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map},
    Schedule.Mapped l a s f k m g t → m.failure = none → ∃ W, Planted g s t (Placed s) W := by
  on_return SourceSettling.source_selection_rows [source_detected_trees, detected_of]

private theorem source_selection_bodies : ∀ {g : graph.Graph} {s : scope.Scopes} {l : Loaded} {a : Analysis}
    {f : «structure».Facts} {k : «structure».solve.Layers} {m : budget.Meter} {t : overlay.Map},
    Schedule.Mapped l a s f k m g t → m.failure = none →
    ∃ D, SourceChoosing.Furnished g s t (Placed s) D 1342177280 := by
  on_return SourceSettling.source_selection_bodies
    [ready, detected_under, detected_inside, source_selection_world, source_selection_rows]

private theorem source_detected_lists : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map},
    Schedule.Mapped l a s f k m g t → m.failure = none →
    (∀ v ∈ g.patterns.val, ∃ ys, Patterns.Expansion g v.val ys ∧ ys.length ≤ 134217728) ∧
    (g.patterns.val.map fun v => v.val.length).sum ≤ 150994944 := by
  on_return SourceSettling.source_detected_lists [detected_of, ended, settled_ready]

private theorem source_settled_names : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter}, Schedule.Settled l a s f k m →
    m.failure = none → ∀ id ∈ s.order.val, ∀ n o, scope.Scopes.binding s id n = .ok (some o) →
      o.capture.name.val < a.program.names.words.val.length := by
  on_return SourceLocating.source_settled_names []

private theorem source_detected_handles : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map},
    Schedule.Mapped l a s f k m g t → m.failure = none → Schedule.Handles g := by
  on_return SourceReplaying.source_detected_handles [ready, source_settled_names]

private theorem source_detected_words : ∀ {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map},
    Schedule.Mapped l a s f k m g t → m.failure = none → g.names.words.val.length < Usize.max := by
  on_return SourceReplaying.source_detected_words [detected_under]

open Aeneas Result RustM2
open SourceChoosing SourceSelecting SourceSealing SourceScheduledSettlement
open SourceReplaying (settled_paid source_settled_limits empty_fields)
open SourceScheduledRewriting (blank_map)

private theorem Heads.of_good {g c} (good : SourceChoosing.Good g c)
    {k : Nat} (small : k < Usize.max)
    (finite : ∀ v ∈ g.patterns.val, ∃ xs, Patterns.Expansion g v.val xs ∧ xs.length ≤ k) :
    Heads c g := by
  refine .of_bounds good.system.signatures good.system.known (fun e hit => (good.system.owners e hit).2)
    (fun x hit => (good.answers x hit).2) ?_
  intro v hit
  obtain ⟨xs,walk,size⟩ := finite v hit
  exact ⟨xs,walk,Nat.lt_of_le_of_lt size small⟩

/-- The selected answers are stored on either word size. Only the storage
bound is needed from the opening meter. -/
theorem selected_tables {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m u v : budget.Meter} {g h out : graph.Graph} {t : overlay.Map}
    {c c1 d e : signature.Selection} {y : signature.System}
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none)
    (start : signature.Selection.empty = .ok c)
    (one : signature.Selection.reopen c g = .ok c1)
    (two : signature.equations.System.analyze c1.system g s f m = .ok (y,h,u))
    (three : signature.Selection.prepare {c1 with system := y} = .ok d) (paid : u.failure = none)
    (select : signature.select.Selection.select d h s f t u = .ok (e,out,v)) :
    Adds g out ∧ Heads e out := by
  have settled := state.toSettled
  have found := detected_of state clean
  obtain ⟨W,planted⟩ := source_selection_rows state clean
  obtain ⟨D,furnished⟩ := source_selection_bodies state clean
  obtain ⟨first,entered,regions⟩ := settled_paid settled clean
  obtain ⟨walks,sum⟩ := source_detected_lists state clean
  obtain ⟨storage,_⟩ := source_settled_limits _ _ _ _ _ _ settled
  have words := source_detected_words state clean
  have lists := (source_detected_handles state clean).patterns
  have base := ready settled clean
  have units := base.counts.1
  unfold HostRules.nodeUnits at units
  obtain ⟨input,⟨old,entry⟩,_⟩ := settled
  have size : g.patterns.val.length ≤ 33554432 := by
    obtain ⟨_,x,extend,detect,_⟩ := state
    obtain ⟨⟨_,_⟩,run,_,_,lists⟩ := finishes (base.detects (N := Usize.max + 1) (blank_map input entry) extend
      fun _ _ n o _ => Nat.lt_succ_of_le (by scalar_tac))
    cases Result.ok_injective (run.symm.trans (detect clean))
    have := lists.room
    omega
  have large : 4294967295 ≤ Usize.max := RustM3.spaceForSource
  have shelf : Shelf g 134217728 150994944 := by
    refine ⟨walks,?_⟩
    obtain ⟨ns,count,sources,stored⟩ := (survey_step% SourceReplaying.awaited spelled_words) sum
    have low : ∀ v ∈ g.patterns.val, ∀ p ∈ v.val, ∀ n, spelled p = some n →
        n.val < g.names.words.val.length := by
      intro v hit p inside n read
      have good := (lists v hit p inside).1
      unfold spelled at read
      cases kind : p.kind <;> rw [kind] at read good <;> dsimp only at read good
      · cases read; exact good
      all_goals first
        | (cases read; exact good)
        | cases read
    refine ⟨ns,count,?_,fun v hit p inside => ⟨fun n read => ⟨stored v hit p inside n read,?_⟩,(lists v hit p inside).2⟩⟩
    · intro x mem
      obtain ⟨v,hit,p,inside,n,read,rfl⟩ := sources x mem
      exact low v hit p inside n read
    · have := low v hit p inside n read
      omega
  have limit : m.max_storage.val ≤ 16777216 := by rw [storage]; exact (opened_meter entry first).1
  obtain ⟨_,_,_,_,equations,_⟩ := empty_fields start
  have rest : Rested g t (Placed s) W c 0 0 := source_selection_rested start
  have run : starting c g s f m = .ok (d,h,u) := by
    unfold starting
    rw [one,bind_ok,two,bind_ok]
    simp only [uncurry_apply_pair]
    rw [three,bind_ok]
  have total := planted.total
  have conflicts : c.system.conflicts.val = [] := by
    simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,catalog.Catalog.new,
      bind_ok] at start
    cases Result.ok_injective start
    simp
  obtain ⟨⟨d',h',u'⟩,run',adds,_,good,_⟩ := finishes (source_selection_begins (M := 402653184) (P := 52428800)
    (source_selection_world state clean) planted furnished (by omega)
    (detected_inside state clean).bodies (source_scope_tree state.toSettled clean) rest (by omega)
    (fun own alone _ => by have := total own alone; omega) (by rw [conflicts]; simp) (by rw [equations]; simp; omega)
    (by omega) shelf (by omega) (by omega) (by omega) clean (by omega)
    (counted_first state.toSettled found))
  cases Result.ok_injective (run'.symm.trans run)
  obtain ⟨own,begun⟩ := good paid
  obtain ⟨⟨_,_,_⟩,choose,picked⟩ := finishes (source_selected begun)
  cases Result.ok_injective (choose.symm.trans select)
  exact ⟨adds.trans picked.adds,Heads.of_good picked.good (by omega : 402653184 < Usize.max)
    picked.shelf.finite⟩

end RustM4.Configured.SourceFinalSurvey
