import KatLangArityLaws.HeapInsertionPrivatePathsBody

open KatLang KatLang.CallPlan KatLang.EvaluatorCore KatLang.HeapInsertion KatLang.HeapInsertionPrivatePaths
open KatLang.HeapInsertionPrivatePathsBody
open KatLang.RecursiveMapWholeRead (matAlloc suppliedArg materializeVia_lazy_run)

/-!
# Recursive premises of one materializer application (E-18.11)

The uniform body lemma is sufficient for a pair of recursive evaluators that already simulates
every unrecorded demand. The production evaluator can read a path as data on other heaps.
Here the premises follow the calls of *one* application. A recursive reply chooses its exit records.
Only a successful reply must establish the next request's premise, in that exact exit state.
The proofs of composition preserve the record prefix and both directions of fuel exhaustion.
-/

namespace KatLang.HeapInsertionPrivatePathsAt

abbrev Domain := List PathCell → EvalState → Prop

/-- One recursive reply at its actual entry. `next` is the obligation after a successful reply.
The chosen exit records must work for both the state equation and the continuation. -/
def ReplyAt {α β} (ι : Insertion) (f : α → β) (mp : EvalM β) (mo : EvalM α)
    (next : α → Domain) (S : List PathCell) (s : EvalState) : Prop :=
  let p := mp.runState (embedPaths ι S s)
  let o := mo.runState s
  (p.1 = .error .fuelExhausted ↔ o.1 = .error .fuelExhausted) ∧
    (o.1 ≠ .error .fuelExhausted →
      ∃ R, Grows s.needs.size S R ∧ s.needs.size ≤ o.2.needs.size ∧ PathsFrame ι R o.2 ∧
        p = (Except.map f o.1, embedPaths ι R o.2) ∧ ∀ a, o.1 = .ok a → next a R o.2)

/-- The premises for a pair of computations, expressed in terms of its recursive requests. -/
structure Step {α β} (ι : Insertion) (f : α → β) (mp : EvalM β) (mo : EvalM α) where
  needs : (α → Domain) → Domain
  sound : ∀ K S s, needs K S s → ReplyAt ι f mp mo K S s

variable {ι : Insertion} {α β γ δ : Type} {f : α → β} {g : γ → δ}

def unchanged (a : α) (b : β) (eq : b = f a) : Step ι f (pure b) (pure a) where
  needs K S s := PathsFrame ι S s ∧ K a S s
  sound K S s h := by
    subst b
    exact ⟨⟨nofun, nofun⟩, fun _ => ⟨S, Grows.refl _ _, Nat.le_refl _, h.1, rfl,
      fun _ e => by cases e; exact h.2⟩⟩

def failure (e : Error) : Step ι f (EvalM.error e) (EvalM.error e) where
  needs _ := PathsFrame ι
  sound _ S _ h := ⟨HeapInsertionBinderExits.error_fuel_iff e,
    fun _ => ⟨S, Grows.refl _ _, Nat.le_refl _, h, rfl, fun _ => nofun⟩⟩

/-- A recursive leaf carries a run equation only at the heap on which the request is made. -/
def request (valid : Domain) (mp : EvalM β) (mo : EvalM α) : Step ι f mp mo where
  needs K S s := valid S s ∧ ReplyAt ι f mp mo K S s
  sound _ _ _ h := h.2

def Step.bind {mp : EvalM β} {mo : EvalM α} {kp : β → EvalM δ} {ko : α → EvalM γ}
    (m : Step ι f mp mo) (k : ∀ a, Step ι g (kp (f a)) (ko a)) : Step ι g (mp >>= kp) (mo >>= ko) where
  needs K := m.needs (fun a => (k a).needs K)
  sound K S s pre := by
    obtain ⟨hi, hr⟩ := m.sound _ S s pre
    unfold ReplyAt
    rw [EvalM.bind_runState, EvalM.bind_runState]
    rcases ho : mo.runState s with ⟨o, t⟩
    rcases hp : mp.runState (embedPaths ι S s) with ⟨p, u⟩
    rw [ho, hp] at hi hr
    simp only at hi hr
    cases o with
    | error e =>
      by_cases he : e = .fuelExhausted
      · subst e
        obtain rfl := hi.2 rfl
        exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun h => absurd rfl h⟩
      · obtain ⟨R, hg, hz, hf, heq, _⟩ := hr (fun h => he (by injection h))
        injection heq with he₁ he₂
        subst p u
        exact ⟨HeapInsertionBinderExits.error_fuel_iff e, fun _ => ⟨R, hg, hz, hf, rfl, fun _ => nofun⟩⟩
    | ok a =>
      obtain ⟨R, hg, hz, _, heq, hk⟩ := hr nofun
      injection heq with he₁ he₂
      subst p u
      obtain ⟨hi₂, hr₂⟩ := (k a).sound K R t (hk a rfl)
      refine ⟨hi₂, fun hn => ?_⟩
      obtain ⟨T, hg₂, hz₂, rest⟩ := hr₂ hn
      exact ⟨T, hg.trans hg₂ hz, Nat.le_trans hz hz₂, rest⟩

def Step.map {mp : EvalM β} {mo : EvalM α} (m : Step ι f mp mo)
    (kp : β → δ) (ko : α → γ) (eq : ∀ a, kp (f a) = g (ko a)) :
    Step ι g (kp <$> mp) (ko <$> mo) :=
  m.bind (fun a => unchanged (ko a) _ (eq a))

def Step.nested {mp : EvalM β} {mo : EvalM α} (m : Step ι f mp mo) :
    Step ι f (withNestedMissingOutput mp) (withNestedMissingOutput mo) where
  needs := m.needs
  sound K S s h := by
    obtain ⟨hi, hr⟩ := m.sound K S s h
    unfold ReplyAt
    rw [FiniteLoop.nested_run, FiniteLoop.nested_run]
    rcases ho : mo.runState s with ⟨o,t⟩
    rcases hp : mp.runState (embedPaths ι S s) with ⟨p,u⟩
    rw [ho, hp] at hi hr
    simp only at hi hr
    by_cases hinc : o = .error .fuelExhausted
    · obtain rfl := hi.2 hinc
      subst o
      exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun h => absurd rfl h⟩
    · obtain ⟨R, hg, hz, hf, eq, hk⟩ := hr hinc
      injection eq with he₁ he₂
      subst p u
      cases o with
      | error e => exact ⟨HeapInsertionBinderExits.error_fuel_iff _, fun _ => ⟨R, hg, hz, hf, rfl, fun _ => nofun⟩⟩
      | ok a => exact ⟨⟨nofun, nofun⟩, fun _ => ⟨R, hg, hz, hf, rfl, hk⟩⟩

private def demand (recp reco : EvalRec) (a : Nat) :
    Step ι (shiftCounted ι.site) (recp.demandNeedRecursive (ι.site.addr a)) (reco.demandNeedRecursive a) :=
  request (fun S s => PathsFrame ι S s ∧ a < s.needs.size ∧ NoRecord S a) _ _

/-- The lazy branch registers the new path *before* asking for the fresh application's answer. -/
def via (recp reco : EvalRec) (w : Result) (vis : List Nat) :
    Step ι (shiftResult ι.site)
      (materializeVia recp.demandNeedRecursive (shiftResult ι.site w) (vis.map ι.site.addr))
      (materializeVia reco.demandNeedRecursive w vis) := by
  cases lazyVal : w.isLazy with
  | false =>
    rw [LazyCollections.materializeVia_concrete _ _ _ lazyVal,
        LazyCollections.materializeVia_concrete _ _ _ (by rw [isLazy_shift]; exact lazyVal)]
    exact unchanged _ _ rfl
  | true =>
    let nested := fun (n : Nat) => (demand (ι := ι) recp reco (n+2)).map Prod.fst Prod.fst
      (g := shiftResult ι.site) (fun _ => rfl)
    refine ⟨fun K S s => PathsFrame ι S s ∧ (nested s.needs.size).needs K
      (S ++ [⟨s.needs.size + 1, vis⟩]) (matAlloc s w vis), ?_⟩
    intro K S s ⟨hf, pre⟩
    obtain ⟨hi, hr⟩ := (nested s.needs.size).sound K _ _ pre
    have hb := hf.1.2.1
    have size := embedPaths_size ι S s hb
    have addr : (embedPaths ι S s).needs.size + 2 = ι.site.addr (s.needs.size + 2) := by
      rw [ι.site.addr_ge (show ι.base ≤ s.needs.size + 2 by omega), size]
      show s.needs.size + ι.cells.length + 2 = s.needs.size + 2 + ι.cells.length
      omega
    unfold ReplyAt
    rw [materializeVia_lazy_run _ _ _ _ lazyVal,
        materializeVia_lazy_run _ _ _ _ (by rw [isLazy_shift]; exact lazyVal),
        matAlloc_inserted ι S s w vis hb hf.1.1 hf.2, addr]
    refine ⟨hi, fun hn => ?_⟩
    obtain ⟨R, hg, hz, rest⟩ := hr hn
    have hsize : s.needs.size ≤ (matAlloc s w vis).needs.size := by rw [matAlloc_size]; omega
    exact ⟨R, (Grows.single _ (by simp : s.needs.size ≤ s.needs.size + 1)).trans hg hsize,
      Nat.le_trans hsize hz, rest⟩

def position (recp reco : EvalRec) (vis : List Nat) (x : Result) :
    Step ι (shiftResult ι.site)
      (materializePosition recp.demandNeedRecursive (vis.map ι.site.addr) (shiftResult ι.site x))
      (materializePosition reco.demandNeedRecursive vis x) := by
  cases x with
  | deferred a =>
    cases hc : vis.contains a with
    | true =>
      simp only [shiftResult, materializePosition, contains_map_addr, hc, ↓reduceIte]
      exact failure _
    | false =>
      obtain ⟨prod, plan⟩ := materializePosition_fresh_inserted ι.site recp.demandNeedRecursive
        reco.demandNeedRecursive vis a hc
      rw [prod, plan]
      exact ((demand (ι := ι) recp reco a).map Prod.fst Prod.fst (g := shiftResult ι.site)
        (fun _ => rfl)).nested.bind (fun w => via recp reco w (a :: vis))
  | atom _ | str _ | bool _ | callRef _ | argView _ | listValue _ | sequenceValue _ | pendingList _ =>
    exact via recp reco _ vis

private def positionsLoop (recp reco : EvalRec) (vis : List Nat) :
    (xs acc : List Result) → Step ι (List.map (shiftResult ι.site))
      (List.mapM.loop (materializePosition recp.demandNeedRecursive (vis.map ι.site.addr))
        (xs.map (shiftResult ι.site)) (acc.map (shiftResult ι.site)))
      (List.mapM.loop (materializePosition reco.demandNeedRecursive vis) xs acc)
  | [], acc => unchanged acc.reverse _ (List.map_reverse ..).symm
  | x :: rest, acc => (position recp reco vis x).bind (fun w => positionsLoop recp reco vis rest (w :: acc))

private def verdict (r : Result) : Step ι id (LazyList.verdict (shiftResult ι.site r)) (LazyList.verdict r) := by
  rw [HeapInsertionBinderExits.verdict_shift]
  unfold LazyList.verdict
  cases r.asBool? with
  | none => exact failure _
  | some b => exact unchanged b b rfl

/-- Only the inspected verdict cells and the accepted positions contribute a recursive premise. -/
def discover (recp reco : EvalRec) (vis : List Nat) :
    (cs : List (Nat × Nat)) → Step ι (List.map (shiftResult ι.site))
      (LazyList.discover recp.demandNeedRecursive
        (fun a => materializePosition recp.demandNeedRecursive (vis.map ι.site.addr) (.deferred a))
        none (shiftCandidates ι.site cs))
      (LazyList.discover reco.demandNeedRecursive
        (fun a => materializePosition reco.demandNeedRecursive vis (.deferred a)) none cs)
  | [] => unchanged [] [] rfl
  | (a, v) :: rest => by
    change Step ι _ (LazyList.discover _ _ none ((ι.site.addr a, ι.site.addr v) :: shiftCandidates ι.site rest)) _
    rw [LazyList.discover, LazyList.discover]
    refine (demand (ι := ι) recp reco v).bind (fun reply => ?_)
    refine (verdict (ι := ι) reply.1).bind (fun accept => ?_)
    cases accept with
    | false => exact discover recp reco vis rest
    | true =>
      refine (position (ι := ι) recp reco vis (.deferred a)).bind (fun item => ?_)
      exact (discover recp reco vis rest).bind (fun tail => unchanged (item :: tail) _ rfl)

def tail (recp reco : EvalRec) (vis : List Nat) (v : Result) :
    Step ι (shiftCounted ι.site)
      (materializedTail recp.demandNeedRecursive (vis.map ι.site.addr) (shiftResult ι.site v))
      (materializedTail reco.demandNeedRecursive vis v) := by
  cases v with
  | listValue xs =>
    rw [shiftResult_listValue]
    exact (positionsLoop (ι := ι) recp reco vis xs []).bind (fun ys =>
      unchanged (f := shiftCounted ι.site) (Result.listValue ys, 1)
        (Result.listValue (ys.map (shiftResult ι.site)), 1) (by rw [shiftCounted, shiftResult_listValue]))
  | sequenceValue xs =>
    rw [shiftResult_sequenceValue]
    exact (positionsLoop (ι := ι) recp reco vis xs []).bind (fun ys =>
      unchanged (f := shiftCounted ι.site) (Result.sequenceValue ys, Result.valueCount (.sequenceValue ys))
        (Result.sequenceValue (ys.map (shiftResult ι.site)), Result.valueCount (.sequenceValue (ys.map (shiftResult ι.site))))
        (by rw [shiftCounted, shiftResult_sequenceValue, ← shiftResult_sequenceValue, valueCount_shift]))
  | pendingList cs =>
    exact (discover (ι := ι) recp reco vis cs).bind (fun ys =>
      unchanged (f := shiftCounted ι.site) (Result.listValue ys, 1)
        (Result.listValue (ys.map (shiftResult ι.site)), 1) (by rw [shiftCounted, shiftResult_listValue]))
  | atom _ | str _ | bool _ | callRef _ | argView _ | deferred _ =>
    exact unchanged _ _ (by simp [shiftCounted, shiftResult, Result.valueCount])

private abbrev argument (a : Nat) : EvalCall :=
  .evalArgumentValueCounted (suppliedArg a none) EvalCtx.empty []

private abbrev application (source path : Nat) : EvalCall :=
  .applyBuiltinCounted .materializedBuiltin [suppliedArg source none, suppliedArg path none] EvalCtx.empty []

/-- The source must be a live, unrecorded cell. Its reply selects the tail obligations at the
actual exit records. Each data or verdict address subsequently inspected must also be live and unrecorded. -/
def sourceAndTail (ι : Insertion) (recp reco : EvalRec) (source : Nat) (vis : List Nat) :
    Step ι (shiftCounted ι.site)
      ((Prod.fst <$> recp (argument (ι.site.addr source))) >>=
        materializedTail recp.demandNeedRecursive (vis.map ι.site.addr))
      ((Prod.fst <$> reco (argument source)) >>= materializedTail reco.demandNeedRecursive vis) :=
  let src : Step ι (shiftCounted ι.site) (recp (argument (ι.site.addr source))) (reco (argument source)) :=
    request (fun S s => PathsFrame ι S s ∧ source < s.needs.size ∧ NoRecord S source) _ _
  (src.map Prod.fst Prod.fst (g := shiftResult ι.site) (fun _ => rfl)).bind (tail recp reco vis)

/-- Transport a checked step across run definitions without changing how its premises reduce. -/
def Step.congr {mp mp' : EvalM β} {mo mo' : EvalM α} (m : Step ι f mp mo)
    (hp : mp' = mp) (ho : mo' = mo) : Step ι f mp' mo' where
  needs := m.needs
  sound K S s h := hp ▸ ho ▸ m.sound K S s h

private abbrev afterArg (rec : EvalRec) (source : Nat) (p : CountedResult) :=
  (Prod.fst <$> rec (argument source)) >>= materializedTail rec.demandNeedRecursive (materializationPath p.1)

private def afterPath (ι : Insertion) (recp reco : EvalRec) (source : Nat) (p : CountedResult) :
    Step ι (shiftCounted ι.site)
      (afterArg recp (ι.site.addr source) (retargetCounted ι.site p)) (afterArg reco source p) :=
  (sourceAndTail ι recp reco source (materializationPath p.1)).congr (by rw [afterArg, retargetCounted, materializationPath_retarget]) rfl

/-- At one entry, a recursive pair supplies the translated path reply. After a successful
reply, only the source and tail requests reached from its exit need to simulate. -/
theorem materialized_body_at (ι : Insertion) (recp reco : EvalRec) (source path : Nat) (S : List PathCell) (s : EvalState)
    (hpath : ReplyAt ι (retargetCounted ι.site)
      (recp (argument (ι.site.addr path))) (reco (argument path))
      (fun p => (sourceAndTail ι recp reco source (materializationPath p.1)).needs (fun _ _ _ => True)) S s) :
    PathSim (fun R t => R = S ∧ t = s) (PathsFrame ι) ι (shiftCounted ι.site)
      (evalStep recp (shiftCall ι.site (application source path))) (evalStep reco (application source path)) := by
  let pathArg : Step ι (retargetCounted ι.site) (recp (argument (ι.site.addr path))) (reco (argument path)) :=
    { needs := ReplyAt ι (retargetCounted ι.site) _ _, sound := fun _ _ _ h => h }
  let m : Step ι (shiftCounted ι.site)
      (recp (argument (ι.site.addr path)) >>= afterArg recp (ι.site.addr source))
      (reco (argument path) >>= afterArg reco source) :=
    Step.bind (kp := afterArg recp (ι.site.addr source)) (ko := afterArg reco source)
      pathArg (afterPath ι recp reco source)
  intro R t ⟨eqR, eqT⟩
  subst R t
  have arms (rec : EvalRec) (a b : Nat) :
      evalStep rec (application a b) = withNestedMissingOutput
        (rec (argument b) >>= fun p => (Prod.fst <$> rec (argument a)) >>=
          materializedTail rec.demandNeedRecursive (materializationPath p.1)) := by
    unfold application
    rw [materialized_arm_tail]
    rw [BoundCollectionAlternatives.map_bind_left]
  have sim := m.nested.sound (fun _ _ _ => True) S s hpath
  change ReplyAt ι _ (withNestedMissingOutput (_ >>= afterArg recp _)) (withNestedMissingOutput (_ >>= afterArg reco _)) _ S s at sim
  rw [← arms recp (ι.site.addr source) (ι.site.addr path), ← arms reco source path] at sim
  refine ⟨sim.1, fun hn => ?_⟩
  obtain ⟨T, hg, hz, hf, eq, _⟩ := sim.2 hn
  exact ⟨T, hg, hz, hf, eq⟩

/-- At a recorded path cell the production path reply is proved. All remaining recursive
premises start at the actual path exit, and are silent after an error or rejected position. -/
theorem materialized_production_at (ι : Insertion) (source : Nat) (r : PathCell)
    (S : List PathCell) (s : EvalState) (hf : PathsFrame ι S s) (hr : r ∈ S)
    (reads : (sourceAndTail ι evalUnbounded evalUnbounded source r.visiting).needs (fun _ _ _ => True) S
      (RecursiveMapWholeRead.markCompleted s r.cell (.ok (RecursiveMapWholeRead.pathValue r.visiting, 1)))) :
    PathSim (fun R t => R = S ∧ t = s) (PathsFrame ι) ι (shiftCounted ι.site)
      (evalUnbounded (shiftCall ι.site (application source r.cell))) (evalUnbounded (application source r.cell)) := by
  apply pathSim_production
  apply materialized_body_at
  obtain ⟨_, _, ho, hp⟩ := pathRead_production ι S s r hf.1.2.1 hf.2 hr none EvalCtx.empty []
  change (evalUnbounded (argument (ι.site.addr r.cell))).runState _ = _ at hp
  change (evalUnbounded (argument r.cell)).runState _ = _ at ho
  unfold ReplyAt
  rw [ho, hp]
  refine ⟨⟨nofun, nofun⟩, fun _ => ⟨S, Grows.refl _ _, ?_, ⟨frame_markCompleted hf.1 _ _,
    (pathRead_body_inserted ι S s r hf.1.2.1 hf.2 hr evalUnbounded evalUnbounded).2.2.1⟩, ?_, ?_⟩⟩
  · simp [RecursiveMapWholeRead.markCompleted]
  · change (_, _) = (Except.ok (retargetCounted ι.site (RecursiveMapWholeRead.pathValue r.visiting, 1)), _)
    rw [retargetCounted, retargetPath_pathValue]
    rfl
  · intro p e
    cases e
    change (sourceAndTail ι _ _ source (materializationPath (RecursiveMapWholeRead.pathValue r.visiting))).needs _ S _
    rw [RecursiveMapWholeRead.materializationPath_pathValue]
    exact reads

end KatLang.HeapInsertionPrivatePathsAt
