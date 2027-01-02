import Proofs.M4.SourceScheduleChoices
import Proofs.M4.SourceEvidenceClock
import Proofs.M4.SourceSettlingHalting

/-! Resolution makes nine calls in turn. Each proposition below concerns
one of them, on exactly the values that the earlier calls returned and
behind its actual guard. A limit or a refusal of an earlier call is no
excuse for a later one that still runs. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches

/-- Reports of a detection that ran to its end. -/
def Detected (l : Loaded) (a : Analysis) (s : scope.Scopes) (f : «structure».Facts)
    (m : budget.Meter) (r : rewrite.Rewrites) (p : graph.Graph) (u : overlay.Map)
    (z : budget.Meter) (e : reports.Reports) : Prop :=
  (m.failure = none ∧ reportable z.failure = .ok true →
    ∃ w, reports.detection.Reports.detection a.reports p s f u (l.root,r.complete) z = .ok (e,w)) ∧
  (¬(m.failure = none ∧ reportable z.failure = .ok true) → e = a.reports)

/-- Then those of the units that completed selection. -/
def Announced (s : scope.Scopes) (c : signature.Selection) (p : graph.Graph)
    (e o : reports.Reports) : Prop :=
  (c.finished = true ∨ c.interrupted ≠ none → reports.Reports.selection e p s c = .ok o) ∧
  (¬(c.finished = true ∨ c.interrupted ≠ none) → o = e)

def Settlement : Prop :=
  ∀ l, Input l → ∀ a old, katlang_kernel.begin l = .ok (a,old,l.root) →
    ∃ z, «structure».settle a.program a.scopes a.facts a.deferred.layers a.meter = .ok z

def Retention : Prop :=
  ∀ l a s f k m, Settled l a s f k m →
    ∃ d, materialization.Deferred.retain {a.deferred with layers := k} a.program s a.prelude =
      .ok d

def Detection : Prop :=
  ∀ l a s f k m, Settled l a s f k m → m.failure = none →
    ∀ x, overlay.Map.extend a.map a.program = .ok x →
      ∃ y, overlay.Map.detect x a.program f s = .ok y

def Choosing : Prop :=
  ∀ l a s f k m g t, Mapped l a s f k m g t → a.structural = none →
    ∃ y, signature.complete g s f t a.selection m = .ok y

def Rewriting : Prop :=
  ∀ l a s f k m g t h c n, Chosen l a s f k m g t h c n →
    ∃ y, rewrite.apply h t s f c n = .ok y

def Detecting : Prop :=
  ∀ l a s f k m g t h c n r p u z, Rewrote l a s f k m g t h c n r p u z →
    m.failure = none → reportable z.failure = .ok true →
      ∃ e, reports.detection.Reports.detection a.reports p s f u (l.root,r.complete) z = .ok e

def Announcing : Prop :=
  ∀ l a s f k m g t h c n r p u z, Rewrote l a s f k m g t h c n r p u z →
    ∀ e, Detected l a s f m r p u z e → c.finished = true ∨ c.interrupted ≠ none →
      ∃ o, reports.Reports.selection e p s c = .ok o

def Forming : Prop :=
  ∀ l a s f k m g t h c n r p u z, Rewrote l a s f k m g t h c n r p u z →
    ∀ e, Detected l a s f m r p u z e → ∀ o, Announced s c p e o →
      r.complete = true ∨ (r.stopped ≠ none ∧ reportable z.failure = .ok true) →
        ∃ y, reports.formation.Reports.rewrite o p c s r f u = .ok y

/-- The earlier diagnostics of a selection that stopped at a pending unit
are recovered on a meter of their own. -/
def Recovering : Prop :=
  ∀ l a s f k m g t h c n r p u z, Rewrote l a s f k m g t h c n r p u z →
    ∀ e, Detected l a s f m r p u z e → ∀ o, Announced s c p e o → ∀ d,
      materialization.Deferred.retain {a.deferred with layers := k} a.program s a.prelude =
        .ok d → r.complete = false → c.interrupted ≠ none →
          ¬(r.stopped ≠ none ∧ reportable z.failure = .ok true) →
            ∃ y, report_prefix {a with
              deferred := d, program := p, scopes := s, facts := f, meter := z, map := u,
              selection := c, reports := o, rewrites := r} = .ok y

/-- That recovery first seals the selection again. The selection stopped,
so its unit has neither an answer nor a plan. -/
def Preparing : Prop :=
  ∀ l a s f k m g t h c n r p u z, Rewrote l a s f k m g t h c n r p u z →
    r.complete = false → c.interrupted ≠ none → ∀ b, budget.Meter.apart z = .ok b →
      ∃ y, signature.prepare_rewrite p s f u c b = .ok y

private theorem reports_after (v : Option budget.Stop) : ∃ b, reportable v = .ok b := by
  cases v with
  | none => simp [reportable]
  | some x => cases x <;> simp [reportable]

theorem mapped {l a s f k m} (settled : Settled l a s f k m) (detect : Detection) {x}
    (extend : overlay.Map.extend a.map a.program = .ok x) :
    ∃ g t, Mapped l a s f k m g t ∧
      (if core.option.Option.is_none m.failure = true then do
          let (y,h) ← overlay.Map.detect x a.program f s
          Result.ok (h,y)
        else Result.ok (a.program,x)) = .ok (g,t) := by
  by_cases clear : m.failure = none
  · obtain ⟨⟨t,g⟩,call⟩ := detect _ _ _ _ _ _ settled clear x extend
    exact ⟨g,t,⟨settled,x,extend,fun _ => call,fun no => (no clear).elim⟩,
      by simp [clear,call]⟩
  · exact ⟨a.program,x,⟨settled,x,extend,fun yes => (clear yes).elim,fun _ => ⟨rfl,rfl⟩⟩,
      by simp [clear]⟩

theorem chosen {l a s f k m g t} (ready : Mapped l a s f k m g t) (choose : Choosing) :
    ∃ h c n, Chosen l a s f k m g t h c n ∧
      (if core.option.Option.is_none a.structural = true then do
          let (u,v,w) ← signature.complete g s f t a.selection m
          Result.ok (u,w,v)
        else Result.ok (g,m,a.selection)) = .ok (h,n,c) := by
  by_cases clear : a.structural = none
  · obtain ⟨⟨h,c,n⟩,call⟩ := choose _ _ _ _ _ _ _ _ ready clear
    exact ⟨h,c,n,⟨ready,fun _ => call,fun no => (no clear).elim⟩,by simp [clear,call]⟩
  · exact ⟨g,a.selection,m,⟨ready,fun yes => (clear yes).elim,fun _ => ⟨rfl,rfl,rfl⟩⟩,
      by simp [clear]⟩

/-- Detection returns a pair. It may add a failure to a clean meter,
but it cannot replace the failure of an earlier stage. -/
theorem detected_meter {l a s f k m g t h c n r p u z}
    (state : Rewrote l a s f k m g t h c n r p u z) (detecting : Detecting) :
    ∃ e w, Detected l a s f m r p u z e ∧ (z.failure ≠ none → w = z) ∧
      (if core.option.Option.is_none m.failure = true then do
          let b ← reportable z.failure
          let (v,x,y) ← if b = true then do
              let (q,v) ← reports.detection.Reports.detection a.reports p s f u (l.root,r.complete) z
              Result.ok (v,q,r)
            else Result.ok (z,a.reports,r)
          Result.ok (p,v,u,x,y)
        else Result.ok (p,z,u,a.reports,r)) = .ok (p,w,u,e,r) := by
  by_cases clear : m.failure = none
  · obtain ⟨b,known⟩ := reports_after z.failure
    cases b
    · exact ⟨a.reports,z,by simp [Detected,known],fun _ => rfl,by simp [clear,known]⟩
    obtain ⟨⟨e,w⟩,call⟩ := detecting _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state clear known
    exact ⟨e,w,⟨fun _ => ⟨_,call⟩,fun no => (no ⟨clear,known⟩).elim⟩,
      EvidenceClock.source_evidence_first call,by simp [clear,known,call]⟩
  · exact ⟨a.reports,z,by simp [Detected,clear],fun _ => rfl,by simp [clear]⟩

/-- The report projection takes the same branches. The full resolution
uses the returned meter from `detected_meter`. -/
theorem detected {l a s f k m g t h c n r p u z} (state : Rewrote l a s f k m g t h c n r p u z)
    (detecting : Detecting) :
    ∃ e, Detected l a s f m r p u z e ∧
      (if core.option.Option.is_none m.failure = true then do
          let b ← reportable z.failure
          let (x,y) ← if b = true then do
              let (v,_) ← reports.detection.Reports.detection a.reports p s f u (l.root,r.complete) z
              Result.ok (v,r)
            else Result.ok (a.reports,r)
          Result.ok (p,z,u,x,y)
        else Result.ok (p,z,u,a.reports,r)) = .ok (p,z,u,e,r) := by
  obtain ⟨e,_,noted,_⟩ := detected_meter state detecting
  refine ⟨e,noted,?_⟩
  by_cases clear : m.failure = none
  · obtain ⟨b,known⟩ := reports_after z.failure
    cases b
    · rw [noted.2 (by simp [known])]
      simp [clear,known]
    obtain ⟨_,call⟩ := noted.1 ⟨clear,known⟩
    simp [clear,known,call]
  rw [noted.2 (by simp [clear])]
  simp [clear]

/-- A rewrite with a clean meter is complete, or it never began. -/
theorem rewrite_clean {h t s f c n r p u z}
    (run : rewrite.apply h t s f c n = .ok (r,p,u,z)) (clean : z.failure = none) :
    r.complete = true ∨ (r.stopped = none ∧ z = n) := by
  unfold rewrite.apply at run
  obtain ⟨e,new,last⟩ := returned run
  have blank : e.stopped = none := by
    simp only [rewrite.Rewrites.empty,scope.Index.new,catalog.Table.new,catalog.Catalog.new,
      bind_ok] at new
    cases Result.ok_injective new
    rfl
  split at last
  · obtain ⟨b,_,last⟩ := returned last
    split at last
    · cases Result.ok_injective last
      exact .inr ⟨blank,rfl⟩
    · obtain ⟨⟨_,_,_,_⟩,_,last⟩ := returned last
      cases Result.ok_injective last
      exact .inl (by simp [clean])
  · cases Result.ok_injective last
    exact .inr ⟨blank,rfl⟩

theorem announced {l a s f k m g t h c n r p u z e} (state : Rewrote l a s f k m g t h c n r p u z)
    (before : Detected l a s f m r p u z e) (announcing : Announcing) :
    ∃ o, Announced s c p e o ∧
      (if c.finished = true then reports.Reports.selection e p s c
        else if core.option.Option.is_some c.interrupted = true then
          reports.Reports.selection e p s c
        else Result.ok e) = .ok o := by
  by_cases some : c.finished = true ∨ c.interrupted ≠ none
  · obtain ⟨o,call⟩ := announcing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state _ before some
    refine ⟨o,⟨fun _ => call,fun no => (no some).elim⟩,?_⟩
    by_cases done : c.finished = true
    · simp [done,call]
    · simp [done,some.resolve_left done,call]
  · refine ⟨e,⟨fun yes => (some yes).elim,fun _ => rfl⟩,?_⟩
    obtain ⟨no,none⟩ := not_or.mp some
    simp [no,not_not.mp none]

private theorem blank_map (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) : overlay.Map.empty = .ok a.map := by
  obtain ⟨single,_,live⟩ := actions.documents
  obtain ⟨_,_,_,_,_,_,_,_,fit,legal,read,root,load,image,_,entered⟩ := input
  obtain ⟨_,_,_,_,first,run,_⟩ := SourceScheduledEntry.opened single.single live fit legal read
    (by simp [root]) load image entered
  cases Result.ok_injective (start.symm.trans run)
  exact first.map

/-- The nine calls give the whole stage. -/
theorem resolution (actions : Expansion.ParserJobs.Actions) (settle : Settlement)
    (retain : Retention) (detect : Detection) (choose : Choosing) (rewriting : Rewriting)
    (detecting : Detecting) (announcing : Announcing) (forming : Forming)
    (recovering : Recovering) : Resolution := by
  intro l input a old start
  obtain ⟨⟨s,f,k,m⟩,run⟩ := settle l input a old start
  have settled : Settled l a s f k m := ⟨input,⟨old,start⟩,run⟩
  obtain ⟨d,saved⟩ := retain _ _ _ _ _ _ settled
  obtain ⟨x,extend,_⟩ := fresh_map a.program (blank_map actions input start)
  obtain ⟨g,t,ready,first⟩ := mapped settled detect extend
  obtain ⟨h,c,n,picked,second⟩ := chosen ready choose
  obtain ⟨⟨r,p,u,z⟩,apply⟩ := rewriting _ _ _ _ _ _ _ _ _ _ _ picked
  have state : Rewrote l a s f k m g t h c n r p u z := ⟨picked,apply⟩
  obtain ⟨e,w,noted,prior,third⟩ := detected_meter state detecting
  obtain ⟨o,told,fourth⟩ := announced state noted announcing
  rw [resolve,run,bind_ok]
  simp only [uncurry_apply_pair,saved,bind_ok,extend,first,second,apply,third,fourth]
  have form := forming _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state _ noted _ told
  have recover := recovering _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ state _ noted _ told d saved
  by_cases done : r.complete = true
  · obtain ⟨y,call⟩ := form (.inl done)
    simp [done,call]
  have rest : r.complete = false := by simpa using done
  by_cases quiet : r.stopped = none ∧ c.interrupted = none
  · simp [rest,quiet.1,quiet.2]
  have earlier : z.failure ≠ none := by
    intro clear
    rcases rewrite_clean apply clear with full | ⟨empty,same⟩
    · exact done full
    apply quiet
    refine ⟨empty,?_⟩
    by_contra interrupted
    exact SourceSettling.interrupted_fails state.toChosen interrupted (same ▸ clear)
  rw [prior earlier]
  obtain ⟨b,known⟩ := reports_after z.failure
  by_cases stopped : r.stopped = none
  · by_cases interrupted : c.interrupted = none
    · simp [rest,stopped,interrupted]
    obtain ⟨y,call⟩ := recover rest interrupted (by simp [stopped])
    obtain ⟨_,unit⟩ := Option.ne_none_iff_exists'.mp interrupted
    simp [rest,stopped,unit,call]
  obtain ⟨_,why⟩ := Option.ne_none_iff_exists'.mp stopped
  cases b with
  | true =>
    obtain ⟨y,call⟩ := form (.inr ⟨stopped,known⟩)
    simp [rest,why,known,call]
  | false =>
    by_cases interrupted : c.interrupted = none
    · simp [rest,why,known,interrupted]
    obtain ⟨y,call⟩ := recover rest interrupted (by simp [known])
    obtain ⟨_,unit⟩ := Option.ne_none_iff_exists'.mp interrupted
    simp [rest,why,known,unit,call]

end RustM4.Configured.Schedule
