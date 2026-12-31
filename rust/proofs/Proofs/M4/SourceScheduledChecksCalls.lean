import Proofs.M4.SourceScheduledChecksPaths
import Proofs.M4.SourceScheduledChecksDepth
import Proofs.M4.SourceScheduleApplications
import Proofs.M4.ExposureRoute
import Proofs.M4.ScopeCensus
import Relations.M4.Forest

/-! Six calls follow the resolution. Each proposition below concerns one
of them, on exactly the values that the earlier calls returned and behind
its actual guard. A failed meter skips all of them except the exposure,
which is then withheld at once. A structural refusal skips all but the
identification. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas.Std katlang_kernel SourceAdmission.SourceBranches

/-- How many providers a level has. -/
def supply (f : «structure».Facts) (i : Nat) : Nat :=
  match f.summaries.val[i]? with
  | some y => y.providers.val.length
  | none => 0

/-- All levels together have so few providers that one table holds them. -/
def Supplied (f : «structure».Facts) : Prop :=
  ((List.range f.summaries.val.length).map (supply f)).sum < Usize.max

/-- What a resolution within its limits leaves behind. The rewrite is
complete, or a refused selection made none. -/
structure Standing (a b : Analysis) : Prop where
  ground : SourceScheduledSettlement.Ground a.program b.scopes 302
  held : SourceScheduledSettlement.Held a.program b.facts
  stable : Access.Placement.Stable a.program b.program
  nodes : a.program.nodes.val <+: b.program.nodes.val
  rows : a.program.rows.val <+: b.program.rows.val
  links : a.program.links.val <+: b.program.links.val
  patterns : a.program.patterns.val <+: b.program.patterns.val
  arena : Schedule.Arena b.program
  places : b.map.places.val.length = b.program.nodes.val.length
  origins : ∀ p ∈ b.map.places.val, ∀ n, p.origin = .Written n →
    n.val < a.program.nodes.val.length
  routes : ∀ p ∈ b.map.places.val, ∀ m, p.route = .Declared m →
    m.val < b.program.members.val.length
  lists : ∃ w : Nat → Nat, (∀ i ∈ b.scopes.order.val, ∀ x,
      b.program.bodies.val[i.val]? = some x → ∃ v ys,
        b.program.patterns.val[x.parameters.val]? = some v ∧
        Patterns.Expansion b.program v.val ys ∧ ys.length ≤ w x.parameters.val) ∧
    b.scopes.captures.entries.val.length +
      ((List.range b.program.patterns.val.length).map w).sum ≤ Usize.max
  seats : ∀ l ∈ b.scopes.levels.val, Seated a.program l
  upward : ∀ i : graph.Instance, i.val < a.program.bodies.val.length →
    ∃ k, Upward b.scopes k (some i)
  uses : Ownership.total Ownership.occurrences b.scopes.levels.val ≤ a.program.nodes.val.length
  directive : b.facts.prelude.directive.val < a.program.members.val.length
  misses : ∀ x ∈ b.facts.summaries.val, SourceScheduledSettlement.Within a.program x.direct_miss
  finite : ∀ (i : graph.Instance) y x v, b.facts.summaries.val[i.val]? = some y → y.row ≠ none →
    b.program.bodies.val[i.val]? = some x → b.program.rows.val[x.output.val]? = some v →
      ∀ n ∈ v.val, Finite b.program n
  imports : Ownership.Aligned b.reports.imports ∧
    b.reports.imports.entries.val.length + b.program.bodies.val.length ≤ Usize.max
  levels : Access.Forest (Access.physical a.program b.scopes)
  root : ∀ i, b.root = some i → i ∈ b.scopes.order.val
  recovered : Ownership.Aligned b.facts.recovered ∧
    ∀ m ∈ b.facts.recovered.entries.val, m.val < a.program.members.val.length
  answers : b.facts.offers.answers.entries.val.length + 304 ≤ Usize.max
  targets : ∀ i ∈ b.scopes.order.val, ∀ x v, b.program.bodies.val[i.val]? = some x →
    b.program.rows.val[x.opens.val]? = some v → ∀ n ∈ v.val, Deep b.program 1024 n ∧
      ∀ m q raw, Heads b.program n m → b.map.places.val[m.val]? = some q →
        q.origin = .Written raw → SourceScheduledSettlement.Written a.program raw
  providers : Supplied b.facts

def Standings : Prop :=
  ∀ l, Schedule.Input l → ∀ a old, katlang_kernel.begin l = .ok (a,old,l.root) →
    ∀ b, resolve a l.root = .ok b → b.meter.failure = none → Standing a b

theorem rewritten (facts : Standings) : Schedule.Rewritten :=
  fun l input _ a old start b run trace _ => (facts l input a old start b run trace.clear).arena

/-- A resolution whose meter is still running. -/
structure Stood (l : Loaded) (a b : Analysis) : Prop where
  input : Schedule.Input l
  start : ∃ old, katlang_kernel.begin l = .ok (a,old,l.root)
  run : resolve a l.root = .ok b
  clear : b.meter.failure = none
  facts : Standing a b

/-- The identified program, which all the later calls read. -/
structure Stamped (l : Loaded) (a b : Analysis) (d : materialization.Deferred)
    (g : graph.Graph) : Prop extends Stood l a b where
  stamped : materialization.Deferred.identify b.deferred b.program b.scopes
    (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok (d,g)

/-- No structural refusal, before the selection or after it. -/
structure Measured (l : Loaded) (a b : Analysis) (d : materialization.Deferred)
    (g : graph.Graph) : Prop extends Stamped l a b d g where
  accepted : b.structural = none
  sound : preflight.source g b.root false = .ok none

/-- The scopes that cover the identified program. -/
structure Covered (l : Loaded) (a b : Analysis) (d : materialization.Deferred)
    (g : graph.Graph) (s : scope.Scopes) : Prop extends Measured l a b d g where
  covered : scope.Scopes.complete b.scopes g = .ok s

/-- The state of a complete rewrite after its validation. -/
structure Judged (l : Loaded) (a b : Analysis) (d : materialization.Deferred)
    (g : graph.Graph) (s : scope.Scopes) (r : reports.Reports) : Prop
    extends Covered l a b d g s where
  complete : b.rewrites.complete = true
  judged : reports.validation.Reports.validate b.reports g s b.facts true = .ok r

def Identifying : Prop :=
  ∀ l a b, Stood l a b → ∃ y, materialization.Deferred.identify b.deferred b.program b.scopes
    (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok y

def Measuring : Prop :=
  ∀ l a b d g, Stamped l a b d g → ∃ o, preflight.source g b.root false = .ok o

def Covering : Prop :=
  ∀ l a b d g, Measured l a b d g → ∃ s, scope.Scopes.complete b.scopes g = .ok s

def Judging : Prop :=
  ∀ l a b d g s, Covered l a b d g s → ∀ selected,
    (selected = true → b.rewrites.complete = true ∧ b.reports.refused = false) →
      ∃ r, reports.validation.Reports.validate b.reports g s b.facts selected = .ok r

def Deriving : Prop :=
  ∀ l a b d g s r, Judged l a b d g s r →
    ∃ y, exposure.derive g s b.facts b.map b.root true b.meter = .ok y

/-- The state in which the reads are checked. -/
def exposed (b : Analysis) (d : materialization.Deferred) (g : graph.Graph) (s : scope.Scopes)
    (r : reports.Reports) (e : exposure.Exposure) (m : budget.Meter) : Analysis :=
  {b with
    deferred := d, program := g, scopes := s, structural := none, reports := r
    meter := m, exposure := e}

def Inspecting : Prop :=
  ∀ l a b d g s r, Judged l a b d g s r → ∀ e m,
    exposure.derive g s b.facts b.map b.root true b.meter = .ok (e,m) → e.complete = true →
      r.errors = 0#usize → b.selection.finished = true → ∀ i, b.root = some i →
        ∃ y, check_reads (exposed b d g s r e m) i = .ok y

private theorem stood (facts : Standings) {l b} (ready : Schedule.Resolved l b)
    (clear : b.meter.failure = none) : ∃ a, Stood l a b := by
  obtain ⟨input,a,old,start,run⟩ := ready
  exact ⟨a,input,⟨old,start⟩,run,clear,facts l input a old start b run clear⟩

private theorem accepted (r : reports.Reports) : decide (¬r.refused = true) = true →
    r.refused = false := by simp

/-- The first four calls give the whole stage. -/
theorem validation (identify : Identifying) (measure : Measuring) (cover : Covering)
    (judge : Judging) (facts : Standings) : Schedule.Validation := by
  intro l b ready
  let selected := if b.rewrites.complete then decide (¬b.reports.refused = true) else false
  have pick : (if b.rewrites.complete then
      Result.ok (b.reports,decide (¬b.reports.refused = true))
     else Result.ok (b.reports,false)) = .ok (b.reports,selected) := by
    unfold selected
    split <;> rfl
  have chosen : selected = true → b.rewrites.complete = true ∧ b.reports.refused = false := by
    unfold selected
    split
    · exact fun yes => ⟨by assumption,accepted _ yes⟩
    · exact fun no => by cases no
  by_cases clear : b.meter.failure = none
  case neg =>
    refine ⟨_,selected,b.deferred,b.program,b.structural,b.reports,b.scopes,b.reports,
      ?_,?_,pick,?_,rfl⟩ <;> simp [clear]
  obtain ⟨a,state⟩ := stood facts ready clear
  obtain ⟨⟨d,g⟩,mark⟩ := identify l a b state
  have stamped : Stamped l a b d g := ⟨state,mark⟩
  by_cases before : b.structural = none
  case neg =>
    obtain ⟨why,eq⟩ := Option.ne_none_iff_exists'.mp before
    exact ⟨_,selected,d,g,b.structural,b.reports,b.scopes,b.reports,by simp [clear,mark],
      by simp [eq],pick,by simp [eq],rfl⟩
  obtain ⟨o,read⟩ := measure l a b d g stamped
  cases o with
  | some why =>
    exact ⟨_,selected,d,g,some why,b.reports,b.scopes,b.reports,by simp [clear,mark],
      by simp [clear,before,read],pick,by simp,rfl⟩
  | none =>
    have measured : Measured l a b d g := ⟨stamped,before,read⟩
    obtain ⟨s,cov⟩ := cover l a b d g measured
    obtain ⟨r,call⟩ := judge l a b d g s ⟨measured,cov⟩ selected chosen
    exact ⟨_,selected,d,g,none,b.reports,s,r,by simp [clear,mark],
      by simp [clear,before,read],pick,by simp [clear,cov,call],rfl⟩

/-- Without a published exposure there are no reads to check. -/
private theorem idle (c : Analysis) (selected : Bool)
    (off : selected = false ∨ c.structural ≠ none ∨ c.meter.failure ≠ none) :
    ∃ x, classify c selected = .ok x := by
  have flagged : ∃ flag, (if selected = true then
        Result.ok (core.option.Option.is_none c.structural) else Result.ok false) = .ok flag ∧
      (flag = false ∨ c.meter.failure ≠ none) := by
    rcases off with rfl | refused | failed
    · exact ⟨false,rfl,.inl rfl⟩
    · obtain ⟨_,eq⟩ := Option.ne_none_iff_exists'.mp refused
      cases selected
      · exact ⟨false,rfl,.inl rfl⟩
      · exact ⟨_,rfl,.inl (by simp [eq,core.option.Option.is_none])⟩
    · cases selected
      · exact ⟨_,rfl,.inr failed⟩
      · exact ⟨_,rfl,.inr failed⟩
  obtain ⟨flag,test,why⟩ := flagged
  rw [classify,test,bind_ok,Access.withheld why,bind_ok]
  simp only [uncurry_apply_pair,Access.emptyExposure,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> exact ⟨_,rfl⟩

/-- The last two calls give the other one. -/
theorem classification (derive : Deriving) (inspect : Inspecting) (facts : Standings) :
    Schedule.Classification := by
  intro l b ready c selected checked
  by_cases active : selected = true ∧ c.structural = none ∧ c.meter.failure = none
  case neg =>
    apply idle
    by_cases one : selected = true
    · by_cases two : c.structural = none
      · exact .inr (.inr fun h => active ⟨one,two,h⟩)
      · exact .inr (.inl two)
    · exact .inl (by simpa using one)
  obtain ⟨rfl,open',clear⟩ := active
  obtain ⟨d,g,o,q,s,r,identify,measure,pick,judge,rfl⟩ := checked
  change o = none at open'
  change b.meter.failure = none at clear
  subst o
  obtain ⟨a,state⟩ := stood facts ready clear
  have before : b.structural = none := by
    cases eq : b.structural with
    | none => rfl
    | some why => simp [eq] at measure
  simp only [clear,before,core.option.Option.is_none,Option.isNone,↓reduceIte] at identify measure judge
  have full : b.rewrites.complete = true ∧ b.reports.refused = false ∧ q = b.reports := by
    split at pick
    · obtain ⟨one,two⟩ := Prod.mk.inj (Result.ok_injective pick)
      exact ⟨by assumption,accepted _ two,one.symm⟩
    · obtain ⟨_,no⟩ := Prod.mk.inj (Result.ok_injective pick)
      cases no
  obtain ⟨complete,_,rfl⟩ := full
  obtain ⟨v,cov,judge⟩ := returned judge
  obtain ⟨u,call,judge⟩ := returned judge
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective judge)
  have judged : Judged l a b d g v u := ⟨⟨⟨⟨state,identify⟩,before,measure⟩,cov⟩,complete,call⟩
  obtain ⟨⟨e,m⟩,run⟩ := derive l a b d g v u judged
  rw [classify]
  simp only [↓reduceIte,core.option.Option.is_none,Option.isNone,bind_ok,run,uncurry_apply_pair]
  split_ifs with clean finished ended
  · cases root : b.root with
    | none => exact ⟨_,rfl⟩
    | some i =>
      have call := inspect l a b d g v u judged e m run ended clean finished i root
      simp only [exposed,root] at call
      exact call
  all_goals exact ⟨_,rfl⟩

end RustM4.Configured.SourceScheduledChecks
