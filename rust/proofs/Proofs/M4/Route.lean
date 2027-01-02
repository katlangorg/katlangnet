import Proofs.M4.Iteration
import Relations.Reports
import Relations.M4.Loading

/-! Composition through the source and module entry points. All statements
use the submitted text and selected profile. When the aggregate reservation permits parsing, the
document is retained even if passes replace the recovery root. -/

namespace RustM4.Route

open Aeneas.Std katlang_kernel RustM3.Projection RustM2

theorem written {t d p ops policy inputs l}
    (h : acquire t d p ops policy inputs = .ok l) :
    l.document = d := by
  rw [acquire] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_,_⟩,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  cases Result.ok_injective h
  rfl

private def source (a : Analysis) :=
  (a.document,a.provisional,a.modules,a.region,a.prelude,a.admission)

private theorem recovered {a b : Analysis} (h : report_prefix a = .ok b) :
    ∃ g m s r q meter, b = {a with
      program := g, map := m, selection := s, reports := r, rewrites := q, meter := meter} := by
  rw [report_prefix] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_,_⟩,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨⟨_,_,_,_⟩,_,h⟩ := returned h
    simp only [uncurry_apply_pair] at h
    obtain ⟨_,_,h⟩ := returned h
    split at h
    · obtain ⟨_,_,h⟩ := returned h
      cases Result.ok_injective h
      exact ⟨_,_,_,_,_,_,rfl⟩
    cases Result.ok_injective h
    exact ⟨_,_,_,_,_,_,rfl⟩
  cases Result.ok_injective h
  exact ⟨_,_,_,_,_,_,rfl⟩

/-- The stored root and the root passed to scope construction have
different lifetimes. Only the latter is suppressed on refusal. -/
structure BeginFrame (l : Loaded) (a : Analysis) (old : Option reports.Reports)
    (root : Option graph.Instance) : Prop where
  document : a.document = l.document
  deferred : a.deferred = l.deferred
  program : a.program = l.program
  stored : a.root = l.root
  prelude : a.prelude = l.prelude
  region : a.region = l.region
  modules : a.modules = l.modules
  provisional : a.provisional = l.modules.missing
  clause : a.clause = none
  withheld : a.withheld = none
  admission : a.admission = none
  original : old = if l.modules.missing then some l.initial else none
  initial : l.modules.missing = false → a.reports = l.initial
  tested : preflight.source l.program l.root l.modules.enabled = .ok a.structural
  admitted : root = if a.structural.isSome then none else
    if a.meter.failure.isSome then none else l.root
  scopes : scope.build l.program l.prelude root = .ok a.scopes
  facts : «structure».Facts.empty l.prelude = .ok a.facts
  map : overlay.Map.empty = .ok a.map
  selection : signature.Selection.empty = .ok a.selection
  rewrites : rewrite.Rewrites.empty = .ok a.rewrites
  exposure : exposure.Exposure.withheld = .ok a.exposure

theorem begin_frame {l a old root} (call : katlang_kernel.begin l = .ok (a,old,root)) :
    BeginFrame l a old root := by
  rw [katlang_kernel.begin] at call
  obtain ⟨⟨d,r,o⟩,read,call⟩ := returned call
  have sinks : d = l.document ∧ o = (if l.modules.missing then some l.initial else none) ∧
      (l.modules.missing = false → r = l.initial) := by
    split at read
    · rename_i missing
      obtain ⟨_,_,read⟩ := returned read
      cases Result.ok_injective read
      simp [missing]
    rename_i present
    cases Result.ok_injective read
    simp [present]
  iterate 4 obtain ⟨_,_,call⟩ := returned call
  obtain ⟨m,_,call⟩ := returned call
  obtain ⟨pre,test,call⟩ := returned call
  obtain ⟨⟨meter,start⟩,gate,call⟩ := returned call
  have admitted : start = if pre.isSome then none else
      if meter.failure.isSome then none else l.root := by
    cases hp : pre.isSome <;> cases hm : m.failure.isSome <;>
      simp only [core.option.Option.is_some,hp,hm,Bool.false_eq_true,↓reduceIte,bind_ok] at gate <;>
      cases Result.ok_injective gate <;> simp [hm]
  obtain ⟨_,built,call⟩ := returned call
  obtain ⟨_,facts,call⟩ := returned call
  obtain ⟨_,map,call⟩ := returned call
  obtain ⟨_,selection,call⟩ := returned call
  obtain ⟨_,rewrites,call⟩ := returned call
  obtain ⟨_,exposure,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨sinks.1,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,sinks.2.1,sinks.2.2,
    test,admitted,built,facts,map,selection,rewrites,exposure⟩

/-- Diagnostic recovery may update the meter. It cannot grant an
admission, replace a deferred table or select a different root. -/
theorem recovery_frame {a b} (call : report_prefix a = .ok b) :
    b.deferred = a.deferred ∧ b.scopes = a.scopes ∧ b.root = a.root := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := recovered call
  exact ⟨rfl,rfl,rfl⟩

/-- Diagnostic recovery can rebuild the earlier clauses. It preserves
the submitted document, module context, root and withheld sink. -/
private theorem resolution_context {a root b} (h : resolve a root = .ok b) :
    b.document = a.document ∧ b.provisional = a.provisional ∧
    b.modules = a.modules ∧ b.region = a.region ∧ b.prelude = a.prelude ∧
    b.admission = a.admission ∧ b.root = a.root ∧ b.withheld = a.withheld ∧
    b.clause = a.clause := by
  rw [resolve] at h
  obtain ⟨⟨_,_,_,_⟩,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨⟨_,_,_⟩,_,h⟩ := returned h
  obtain ⟨⟨_,_,_,_⟩,_,h⟩ := returned h
  obtain ⟨⟨_,_,_,_,_⟩,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  split at h
  · obtain ⟨_,_,h⟩ := returned h
    cases Result.ok_injective h
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  dsimp only at h
  split at h
  case' isTrue =>
    obtain ⟨_,_,h⟩ := returned h
    split at h
    · obtain ⟨_,_,h⟩ := returned h
      cases Result.ok_injective h
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  all_goals
    split at h
    · obtain ⟨_,recover,h⟩ := returned h
      obtain ⟨_,_,_,_,_,_,rfl⟩ := recovered recover
      cases Result.ok_injective h
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    cases Result.ok_injective h
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem resolution_frame {a root b} (h : resolve a root = .ok b) :
    b.document = a.document ∧ b.provisional = a.provisional ∧
    b.modules = a.modules ∧ b.region = a.region ∧ b.prelude = a.prelude ∧
    b.admission = a.admission ∧ b.root = a.root ∧ b.withheld = a.withheld := by
  obtain ⟨d,p,m,r,f,u,i,w,_⟩ := resolution_context h
  exact ⟨d,p,m,r,f,u,i,w⟩

theorem resolution_clause {a root b} (h : resolve a root = .ok b) :
    b.clause = a.clause :=
  (resolution_context h).2.2.2.2.2.2.2.2

private theorem from_resolve {a root b} (h : resolve a root = .ok b) :
    source b = source a := by
  obtain ⟨d,p,m,r,f,u,_,_⟩ := resolution_frame h
  simp only [source,d,p,m,r,f,u]

private theorem context_checks {a id b} (h : check_reads a id = .ok b) :
    source b = source a ∧ b.clause = a.clause := by
  rw [check_reads] at h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  split at h
  · obtain ⟨_,_,h⟩ := returned h
    cases Result.ok_injective h
    exact ⟨rfl,rfl⟩
  cases Result.ok_injective h
  exact ⟨rfl,rfl⟩

private theorem from_checks {a id b} (h : check_reads a id = .ok b) :
    source b = source a :=
  (context_checks h).1

theorem checks_context {a id b} (h : check_reads a id = .ok b) :
    b.document = a.document ∧ b.clause = a.clause ∧ b.admission = a.admission := by
  obtain ⟨ctx,same⟩ := context_checks h
  simp only [source,Prod.mk.injEq] at ctx
  exact ⟨ctx.1,same,ctx.2.2.2.2.2⟩

private theorem from_classify {a flag b} (h : classify a flag = .ok b) :
    source b = source a := by
  rw [classify] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  simp only [uncurry_apply_pair] at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases Result.ok_injective h
          rfl
        have same := from_checks h
        exact same.trans rfl
      cases Result.ok_injective h
      rfl
    cases Result.ok_injective h
    rfl
  cases Result.ok_injective h
  rfl

/-- Reporting a limit, including an unconfirmed equation, can change
only the sink. With no stop even that sink is unchanged. -/
theorem limits_frame {a b} (call : check_limits a = .ok b) :
    ∃ r, b = {a with reports := r} ∧ (a.meter.failure = none → r = a.reports) := by
  rw [check_limits] at call
  cases h : a.meter.failure with
  | none =>
    rw [h] at call
    cases Result.ok_injective call
    exact ⟨a.reports,rfl,fun _ => rfl⟩
  | some reason =>
    rw [h] at call
    cases reason
    all_goals first
      | cases Result.ok_injective call
      | obtain ⟨_,_,call⟩ := returned call; cases Result.ok_injective call
    all_goals exact ⟨_,rfl,by simp⟩

private theorem context_limits {a b} (h : check_limits a = .ok b) :
    source b = source a ∧ b.clause = a.clause := by
  obtain ⟨_,rfl,_⟩ := limits_frame h
  exact ⟨rfl,rfl⟩

private theorem from_limits {a b} (h : check_limits a = .ok b) :
    source b = source a :=
  (context_limits h).1

theorem limits_context {a b} (h : check_limits a = .ok b) :
    b.document = a.document ∧ b.clause = a.clause ∧ b.admission = a.admission := by
  obtain ⟨ctx,same⟩ := context_limits h
  simp only [source,Prod.mk.injEq] at ctx
  exact ⟨ctx.1,same,ctx.2.2.2.2.2⟩

set_option maxHeartbeats 3200000 in
theorem retains {l a} (h : passes l = .ok a) :
    a.document = l.document ∧ a.provisional = l.modules.missing ∧
    a.modules = l.modules ∧ a.region = l.region ∧ a.prelude = l.prelude ∧
    a.admission = none := by
  rw [passes] at h
  obtain ⟨⟨base,old,root⟩,init,h⟩ := returned h
  have frame₀ := begin_frame init

  obtain ⟨a₀,res,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨_,cl,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨a₂,lim,h⟩ := returned h
  have frame : source a = source a₂ := by
    split at h
    · cases Result.ok_injective h
      rfl
    obtain ⟨_,_,h⟩ := returned h
    cases Result.ok_injective h
    rfl
  have kept : source a = source base :=
    frame.trans ((from_limits lim).trans ((from_classify cl).trans
      (show source a₀ = source base from from_resolve res)))
  simpa only [source,frame₀.document,frame₀.provisional,frame₀.modules,frame₀.region,frame₀.prelude,
    frame₀.admission,Prod.mk.injEq] using kept

theorem decision (a : Analysis) :
    ∃ b, eligible a = .ok b ∧ (b = true ↔ Eligible a) := by
  simp only [eligible,diagnostics.Notices.blocked,bind_ok]
  simp [Eligible,core.option.Option.is_none]
  split_ifs <;> simp_all

theorem decided (a : Analysis) : eligible a = .ok true ↔ Eligible a := by
  obtain ⟨b,ret,iff⟩ := decision a
  simpa [ret] using iff

/-- Recording a successful check can update deferred state only. -/
theorem recorded {a b} (h : materialization.record_admission a = .ok b) :
    ∃ d, b = {a with deferred := d} ∧ d.admitted = true := by
  rw [materialization.record_admission] at h
  obtain ⟨_,_,h⟩ := returned h
  cases Result.ok_injective h
  exact ⟨_,rfl,rfl⟩

theorem on_root {a b id} (h : publish a = .ok b)
    (ready : Eligible a) (root : a.root = some id) :
    ∃ v g d, admission.check_root a.program id = .ok (v,g) ∧
      b = { a with program := g, admission := some v, deferred := d, modules := {a.modules with published := true} } ∧
      (v = .Admitted → d.admitted = true) ∧ (v ≠ .Admitted → d = a.deferred) := by
  rw [publish,(decided a).mpr ready,bind_ok,ite_eq_left rfl,root] at h
  obtain ⟨⟨v,g⟩,done,h⟩ := returned h
  dsimp only at h
  obtain ⟨ok,eq,h⟩ := returned h
  have yes : ok = true ↔ v = .Admitted := by
    cases v <;> cases Result.ok_injective eq <;> simp
  cases ok
  · cases Result.ok_injective h
    exact ⟨v,g,a.deferred,done,by rw [root],fun x => False.elim (Bool.false_ne_true (yes.mpr x)),fun _ => rfl⟩
  rw [ite_eq_left rfl] at h
  obtain ⟨_,registered,h⟩ := returned h
  obtain ⟨d,rfl,ok⟩ := recorded registered
  cases Result.ok_injective h
  exact ⟨v,g,d,done,by rw [root],fun _ => ok,fun no => False.elim (no (yes.mp rfl))⟩

/-- An eligible root becomes a block expression in this very graph. The
empty access slice belongs to that expression check. A provisional tree
never reaches the check. -/
theorem submitted {a b} (h : publish a = .ok b) (fresh : a.admission = none) :
    b.document = a.document ∧ b.provisional = a.provisional ∧
    b.modules.missing = a.modules.missing ∧ (b.modules.published = true ↔ Eligible b) ∧
    (b.admission.isSome = true ↔ Admissible b) ∧
    (∀ v, b.admission = some v →
      ∃ s root node g, lift (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok s ∧
        a.root = some root ∧ b.root = some root ∧
        graph.Graph.expression a.program (.Block root) none = .ok (node,g) ∧
        admission.check_program g s (.Expression node) = .ok (v,b.program)) := by
  obtain ⟨flag,read,iff⟩ := decision a
  cases flag
  · rw [publish,read,bind_ok,ite_eq_right Bool.false_ne_true] at h
    cases Result.ok_injective h
    have no : ¬ Eligible a := by simpa using iff
    refine ⟨rfl,rfl,rfl,iff,?_,?_⟩
    · change a.admission.isSome = true ↔ Eligible a ∧ _
      simp [no,fresh]
    simp [fresh]
  cases root : a.root with
  | none =>
    rw [publish,read,bind_ok,ite_eq_left rfl,root] at h
    cases Result.ok_injective h
    refine ⟨rfl,rfl,rfl,iff,?_,?_⟩ <;> simp [Admissible,fresh,Eligible]
  | some id =>
    obtain ⟨verdict,_,_,done,rfl,_,_⟩ := on_root h (iff.mp rfl) root
    refine ⟨rfl,rfl,rfl,?_,?_,?_⟩
    · simpa only [Eligible] using iff
    · exact ⟨fun _ => ⟨iff.mp rfl,by simp [root]⟩,fun _ => rfl⟩
    intro v read
    cases Option.some.inj read
    rw [admission.check_root] at done
    obtain ⟨⟨node,g⟩,wrap,done⟩ := returned done
    obtain ⟨s,empty,done⟩ := returned done
    exact ⟨s,id,node,g,empty,rfl,root,wrap,done⟩

theorem normal {t inputs} (fits : ¬ Loading.Over t inputs) (cap profile ops policy) :
    with_modules t cap profile ops policy inputs =
      (do let d ← parser.parse t cap profile
          let l ← acquire t d profile ops policy inputs
          katlang_kernel.complete l) := by
  rw [with_modules.eq_def]
  cases inputs with
  | none => rfl
  | some table =>
    dsimp only
    split
    · rename_i small
      split
      · rename_i large
        exact (fits ⟨table,rfl,by simpa [lexer.MAX_SOURCE] using small,
          by simpa using large⟩).elim
      rfl
    rfl

theorem entry {t cap profile ops policy inputs a}
    (h : with_modules t cap profile ops policy inputs = .ok a)
    (fits : ¬ Loading.Over t inputs) :
    parser.parse t cap profile = .ok a.document ∧ a.provisional = a.modules.missing ∧
      (a.modules.published = true ↔ Eligible a) ∧
      (a.admission.isSome = true ↔ Admissible a) := by
  rw [normal fits] at h
  obtain ⟨d,get,h⟩ := returned h
  obtain ⟨l,load,h⟩ := returned h
  rw [katlang_kernel.complete] at h
  obtain ⟨next,run,h⟩ := returned h
  obtain ⟨doc,missing,mods,_,_,prior⟩ := retains run
  obtain ⟨fresh,same,status,marked,eligible,_⟩ := submitted h prior
  exact ⟨by rw [fresh,doc,written load,get],by rw [same,missing,status,mods],marked,eligible⟩

theorem process {t a} (h : analyze t lexer.MAX_NOTICES .Native = .ok a) :
    parser.parse t lexer.MAX_NOTICES .Native = .ok a.document ∧
      (a.admission.isSome = true ↔ Admissible a) := by
  rw [analyze] at h
  obtain ⟨_,_,h⟩ := returned h
  rw [katlang_kernel.process] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨read,_,_,eligible⟩ := entry h (by simp [Loading.Over])
  exact ⟨read,eligible⟩

def Projects (t : Text) (a : Analysis) (out : Delivery) : Prop :=
  out.input = a ∧ match a.admission, a.root with
  | some .Admitted, some id =>
    ∃ r, project_execution t a id = .ok r ∧ out.execution = some r
  | _, _ => out.execution = none

theorem no_admission (t : Text) (a : Analysis) (stop : a.admission ≠ some .Admitted) :
    deliver t a = .ok ⟨a,none⟩ := by
  cases v : a.admission with
  | none =>
    have eq : { a with admission := none } = a := by rw [←v]
    simp [deliver,v,eq]
  | some r =>
    have eq : {a with admission := some r} = a := by rw [←v]
    cases r <;> simp [deliver,v,eq]
    exact (stop v).elim

theorem on_approval (t : Text) (a : Analysis) (yes : a.admission = some .Admitted) :
    deliver t a = (match a.root with
      | none => .ok ⟨a,none⟩
      | some root => do
        let r ← project_execution t a root
        Result.ok ⟨a,some r⟩) := by
  have eq : {a with admission := some .Admitted} = a := by rw [←yes]
  simp [deliver,yes,eq]
  cases a.root <;> rfl

/-- Every return retains the input. Execution is absent unless the
actual admission succeeded on a present root. -/
theorem finish {t a out} (h : deliver t a = .ok out) : Projects t a out := by
  by_cases yes : a.admission = some .Admitted
  · rw [on_approval _ _ yes] at h
    cases root : a.root with
    | none =>
      simp [root] at h
      subst out
      simp [Projects,root,yes]
    | some id =>
      simp only [root] at h
      obtain ⟨r,ran,h⟩ := returned h
      cases Result.ok_injective h
      exact ⟨rfl,by rw [yes,root];exact ⟨r,ran,rfl⟩⟩
  rw [no_admission _ _ yes] at h
  cases Result.ok_injective h
  refine ⟨rfl,?_⟩
  cases v : a.admission with
  | none => rfl
  | some code =>
    cases code <;> first | rfl | exact (yes v).elim

end RustM4.Route
