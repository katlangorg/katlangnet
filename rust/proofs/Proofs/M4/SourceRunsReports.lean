import Proofs.M4.SourceRunsCommand
import Proofs.M4.Reports
import Proofs.M4.Iteration

/-! The two reports of a program keep a prefix of their history that depends
on the capacity. Their copies keep the complete history and the capacity
beside it, and no step reads the capacity. So one run covers every capacity. -/

open RustM4.SourceRuns
open Aeneas.Std katlang_kernel

copy_types katlang_kernel.diagnostics.Diagnostic, katlang_kernel.reports.Notice,
  katlang_kernel.diagnostics.Limits, katlang_kernel.scope.Index katlang_kernel.graph.Site
copy_runs katlang_kernel.diagnostics.Limits.including katlang_kernel.scope.Index.new

namespace KernelRuns

/-- The history has the newest report first. -/
structure diagnostics.Notices where
  history : List diagnostics.Diagnostic
  errors : Nat
  first_error : Option diagnostics.Diagnostic
  count : Nat
  capacity : Nat
  limits : diagnostics.Limits

/-- Both histories have the newest report first. -/
structure reports.Reports where
  early : List diagnostics.Diagnostic
  late : List reports.Notice
  capacity : Nat
  syntax_errors : Nat
  errors : Nat
  count : Nat
  refused : Bool
  imports : scope.Index graph.Site

end KernelRuns

namespace RustM4.SourceRuns

local notation "Diag" => KernelRuns.diagnostics.Diagnostic.same
local notation "Note" => KernelRuns.reports.Notice.same
local notation "Imports" => KernelRuns.scope.Index.same KernelRuns.graph.Site graph.Site KernelRuns.graph.Site.same

/-- The copy knows the complete history `ds`. -/
structure Kept (n' : KernelRuns.diagnostics.Notices) (n : diagnostics.Notices)
    (ds : List diagnostics.Diagnostic) : Prop where
  history : Items Diag n'.history.reverse ds
  retains : RustM3.Retains n ds n'.capacity
  errors : n.errors.val = n'.errors
  first : Opt Diag n'.first_error n.first_error
  count : n.count.val = n'.count
  limits : KernelRuns.diagnostics.Limits.same n'.limits n.limits

/-- The copy knows both histories. -/
structure Told (r' : KernelRuns.reports.Reports) (r : reports.Reports)
    (es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Prop where
  early : Items Diag r'.early.reverse es
  late : Items Note r'.late.reverse ls
  summary : Reporting.Summary r es ls r'.capacity
  syntax_errors : r.syntax_errors.val = r'.syntax_errors
  errors : r.errors.val = r'.errors
  count : r.count.val = r'.count
  refused : r'.refused = r.refused
  imports : Imports r'.imports r.imports

end RustM4.SourceRuns

namespace KernelRuns

open RustM4.SourceRuns

def diagnostics.Notices.same (n' : diagnostics.Notices) (n : katlang_kernel.diagnostics.Notices) : Prop :=
  ∃ ds, Kept n' n ds

def reports.Reports.same (r' : reports.Reports) (r : katlang_kernel.reports.Reports) : Prop :=
  ∃ es ls, Told r' r es ls

noncomputable def diagnostics.Notices.new (cap : Nat) : Option diagnostics.Notices :=
  some ⟨[],0,none,0,cap,⟨false,false,false,false⟩⟩

noncomputable def diagnostics.Notices.report (n : diagnostics.Notices) (issue : diagnostics.Issue)
    (level : katlang_kernel.diagnostics.Severity) (site : Option source.Span) :
    Option diagnostics.Notices :=
  @diagnostics.Notices.rec (fun _ => Option diagnostics.Notices) (fun h e f c cap l =>
    @Option.rec diagnostics.Limits (fun _ => Option diagnostics.Notices) none (fun l1 =>
      @Bool.rec (fun _ => Option diagnostics.Notices) none
        (@katlang_kernel.diagnostics.Severity.rec (fun _ => Option diagnostics.Notices)
          (some ⟨⟨issue,site,level⟩ :: h,e,f,Nat.succ c,cap,l1⟩)
          (some ⟨⟨issue,site,level⟩ :: h,Nat.succ e,
            @Option.rec diagnostics.Diagnostic (fun _ => Option diagnostics.Diagnostic)
              (some ⟨issue,site,level⟩) (fun d => some d) f,Nat.succ c,cap,l1⟩) level)
        (Nat.ble (Nat.succ c) 4294967295))
      (diagnostics.Limits.including l issue)) n

noncomputable def reports.Reports.new (n : diagnostics.Notices) : Option reports.Reports :=
  @Option.rec (scope.Index graph.Site) (fun _ => Option reports.Reports) none (fun i =>
    some ⟨n.history,[],n.capacity,n.errors,n.errors,n.count,false,i⟩) (scope.Index.new graph.Site)

noncomputable def reports.Reports.with_capacity (cap : Nat) : Option reports.Reports :=
  @Option.rec (scope.Index graph.Site) (fun _ => Option reports.Reports) none (fun i =>
    some ⟨[],[],cap,0,0,0,false,i⟩) (scope.Index.new graph.Site)

noncomputable def reports.Reports.record (r : reports.Reports) (phase : katlang_kernel.reports.Phase)
    (site : Option graph.Site) (reason : reports.Reason)
    (level : katlang_kernel.diagnostics.Severity) : Option reports.Reports :=
  @reports.Reports.rec (fun _ => Option reports.Reports) (fun es ls cap s e c f i =>
    @Bool.rec (fun _ => Option reports.Reports) none
      (@katlang_kernel.diagnostics.Severity.rec (fun _ => Option reports.Reports)
        (some ⟨es,⟨phase,site,reason,level⟩ :: ls,cap,s,e,Nat.succ c,f,i⟩)
        (some ⟨es,⟨phase,site,reason,level⟩ :: ls,cap,s,Nat.succ e,Nat.succ c,f,i⟩) level)
      (Nat.ble (Nat.succ c) 4294967295)) r

end KernelRuns

namespace RustM4.SourceRuns

theorem Items.snoc {α' α : Type} {R : α' → α → Prop} {l' : List α'} {l : List α} (h : Items R l'.reverse l)
    {x' : α'} {x : α} (hx : R x' x) : Items R (x' :: l').reverse (l ++ [x]) := by
  rw [List.reverse_cons]; exact h.append (.cons _ _ hx _ _ .nil)

theorem limits_new : KernelRuns.diagnostics.Limits.same ⟨false,false,false,false⟩ (RustM3.limits []) :=
  .mk _ _ rfl _ _ rfl _ _ rfl _ _ rfl

/-- Steps of the first report. -/
theorem notices_new (c' : Nat) (c : Usize) (h : Num c' c) :
    Runs KernelRuns.diagnostics.Notices.same (KernelRuns.diagnostics.Notices.new c')
      (diagnostics.Notices.new c) := by
  intro n' e
  cases e; cases h
  obtain ⟨n,run,keep⟩ := RustM3.open_sink c
  refine ⟨n,run,[],⟨.nil,keep,?_,?_,?_,?_⟩⟩
  · rw [keep.errors]; rfl
  · rw [keep.first]; exact .none
  · rw [keep.total]; rfl
  · rw [keep.recorded]; exact limits_new

theorem notices_report (n' : KernelRuns.diagnostics.Notices) (n : diagnostics.Notices)
    (h : KernelRuns.diagnostics.Notices.same n' n) (i' : KernelRuns.diagnostics.Issue)
    (i : diagnostics.Issue) (hi : KernelRuns.diagnostics.Issue.same i' i)
    (s' s : diagnostics.Severity) (hs : s' = s) (l' : Option KernelRuns.source.Span)
    (l : Option source.Span) (hl : Opt KernelRuns.source.Span.same l' l) :
    Runs KernelRuns.diagnostics.Notices.same (KernelRuns.diagnostics.Notices.report n' i' s' l')
      (diagnostics.Notices.report n i s l) := by
  intro m' e
  subst hs
  obtain ⟨ds,k⟩ := h
  obtain ⟨h,e0,f,c,cap,lim⟩ := n'
  have one : KernelRuns.diagnostics.Diagnostic.same ⟨i',l',s'⟩ ⟨i,l,s'⟩ := .mk _ _ hi _ _ hl _ _ rfl
  change @Option.rec _ (fun _ => Option KernelRuns.diagnostics.Notices) none _
    (KernelRuns.diagnostics.Limits.including lim i') = _ at e
  cases c1 : KernelRuns.diagnostics.Limits.including lim i' with
  | none => rw [c1] at e; cases e
  | some l1 =>
    rw [c1] at e
    change @Bool.rec (fun _ => Option KernelRuns.diagnostics.Notices) none _
      (Nat.ble (Nat.succ c) 4294967295) = _ at e
    cases c2 : Nat.ble (Nat.succ c) 4294967295 with
    | false => rw [c2] at e; cases e
    | true =>
      rw [c2] at e
      have room : c < Usize.max := usize_room (Nat.le_of_ble_eq_true c2)
      have total : ds.length = c := by rw [← k.retains.total]; exact k.count
      obtain ⟨m,run,keep⟩ := RustM3.record n ds cap ⟨i,l,s'⟩ k.retains (by rw [total]; exact room)
      obtain ⟨l2,q,sl⟩ := KernelRuns.diagnostics.Limits.including.same _ _ k.limits _ _ hi _ c1
      have q2 := RustM3.limits_append ds ⟨i,l,s'⟩
      rw [← k.retains.recorded] at q2
      have eq := Result.ok_injective (q.symm.trans q2)
      rw [eq,← keep.recorded] at sl
      have count : m.count.val = Nat.succ c := by rw [keep.total,List.length_append,total]; rfl
      have errors := k.errors
      rw [k.retains.errors] at errors
      have first := k.first
      rw [k.retains.first] at first
      refine ⟨m,run,ds ++ [⟨i,l,s'⟩],?_⟩
      cases s' with
      | Warning =>
        cases e
        refine ⟨Items.snoc k.history one,keep,?_,?_,count,sl⟩
        · rw [keep.errors,List.countP_append,errors]; rfl
        · rw [keep.first,List.find?_append]
          simpa [RustM3.errorBit] using first
      | Error =>
        cases e
        refine ⟨Items.snoc k.history one,keep,?_,?_,count,sl⟩
        · rw [keep.errors,List.countP_append,errors]; rfl
        · rw [keep.first,List.find?_append]
          change Opt _ (@Option.rec _ (fun _ => Option KernelRuns.diagnostics.Diagnostic) _ _ f) _
          have first : Opt KernelRuns.diagnostics.Diagnostic.same f (ds.find? RustM3.errorBit) := first
          generalize ds.find? RustM3.errorBit = g at first ⊢
          cases first with
          | none => simpa [RustM3.errorBit] using Opt.some _ _ one
          | some a' a r => exact .some _ _ r

theorem notices_errors (n' : KernelRuns.diagnostics.Notices) (n : diagnostics.Notices)
    (h : KernelRuns.diagnostics.Notices.same n' n) : Num n'.errors n.errors := h.elim fun _ k => k.errors
theorem notices_first (n' : KernelRuns.diagnostics.Notices) (n : diagnostics.Notices)
    (h : KernelRuns.diagnostics.Notices.same n' n) :
    Opt KernelRuns.diagnostics.Diagnostic.same n'.first_error n.first_error := h.elim fun _ k => k.first
theorem notices_count (n' : KernelRuns.diagnostics.Notices) (n : diagnostics.Notices)
    (h : KernelRuns.diagnostics.Notices.same n' n) : Num n'.count n.count := h.elim fun _ k => k.count
theorem notices_capacity (n' : KernelRuns.diagnostics.Notices) (n : diagnostics.Notices)
    (h : KernelRuns.diagnostics.Notices.same n' n) : Num n'.capacity n.capacity :=
  h.elim fun _ k => k.retains.bound
theorem notices_limits (n' : KernelRuns.diagnostics.Notices) (n : diagnostics.Notices)
    (h : KernelRuns.diagnostics.Notices.same n' n) :
    KernelRuns.diagnostics.Limits.same n'.limits n.limits := h.elim fun _ k => k.limits

/-- The copy knows the retained prefix only when nothing was reported. -/
noncomputable def noPrefix (n' : KernelRuns.diagnostics.Notices) :
    Option (Vect KernelRuns.diagnostics.Diagnostic) :=
  @List.rec _ (fun _ => Option (Vect KernelRuns.diagnostics.Diagnostic)) (some Vect.empty)
    (fun _ _ _ => none) n'.history
noncomputable def noDropped (n' : KernelRuns.diagnostics.Notices) : Option (Option diagnostics.Severity) :=
  @List.rec _ (fun _ => Option (Option diagnostics.Severity)) (some none) (fun _ _ _ => none) n'.history

theorem Kept.silent {n' : KernelRuns.diagnostics.Notices} {n : diagnostics.Notices}
    {ds : List diagnostics.Diagnostic} (k : Kept n' n ds) (e : n'.history = []) : ds = [] := by
  have := k.history
  rw [e] at this
  cases this
  rfl

theorem notices_prefix (n' : KernelRuns.diagnostics.Notices) (n : diagnostics.Notices)
    (h : KernelRuns.diagnostics.Notices.same n' n) :
    Part (Vec KernelRuns.diagnostics.Diagnostic.same) (noPrefix n') n.prefix := by
  intro v e
  obtain ⟨ds,k⟩ := h
  unfold noPrefix at e
  cases c : n'.history with
  | cons _ _ => rw [c] at e; cases e
  | nil =>
    rw [c] at e; cases e
    unfold Vec
    rw [k.retains.stored,k.silent c,List.take_nil]
    exact .empty

theorem notices_dropped (n' : KernelRuns.diagnostics.Notices) (n : diagnostics.Notices)
    (h : KernelRuns.diagnostics.Notices.same n' n) : Part (Opt Eq) (noDropped n') n.dropped := by
  intro v e
  obtain ⟨ds,k⟩ := h
  unfold noDropped at e
  cases c : n'.history with
  | cons _ _ => rw [c] at e; cases e
  | nil =>
    rw [c] at e; cases e
    rw [k.retains.missing,k.silent c,List.drop_nil]
    exact .none

/-! Steps of the second report. -/

theorem reports_new (n' : KernelRuns.diagnostics.Notices) (n : diagnostics.Notices)
    (h : KernelRuns.diagnostics.Notices.same n' n) :
    Runs KernelRuns.reports.Reports.same (KernelRuns.reports.Reports.new n') (reports.Reports.new n) := by
  intro r' e
  obtain ⟨ds,k⟩ := h
  unfold KernelRuns.reports.Reports.new at e
  cases c : KernelRuns.scope.Index.new KernelRuns.graph.Site with
  | none => rw [c] at e; cases e
  | some i' =>
    rw [c] at e; cases e
    obtain ⟨i,q,si⟩ := KernelRuns.scope.Index.new.same _ graph.Site KernelRuns.graph.Site.same _ c
    obtain ⟨r,run,sum⟩ := Reporting.start n k.retains
    have run2 := run
    simp only [reports.Reports.new,lift,bind_ok,q] at run2
    have eq := Result.ok_injective run2
    refine ⟨r,run,ds,[],⟨k.history,.nil,sum,?_,?_,?_,?_,?_⟩⟩
    · rw [← eq]; exact k.errors
    · rw [← eq]; exact k.errors
    · rw [← eq]; exact k.count
    · rw [← eq]
    · rw [← eq]; exact si

theorem reports_with (c' : Nat) (c : Usize) (h : Num c' c) :
    Runs KernelRuns.reports.Reports.same (KernelRuns.reports.Reports.with_capacity c')
      (reports.Reports.with_capacity c) := by
  intro r' e
  cases h
  unfold KernelRuns.reports.Reports.with_capacity at e
  cases c1 : KernelRuns.scope.Index.new KernelRuns.graph.Site with
  | none => rw [c1] at e; cases e
  | some i' =>
    rw [c1] at e; cases e
    obtain ⟨i,q,si⟩ := KernelRuns.scope.Index.new.same _ graph.Site KernelRuns.graph.Site.same _ c1
    obtain ⟨r,run,sum⟩ := Reporting.empty c
    have run2 := run
    simp only [reports.Reports.with_capacity,bind_ok,q] at run2
    have eq := Result.ok_injective run2
    refine ⟨r,run,[],[],⟨.nil,.nil,sum,?_,?_,?_,?_,?_⟩⟩
    · rw [← eq]; rfl
    · rw [← eq]; rfl
    · rw [← eq]; rfl
    · rw [← eq]
    · rw [← eq]; exact si

/-- Recording keeps the refusal flag and the import sites. -/
theorem record_frame {r s : reports.Reports} {p site reason level}
    (run : reports.Reports.record r p site reason level = .ok s) :
    s.refused = r.refused ∧ s.imports = r.imports := by
  cases level <;> simp only [reports.Reports.record,lift,bind_ok,ite_true,
    Bool.false_eq_true,ite_false,ite_self] at run
  all_goals split at run
  · obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩
  · split at run <;> cases Result.ok_injective run <;> exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩
  cases Result.ok_injective run
  exact ⟨rfl,rfl⟩

theorem reports_record (r' : KernelRuns.reports.Reports) (r : reports.Reports)
    (h : KernelRuns.reports.Reports.same r' r) (p' p : reports.Phase) (hp : p' = p)
    (l' : Option KernelRuns.graph.Site) (l : Option graph.Site) (hl : Opt KernelRuns.graph.Site.same l' l)
    (w' : KernelRuns.reports.Reason) (w : reports.Reason) (hw : KernelRuns.reports.Reason.same w' w)
    (s' s : diagnostics.Severity) (hs : s' = s) :
    Runs KernelRuns.reports.Reports.same (KernelRuns.reports.Reports.record r' p' l' w' s')
      (reports.Reports.record r p l w s) := by
  intro m' e
  subst hs; subst hp
  obtain ⟨es,ls,k⟩ := h
  obtain ⟨h1,h2,cap,sy,er,c,f,ix⟩ := r'
  have one : KernelRuns.reports.Notice.same ⟨p',l',w',s'⟩ ⟨p',l,w,s'⟩ := .mk _ _ rfl _ _ hl _ _ hw _ _ rfl
  change @Bool.rec (fun _ => Option KernelRuns.reports.Reports) none _
    (Nat.ble (Nat.succ c) 4294967295) = _ at e
  cases c2 : Nat.ble (Nat.succ c) 4294967295 with
  | false => rw [c2] at e; cases e
  | true =>
    rw [c2] at e
    have room : c < Usize.max := usize_room (Nat.le_of_ble_eq_true c2)
    have total : es.length + ls.length = c := by rw [← k.summary.total]; exact k.count
    obtain ⟨m,run,sum⟩ := Reporting.record r es ls cap ⟨p',l,w,s'⟩ k.summary (by rw [total]; exact room)
    obtain ⟨refused,imports⟩ := record_frame run
    have count : m.count.val = Nat.succ c := by
      rw [sum.total,List.length_append,← Nat.add_assoc,total]; rfl
    have syn : m.syntax_errors.val = sy := by rw [sum.syntaxErrors,← k.summary.syntaxErrors]; exact k.syntax_errors
    have errors := k.errors
    rw [k.summary.errors] at errors
    refine ⟨m,run,es,ls ++ [⟨p',l,w,s'⟩],?_⟩
    cases s' with
    | Warning =>
      cases e
      refine ⟨k.early,Items.snoc k.late one,sum,syn,?_,count,k.refused.trans refused.symm,imports ▸ k.imports⟩
      rw [sum.errors,List.countP_append,← Nat.add_assoc,errors]; rfl
    | Error =>
      cases e
      refine ⟨k.early,Items.snoc k.late one,sum,syn,?_,count,k.refused.trans refused.symm,imports ▸ k.imports⟩
      rw [sum.errors,List.countP_append,← Nat.add_assoc,errors]; rfl

theorem reports_syntax (r' : KernelRuns.reports.Reports) (r : reports.Reports)
    (h : KernelRuns.reports.Reports.same r' r) : Num r'.syntax_errors r.syntax_errors :=
  h.elim fun _ h => h.elim fun _ k => k.syntax_errors
theorem reports_errors (r' : KernelRuns.reports.Reports) (r : reports.Reports)
    (h : KernelRuns.reports.Reports.same r' r) : Num r'.errors r.errors :=
  h.elim fun _ h => h.elim fun _ k => k.errors
theorem reports_count (r' : KernelRuns.reports.Reports) (r : reports.Reports)
    (h : KernelRuns.reports.Reports.same r' r) : Num r'.count r.count :=
  h.elim fun _ h => h.elim fun _ k => k.count
theorem reports_refused (r' : KernelRuns.reports.Reports) (r : reports.Reports)
    (h : KernelRuns.reports.Reports.same r' r) : r'.refused = r.refused :=
  h.elim fun _ h => h.elim fun _ k => k.refused
theorem reports_imports (r' : KernelRuns.reports.Reports) (r : reports.Reports)
    (h : KernelRuns.reports.Reports.same r' r) :
    KernelRuns.scope.Index.same KernelRuns.graph.Site graph.Site KernelRuns.graph.Site.same
      r'.imports r.imports :=
  h.elim fun _ h => h.elim fun _ k => k.imports

noncomputable def setRefused (r : KernelRuns.reports.Reports) (b : Bool) : KernelRuns.reports.Reports :=
  @KernelRuns.reports.Reports.rec (fun _ => KernelRuns.reports.Reports)
    (fun es ls cap s e c _ i => ⟨es,ls,cap,s,e,c,b,i⟩) r
noncomputable def setImports (r : KernelRuns.reports.Reports)
    (i : KernelRuns.scope.Index KernelRuns.graph.Site) : KernelRuns.reports.Reports :=
  @KernelRuns.reports.Reports.rec (fun _ => KernelRuns.reports.Reports)
    (fun es ls cap s e c b _ => ⟨es,ls,cap,s,e,c,b,i⟩) r

theorem reports_setRefused (r' : KernelRuns.reports.Reports) (r : reports.Reports)
    (h : KernelRuns.reports.Reports.same r' r) (b' b : Bool) (hb : b' = b) :
    KernelRuns.reports.Reports.same (setRefused r' b') { r with refused := b } := by
  obtain ⟨es,ls,k⟩ := h
  have := k.summary
  exact ⟨es,ls,⟨k.early,k.late,⟨this.1,this.2,this.3,this.4,this.5,this.6⟩,k.syntax_errors,k.errors,
    k.count,hb,k.imports⟩⟩
theorem reports_setImports (r' : KernelRuns.reports.Reports) (r : reports.Reports)
    (h : KernelRuns.reports.Reports.same r' r) (i' : KernelRuns.scope.Index KernelRuns.graph.Site)
    (i : scope.Index graph.Site)
    (hi : KernelRuns.scope.Index.same KernelRuns.graph.Site graph.Site KernelRuns.graph.Site.same i' i) :
    KernelRuns.reports.Reports.same (setImports r' i') { r with imports := i } := by
  obtain ⟨es,ls,k⟩ := h
  have := k.summary
  exact ⟨es,ls,⟨k.early,k.late,⟨this.1,this.2,this.3,this.4,this.5,this.6⟩,k.syntax_errors,k.errors,
    k.count,k.refused,hi⟩⟩

end RustM4.SourceRuns

copy_given katlang_kernel.diagnostics.Notices.new same := RustM4.SourceRuns.notices_new
copy_given katlang_kernel.diagnostics.Notices.report same := RustM4.SourceRuns.notices_report
copy_given katlang_kernel.diagnostics.Notices.errors same := RustM4.SourceRuns.notices_errors
copy_given katlang_kernel.diagnostics.Notices.first_error same := RustM4.SourceRuns.notices_first
copy_given katlang_kernel.diagnostics.Notices.count same := RustM4.SourceRuns.notices_count
copy_given katlang_kernel.diagnostics.Notices.capacity same := RustM4.SourceRuns.notices_capacity
copy_given katlang_kernel.diagnostics.Notices.limits same := RustM4.SourceRuns.notices_limits
copy_given katlang_kernel.diagnostics.Notices.prefix part := RustM4.SourceRuns.notices_prefix
copy_given katlang_kernel.diagnostics.Notices.dropped part := RustM4.SourceRuns.notices_dropped
copy_given katlang_kernel.reports.Reports.new same := RustM4.SourceRuns.reports_new
copy_given katlang_kernel.reports.Reports.with_capacity same := RustM4.SourceRuns.reports_with
copy_given katlang_kernel.reports.Reports.record same := RustM4.SourceRuns.reports_record
copy_given katlang_kernel.reports.Reports.syntax_errors same := RustM4.SourceRuns.reports_syntax
copy_given katlang_kernel.reports.Reports.errors same := RustM4.SourceRuns.reports_errors
copy_given katlang_kernel.reports.Reports.count same := RustM4.SourceRuns.reports_count
copy_given katlang_kernel.reports.Reports.refused same := RustM4.SourceRuns.reports_refused
copy_given katlang_kernel.reports.Reports.imports same := RustM4.SourceRuns.reports_imports
copy_given katlang_kernel.reports.Reports.refused set := RustM4.SourceRuns.reports_setRefused
copy_given katlang_kernel.reports.Reports.imports set := RustM4.SourceRuns.reports_setImports
