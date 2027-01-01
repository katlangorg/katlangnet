import Proofs.M4.SourceScheduledReportsSave
import Proofs.M4.NoticeCalls
import Proofs.M4.SourceScheduleStages

/-! Loading reports problems and never files the place of an import. The
first report state of every analysis therefore has an empty table. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas.Std katlang_kernel Access.Root

variable {α β : Type} {s t : reports.Reports}

private class Sink (α : Type) where
  bag : α → reports.Reports

private instance : Sink reports.Reports := ⟨fun r => r⟩
private instance {β : Type} : Sink (reports.Reports × β) := ⟨fun p => p.1⟩
private instance (priority := low) {α β : Type} [Sink β] : Sink (α × β) := ⟨fun p => Sink.bag p.2⟩

private abbrev Keeps (s : reports.Reports) {α} [Sink α] (m : Result α) :=
  Returns (fun p => (Sink.bag p).imports = s.imports) m

private theorem skip [Sink β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Keeps s (k a)) : Keeps s (Aeneas.Std.bind m k) := by
  intro b get
  obtain ⟨a,_,step⟩ := returned get
  exact tail a b step

private theorem chain [Sink α] [Sink β] {m : Result α} {k : α → Result β}
    (first : Keeps s m) (tail : ∀ a, Keeps (Sink.bag a) (k a)) :
    Keeps s (Aeneas.Std.bind m k) := by
  intro b get
  obtain ⟨a,call,step⟩ := returned get
  exact (tail a b step).trans (first a call)

private theorem halted [Sink α] (e : Error) : Keeps s (Result.fail e : Result α) := by
  simp [Keeps,Returns]

private theorem done [Sink α] (a : α) (same : (Sink.bag a).imports = s.imports) :
    Keeps s (.ok a) := by
  intro b get
  cases Result.ok_injective get
  exact same

private theorem recorded (s : reports.Reports) (p : reports.Phase) (loc : Option graph.Site)
    (why : reports.Reason) (level : diagnostics.Severity) :
    Keeps s (reports.Reports.record s p loc why level) := by
  intro t call
  cases level <;> simp only [reports.Reports.record,lift,bind_ok,ite_true,
    Bool.false_eq_true,ite_false,ite_self] at call
  all_goals split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  · split at call <;> cases Result.ok_injective call <;> rfl
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  cases Result.ok_injective call
  rfl

private theorem noted (s : reports.Reports) (p : reports.Phase) (loc : Option graph.Site)
    (why : reports.Reason) : Keeps s (reports.Reports.error s p loc why) :=
  recorded s p loc why .Error

local macro "keep_step" : tactic => `(tactic|
  first
  | with_reducible_and_instances apply halted
  | ((with_reducible_and_instances apply done); rfl)
  | with_reducible_and_instances apply noted
  | with_reducible_and_instances apply recorded
  | (with_reducible_and_instances apply chain; rotate_left; port_arg)
  | (with_reducible_and_instances apply skip; port_arg)
  | split
  | simp only [RustM4.Reporting.Pass.pair,Function.uncurry])

private theorem absentLoop (g key) : ∀ self cur found,
    Keeps self (modules.unavailable_loop g self key cur found) := by
  apply modules.unavailable_loop.fixpoint_induct g key
    (motive := fun loop => ∀ self cur found, Keeps self (loop self cur found))
  · frame_admissible
  intro loop ih self cur found
  dsimp only
  repeat' first | apply ih | keep_step

private theorem unavailable (g root p self) :
    Keeps self (modules.unavailable g root p self) := by
  unfold modules.unavailable
  repeat' first | with_reducible_and_instances apply absentLoop | keep_step

private theorem refuse (loader self site issue) :
    Keeps self (modules.acquire.Loader.refuse loader self site issue) := by
  unfold modules.acquire.Loader.refuse
  repeat' keep_step

private theorem warnings (r unit) : ∀ it self,
    Keeps self (modules.acquire.Loader.parsed_loop it self r unit) := by
  apply modules.acquire.Loader.parsed_loop.fixpoint_induct r unit
    (motive := fun loop => ∀ it self, Keeps self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first | apply ih | keep_step

private theorem parsed (loader g self r unit room) :
    Keeps self (modules.acquire.Loader.parsed loader g self r unit room) := by
  unfold modules.acquire.Loader.parsed
  repeat' first | with_reducible_and_instances apply warnings | with_reducible_and_instances apply refuse | keep_step

private theorem charge (loader self r n cache) :
    Keeps self (modules.acquire.cache.Loader.charge loader self r n cache) := by
  unfold modules.acquire.cache.Loader.charge
  repeat' first | with_reducible_and_instances apply refuse | keep_step

private theorem accept (loader g self r room text) :
    Keeps self (modules.acquire.Loader.accept loader g self r room text) := by
  unfold modules.acquire.Loader.accept
  repeat' first
    | with_reducible_and_instances apply refuse
    | with_reducible_and_instances apply charge
    | with_reducible_and_instances apply parsed
    | keep_step

private theorem fetch' (loader g self table r) :
    Keeps self (modules.acquire.Loader.fetch loader g self table r) := by
  unfold modules.acquire.Loader.fetch
  repeat' first | with_reducible_and_instances apply refuse | with_reducible_and_instances apply accept | keep_step

private theorem spelling (loader g self load c) :
    Keeps self (modules.acquire.Loader.spelling loader g self load c) := by
  unfold modules.acquire.Loader.spelling
  repeat' keep_step

private theorem hit (loader g self r unit) :
    Keeps self (modules.acquire.cache.Loader.hit loader g self r unit) := by
  unfold modules.acquire.cache.Loader.hit
  repeat' first | with_reducible_and_instances apply charge | keep_step

private theorem visit (loader g self table c load) :
    Keeps self (modules.acquire.Loader.visit loader g self table c load) := by
  unfold modules.acquire.Loader.visit
  repeat' first
    | with_reducible_and_instances apply spelling
    | with_reducible_and_instances apply refuse
    | apply fetch'
    | with_reducible_and_instances apply hit
    | keep_step

private theorem step (loader g self table task) :
    Keeps self (modules.acquire.Loader.step loader g self table task) := by
  unfold modules.acquire.Loader.step
  repeat' first | with_reducible_and_instances apply visit | keep_step

private theorem execute (table) : ∀ loader g self,
    Keeps self (modules.acquire.Loader.execute_loop loader g self table) := by
  apply modules.acquire.Loader.execute_loop.fixpoint_induct table
    (motive := fun loop => ∀ loader g self, Keeps self (loop loader g self))
  · frame_admissible
  intro loop ih loader g self
  dsimp only
  repeat' first | apply ih | with_reducible_and_instances apply step | keep_step

private theorem load (g root p settings table self) :
    Keeps self (modules.acquire.load g root p settings table self) := by
  unfold modules.acquire.load modules.acquire.Loader.execute
  repeat' first | with_reducible_and_instances apply unavailable | with_reducible_and_instances apply execute | keep_step

private theorem acquires {t d profile ops policy inputs l}
    (call : katlang_kernel.acquire t d profile ops policy inputs = .ok l) :
    Small l.initial.imports 0 := by
  rw [katlang_kernel.acquire] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨first,made,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,last⟩,loads,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  have same : last.imports = first.imports := load _ _ _ _ _ _ _ loads
  rw [reports.Reports.new] at made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨u,new,made⟩ := returned made
  obtain ⟨v,make,ok,none,_⟩ := Ownership.empty graph.Site
  cases Result.ok_injective (new.symm.trans make)
  dsimp only
  rw [same,← Result.ok_injective made]
  exact ⟨ok,by simp [none]⟩

/-- No import is filed when the analysis begins. -/
theorem first_reports {l a old root} (input : Schedule.Input l)
    (run : katlang_kernel.begin l = .ok (a,old,root)) : Small a.reports.imports 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,call,_⟩ := input
  have base := acquires call
  rw [katlang_kernel.begin] at run
  obtain ⟨⟨_,notices,_⟩,choice,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  change Small notices.imports 0
  split at choice
  · obtain ⟨r,made,choice⟩ := returned choice
    cases Result.ok_injective choice
    rw [reports.Reports.with_capacity] at made
    obtain ⟨u,new,made⟩ := returned made
    obtain ⟨v,make,ok,none,_⟩ := Ownership.empty graph.Site
    cases Result.ok_injective (new.symm.trans make)
    rw [← Result.ok_injective made]
    exact ⟨ok,by simp [none]⟩
  cases Result.ok_injective choice
  exact base

end RustM4.Configured.SourceScheduledReports
