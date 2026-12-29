import Proofs.M4.NoticeHistory

/-! Composition through calls that return a report sink, either alone
or together with graph, loading or solver state. The continuation of
an untracked call must establish the property for any returned value. -/

namespace RustM4.Reporting.Pass

open Aeneas.Std katlang_kernel Access.Root

class Output (α : Type) where
  bag : α → Bag

instance : Output Bag := ⟨id⟩
instance : Output Analysis := ⟨Analysis.reports⟩
instance {β : Type} : Output (Bag × β) := ⟨Prod.fst⟩
instance (priority := low) {α β : Type} [Output β] : Output (α × β) :=
  ⟨fun p => Output.bag p.2⟩

abbrev Preserves (s : Bag) {α} [Output α] (m : Result α) :=
  Returns (fun p => Adds s (Output.bag p)) m

variable {α β : Type} {s : Bag}

theorem ignoreResult [Output β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Preserves s (k a)) : Preserves s (Aeneas.Std.bind m k) := by
  intro b get
  obtain ⟨a,_,step⟩ := returned get
  exact tail a b step

theorem sequence [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Preserves s m) (tail : ∀ a, Preserves (Output.bag a) (k a)) :
    Preserves s (Aeneas.Std.bind m k) := by
  intro b get
  obtain ⟨a,call,step⟩ := returned get
  exact (first a call).trans (tail a b step)

theorem failed [Output α] (e : Error) : Preserves s (Result.fail e : Result α) := by
  simp [Preserves,Returns]

theorem same [Output α] {m : Result α} {t : Bag} (prior : Preserves t m)
    (matchFields : fields s = fields t) : Preserves s m :=
  fun _ get => Adds.trans ⟨_,.keep matchFields⟩ (prior _ get)

theorem finish [Output α] (a : α) (same : fields s = fields (Output.bag a)) :
    Preserves s (.ok a) := by
  intro b get
  cases Result.ok_injective get
  exact ⟨[],.keep same⟩

theorem recorded (s : Bag) (p : reports.Phase) (loc : Option graph.Site)
    (why : reports.Reason) (level : diagnostics.Severity) :
    Preserves s (reports.Reports.record s p loc why level) :=
  fun _ get => ⟨_,.add ⟨p,loc,why,level⟩ get⟩

theorem error (s : Bag) (p : reports.Phase) (loc : Option graph.Site) (why : reports.Reason) :
    Preserves s (reports.Reports.error s p loc why) :=
  recorded s p loc why .Error

theorem pair {γ : Type} (f : α → β → γ) (p : α × β) :
    Aeneas.Std.uncurry f p = f p.1 p.2 := by cases p; rfl

scoped macro "notice_step" : tactic => `(tactic|
  first
  | apply Pass.failed
  | (apply Pass.finish; rfl)
  | (exact Pass.same (Pass.error _ _ _ _) rfl)
  | apply Pass.recorded
  | (apply Pass.sequence; rotate_left; port_arg)
  | (apply Pass.ignoreResult; port_arg)
  | split
  | simp only [Pass.pair,Function.uncurry])

theorem imported (s : Bag) (p : reports.Phase) (g : graph.Graph) (edge : scope.Inner) :
    Preserves s (reports.Reports.import s p g edge) := by
  unfold reports.Reports.import
  repeat' notice_step

theorem anchored (u : graph.Unit) (site : graph.Site) : ∀ s tour,
    Preserves s (reports.Reports.anchor_loop s u site tour) := by
  apply reports.Reports.anchor_loop.fixpoint_induct u site
    (motive := fun loop => ∀ s tour, Preserves s (loop s tour))
  · frame_admissible
  intro loop ih s tour
  dsimp only
  repeat' first | (exact same (ih _ _) rfl) | notice_step

theorem anchor (s : Bag) (u : graph.Unit) (site : graph.Site) :
    Preserves s (reports.Reports.anchor s u site) := by
  unfold reports.Reports.anchor
  apply anchored

end RustM4.Reporting.Pass
