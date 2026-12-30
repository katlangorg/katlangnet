import Proofs.M4.ImportBudget

/-! A history is indexed by the final source table. Installing the
next module, recording imports or finishing an earlier one need not
replay the preceding loads. Only already rooted entries have appeared
in a source or splice event. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.source

variable {m n : Modules} {g h v : graph.Graph} {s t : Source}
  {resources : List SourceImage.Resource} {units : List graph.Unit} {events : List Splice} {u : graph.Unit}

structure Stable (s t : Source) : Prop where
  url : t.url = s.url
  text : t.text = s.text
  tree : t.tree = s.tree
  region : t.region = s.region
  root : t.root = s.root
  completed : s.completed = true → t.completed = true

structure Extends (m n : Modules) : Prop where
  sources : ∀ u s, Recorded m u s → s.root ≠ none → ∃ t, Recorded n u t ∧ Stable s t
  pending : ∀ p ∈ m.deferred.val, p ∈ n.deferred.val

theorem Stable.refl (s : Source) : Stable s s := ⟨rfl,rfl,rfl,rfl,rfl,id⟩

private theorem Stable.literal {atNode} (same : Stable s t)
    (fromText : FromLiteral resources g atNode s) : FromLiteral resources g atNode t := by
  unfold FromLiteral
  rw [same.url,same.text]
  exact fromText

private theorem Stable.appended {r root} (same : Stable s t)
    (added : Appended u s r root g h) : Appended u t r root g h := by
  unfold Appended
  rw [same.text,same.tree]
  exact added

theorem Extends.replaced {e} (more : Extends m n)
    (step : Replaced resources m e g h) : Replaced resources n e g h := by
  obtain ⟨s,j,holder,entry,root,literal,one,effect,completed⟩ := step
  obtain ⟨t,now,same⟩ := more.sources _ _ entry (by simp [root])
  exact ⟨t,j,holder,now,same.root.trans root,same.literal literal,one,effect,
    fun cached => same.completed (completed cached)⟩

theorem Extends.history (more : Extends m n) (run : History resources m v g units events) :
    History resources n v g units events := by
  induction run with
  | base => exact .base
  | words _ step ih => exact .words ih step
  | pending _ seen step ih => exact .pending ih (more.pending _ seen) step
  | source _ fresh entry region root unitId appended mark ih =>
    obtain ⟨_,now,same⟩ := more.sources _ _ entry (by simp [root])
    exact .source ih fresh now (same.region.trans region) (same.root.trans root) unitId
      (same.appended appended) mark
  | splice _ hit cache repl ih => exact .splice ih hit cache (more.replaced repl)

theorem listed (run : History resources m v g units events) (mem : u ∈ units) :
    ∃ s, Recorded m u s ∧ s.root ≠ none := by
  induction run with
  | base => cases mem
  | words _ _ ih | pending _ _ _ ih | splice _ _ _ _ ih => exact ih mem
  | source _ _ entry _ root _ _ _ ih =>
    rcases List.mem_append.mp mem with old|here
    · exact ih old
    cases List.mem_singleton.mp here
    exact ⟨_,entry,by simp [root]⟩

end RustM4.SourceImage.Imported
