import Proofs.M4.ImportOrdering
import Proofs.M4.ImportDispatch

/-! A fresh request never records a splice. A retained source is
appended to the table, with no imports, before it can acquire its
first child. Prior occurrences still have the same owning documents. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

structure Journal (region : lower.Region) (doc : raw.Document)
    (m : modules.source.Modules) : Prop where
  sites : SpliceSites m region doc
  order : SpliceOrder m.splices.val
  imports : ExactImports m

variable {region : lower.Region} {doc : raw.Document} {m q : modules.source.Modules}
  {l k : Loader} {g h : graph.Graph} {r : Request} {item : SourceImage.Resource}
  {units ids : List graph.Unit} {todo tasks : List Step} {n out : reports.Reports}

theorem Journal.empty (blank : m.sources.val = []) (edges : m.splices.val = []) :
    Journal region doc m := by
  refine ⟨?_,by rw [edges]; exact SpliceOrder.empty,ExactImports.empty blank⟩
  intro _ mem
  rw [edges] at mem
  cases mem

theorem Journal.complete (j : Journal region doc m) (closures : Closures m) :
    Imports m region doc := j.sites.imports j.order j.imports closures

theorem Journal.move (j : Journal region doc m) (table : q.sources = m.sources)
    (log : q.splices = m.splices) : Journal region doc q := by
  refine ⟨?_,by rw [log]; exact j.order,j.imports.move table log⟩
  simpa only [SpliceSites,Recorded,table,log] using j.sites

private theorem added (j : Journal region doc m) (known : Events m) {s}
    (append : q.sources.val = m.sources.val ++ [s]) (log : q.splices = m.splices)
    (blank : s.imports.val = []) : Journal region doc q := by
  refine ⟨?_,by rw [log]; exact j.order,j.sites.fresh known j.imports append log blank⟩
  intro e mem
  rw [log] at mem
  have place := j.sites e mem
  by_cases root : e.owner = 0#usize
  · rw [ite_eq_left root] at place ⊢
    exact place
  rw [ite_eq_right root] at place ⊢
  obtain ⟨x,base,entry,pos,addr⟩ := place
  have lt := (List.getElem?_eq_some_iff.mp entry.2).choose
  exact ⟨x,base,⟨entry.1,by rw [append,List.getElem?_append_left lt]; exact entry.2⟩,
    pos,addr⟩

theorem fetch_fields (step : Fetch l g n r item units todo k h out ids tasks) :
    k.capacity = l.capacity ∧ k.profile = l.profile ∧ k.state.splices = l.state.splices ∧
    k.directive = l.directive ∧ k.limits = l.limits ∧ k.targets = l.targets ∧
    k.state.deferred = l.state.deferred ∧ k.joining = l.joining := by
  cases step with
  | depth | count | nested => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | request _ _ _ _ answer =>
    generalize item.response = response at answer
    cases answer with
    | failed | cancelled => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | source source =>
      cases source with
      | length | aggregate | invalid | deep => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      | entered _ _ _ _ _ _ _ _ eq =>
        rw [eq]
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem fetch_words (step : Fetch l g n r item units todo k h out ids tasks) :
    Words.Embeds g.names h.names := by
  cases step with
  | depth | count | nested => exact fun _ _ fact => fact
  | request _ _ _ _ answer =>
    generalize item.response = response at answer
    cases answer with
    | failed insert _ => exact insert.old
    | cancelled => exact fun _ _ fact => fact
    | source source =>
      cases source with
      | length | aggregate | invalid | deep => exact fun _ _ fact => fact
      | entered _ _ _ place _ _ _ _ _ => exact place.appended.2.2.1.2.2.2.2.2.2.1

theorem Journal.fetch (j : Journal region doc l.state) (known : Events l.state)
    (step : Fetch l g n r item units todo k h out ids tasks)
    (extra : ∃ xs, k.state.sources.val = l.state.sources.val ++ xs ∧ xs.length ≤ 1 ∧
      ∀ s ∈ xs, s.completed = false ∧ s.imports.val = []) :
    Journal region doc k.state := by
  have log := (fetch_fields step).2.2.1
  obtain ⟨xs,append,size,info⟩ := extra
  cases xs with
  | nil =>
    apply j.move _ log
    apply alloc.vec.Vec.ext
    simpa using append
  | cons s xs =>
    have nil : xs = [] := by
      rw [List.length_cons] at size
      exact List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact added j known append log (info s (List.mem_cons_self ..)).2

end RustM4.SourceAdmission.SourceBranches
