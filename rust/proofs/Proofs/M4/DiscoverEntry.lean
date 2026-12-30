import Proofs.M4.DiscoverInput
import Proofs.M4.DiscoverLoop
import Proofs.M4.ImportEntry
import Proofs.M4.ImportScanSpace

/-! The table can extend spellings but it cannot change the
occurrences to be scanned. For a fresh import the reserve must
also account for the importer's pending stack and return task. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Configured Imported

theorem Forest.words {g : graph.Graph} {xs : List Job} {k : Nat}
    (h : Forest g xs k) (names : graph.Names) : Forest {g with names} xs k := by
  induction h with
  | empty => exact .empty
  | body read _ _ inside tail => exact .body read inside tail
  | row read _ _ inside tail => exact .row read inside tail
  | rest read order _ _ inside tail =>
    refine .rest read ?_ inside tail
    have same (term : graph.Term) : Ownership.children {g with names} term =
        Ownership.children g term := by
      cases term
      case Dot _ _ _ args _ => cases args <;> rfl
      all_goals rfl
    rwa [same]

theorem scannable {l : modules.acquire.Loader} {g r room text} {todo : List modules.acquire.Step}
    (bounded : ∀ s v, Saved l g r room text s v → s.tree.diagnostics.errors.val = 0 →
      within s room.height → ∀ h root a left, Placed (next l) s g h root a left →
        let graph := tag h (next l) root a
        Ownership.Edges graph ∧ Absent.Readable graph ∧
          ∃ k, Forest graph [.body root] k ∧ todo.length + 1 + k ≤ Usize.max) :
    Scannable l g r room text todo := by
  intro s v entry clean fits h root a left place
  obtain ⟨links,safe,k,tree,bound⟩ := bounded s v entry clean fits h root a left place
  obtain ⟨xs,run,small⟩ := discover links safe l.directive (start root) tree (by omega)
  exact ⟨xs,run,by omega⟩

theorem quiet {t : Slice U16} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    {ops : Slice prelude.Operation} {table : modules.source.Inputs}
    (read : parser.parse t cap profile = .ok d)
    (data : CallerTables.Fits ops (some table)) (policy : budget.Policy)
    (skip : ∀ g h p v, Initial t d ops g h p v → SkipsFetch v p d)
    (bounded : ∀ root, d.root = some root → ∀ g h p v, Initial t d ops g h p v →
      ∃ k, Forest v [.body root] k ∧ k ≤ Usize.max) :
    ∃ l, katlang_kernel.acquire t d profile ops policy (some table) = .ok l ∧
      Acquired t d profile ops (some table) l ∧ l.modules.requests.val = [] ∧
      Unloaded.EntryResult l policy := by
  apply Unloaded.quiet_start read data policy skip
  intro root hit g h p v stage a _ names words _
  obtain ⟨links,safe⟩ := addresses stage read (Unloaded.without_resources data) policy
  obtain ⟨k,tree,limit⟩ := bounded root hit g h p v stage
  obtain ⟨xs,run,_⟩ := discover (Unloaded.extended words links) (Unloaded.readable safe names)
    a.name (start root) (tree.words names) limit
  exact ⟨xs,run⟩

end RustM4.SourceImage.Discovery
