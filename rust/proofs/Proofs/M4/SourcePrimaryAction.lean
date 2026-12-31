import Proofs.M4.SourcePrimarySchedules
import Proofs.M4.SourcePrimaryPaths
import Proofs.M4.SourceRecoverRoot

/-! A primary either completes operand recovery or continues with
the old roots. In the latter case the token determines whether to
return a root now, schedule a prefix or enter a delimiter. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery

theorem primary_action : Preserves (.Expr .Primary) := by
  intro w p s xs q seen _ pop pending root step live
  have before : jobs p (.Expr .Primary :: xs) = parked p xs := by
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.key,Registry.levels]
  unfold Roots at root
  rw [before] at root
  have clean : Journal.Clean (Journal.stamp q.input) →
      Covers p.tree (parked p xs) ∧ needs xs = true ∧ Routed xs := by
    intro ok
    obtain ⟨paths,on,route⟩ := root.2 ((Journal.dispatch step).clean ok)
    exact ⟨paths,on rfl,route⟩
  change grammar.Parser.primary {p with stack := s} = .ok q at step
  rcases source_primary_paths step with recover | ⟨u,first,call⟩
  · obtain ⟨frames,tables,h⟩ := source_recover_root
      (p := {p with stack := s}) (xs := parked p xs) root.1 recover
    rcases h with ⟨off,_⟩ | ⟨_,shape,nodes,out⟩
    · cases off
    exact primary_leaf seen pop pending clean frames tables shape nodes out
  have kept : u.tree = p.tree ∧ u.declarations = p.declarations ∧ u.stack = s := by
    rcases first with rfl | recover
    · exact ⟨rfl,rfl,rfl⟩
    obtain ⟨frames,tables,h⟩ := source_recover_root
      (p := {p with stack := s}) (xs := parked p xs) root.1 recover
    rcases h with ⟨_,tree,_⟩ | ⟨on,_⟩
    · exact ⟨tree,tables,frames⟩
    cases on
  obtain ⟨tree,tables,stack⟩ := kept
  rcases call with named | group | block | bracket | neg | unary | leaf
  · exact primary_name seen pop pending root.1 clean tree tables stack named
  · exact primary_open seen pop pending root.1 clean tree tables stack (.inl group) live
  · exact primary_open seen pop pending root.1 clean tree tables stack (.inr (.inl block)) live
  · exact primary_open seen pop pending root.1 clean tree tables stack (.inr (.inr bracket)) live
  · exact primary_prefix pending root.1 clean tree tables stack (.inl neg)
  · exact primary_prefix pending root.1 clean tree tables stack (.inr unary)
  obtain ⟨frames,decls,shape,nodes,k,get,emit⟩ := leaf
  rw [tree] at shape nodes emit
  exact primary_leaf seen pop pending clean (frames.trans stack) (decls.trans tables)
    shape nodes ⟨k,get,emit _ root.1⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
