import Proofs.M4.SourceSettlingWalk
import Proofs.M4.SourceDocumentSites
import Proofs.M4.OriginRank

/-! A body that only holds the right side of a deconstruction is never entered,
in a source with parse errors as well. So the recorded parents form a forest. -/

namespace RustM4.Configured.SourceSettling

open Aeneas.Std katlang_kernel RustM2 Ownership
open SourceAdmission SourceAdmission.SourceBranches SourceImage SourceImage.Imported
open modules.acquire hiding Step
open Access.Root
open SourceAdmission.SourceBranches.Placement (Located appends installs)
open Access.Placement (Hoisting member_owner)
open SourceImage.PropertyOwners (Listed Distinct)

variable {g h : graph.Graph} {root : Option graph.Instance} {l : Loaded}

private theorem flags {rs m units events} (path : History rs m g h units events)
    (idle : Unloaded.NoUnit m) (part : Located g root) : units = [] ∧ Located h root := by
  induction path with
  | base => exact ⟨rfl,part⟩
  | words _ _ ih => exact ⟨ih.1,ih.2.names _⟩
  | pending _ _ edit ih => exact ⟨ih.1,ih.2.mark edit⟩
  | source _ _ entry _ root => simp [idle _ _ entry] at root
  | splice _ mem _ _ ih => simp [ih.1] at mem

/-- Arms, blocks and the root are never right-side holders, in every admitted source. -/
private theorem input_located (actions : Expansion.ParserJobs.Actions) (input : Schedule.Input l) :
    Located l.program l.root := by
  obtain ⟨single,blocked,live⟩ := actions.documents
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,run,image,_⟩ := input
  obtain ⟨_,_,again,begun,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := SourceImage.initial begun budget
    (SourceImage.sufficient (allocation_room read) fit)
  by_cases idle : Unloaded.NoUnit l.modules
  · obtain ⟨g,h,v,u,units,first,placed,_,atRoot,_,native,_,_,history,_,_,_,_,_,slot,_⟩ := image
    cases Result.ok_injective (first.symm.trans stage.first)
    cases (Prod.mk.inj (Result.ok_injective (placed.symm.trans stage.appended))).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (native.symm.trans stage.install))
    have old := Placement.initial appends read stage (installs stage.install)
    rw [atRoot]
    exact (flags history idle old).2.slot slot
  cases inputs with
  | none => exact (idle (Absent.Bill.no_root image (.inl rfl))).elim
  | some table =>
    exact Placement.acquired_sites appends installs single.single live fit legal read
      (imported_clean fit read run idle) run

private theorem moved {s t : scope.Scopes} (form : Hoisting g s) (kept : Settlement.Tracks t s) :
    Hoisting g t := by
  have back : ∀ (i : Nat) l, t.levels.val[i]? = some l → ∃ o, s.levels.val[i]? = some o ∧
      l.ingress = o.ingress ∧ l.parent = o.parent := by
    intro i l read
    have hit := congrArg (fun ls : List scope.Level => ls[i]?) kept.levels
    simp only [List.getElem?_map,read,Option.map_some] at hit
    obtain ⟨v,get,eq⟩ := Option.map_eq_some_iff.mp hit.symm
    exact ⟨v,get,(congrArg scope.Level.ingress eq).symm,(congrArg scope.Level.parent eq).symm⟩
  refine ⟨form.owner,fun i l read held => ?_,fun i l read p up => ?_,
    fun i b l j site body read free kind hit => ?_⟩
  · obtain ⟨o,old,one,two⟩ := back i l read
    rw [one,two]
    exact form.unused i o old held
  · obtain ⟨o,old,_,two⟩ := back i l read
    exact form.outside i o old p (two ▸ up)
  obtain ⟨o,old,one,two⟩ := back i l read
  rw [two]
  exact form.block i b o j site body old free (one ▸ kind) (kept.sites ▸ hit)

/-- Right-side holders stay outside of the settled scopes, and the parents that access reads
form a forest. -/
theorem settled_forest {a : Analysis} {s f k m} (state : Schedule.Settled l a s f k m)
    (members : ∀ p ∈ a.program.members.val, p.body.val < a.program.bodies.val.length) :
    Hoisting a.program s ∧ Access.Forest (Access.physical a.program s) ∧
      Listed a.program ∧ Distinct a.program := by
  have actions := RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  obtain ⟨input,⟨old,start⟩,run⟩ := state
  have facts := (input_located actions input).complete
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨same,_,built⟩ := SourceScheduledSettlement.opened start
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,read,root,load,image,edges,entered⟩ := input
  have kept := Settlement.tracks run
  rw [same] at members ⊢
  obtain ⟨listed,once⟩ := PropertyOwners.acquisition_positions load
  have data : Access.Placement.Addresses l.program :=
    ⟨member_owner listed,facts.arms,facts.blocks⟩
  have roots : Access.Placement.Roots l.program l.prelude l.root := by
    apply Access.Placement.native_roots image
    obtain ⟨_,_,_,_,_,_,_,_,entry,_⟩ := image
    exact fun i eq => facts.root i (entry.trans eq)
  obtain ⟨size,_,rank⟩ := Ownership.ordered_origins first.owners
  have form := moved (Access.Placement.hoisting
    (Access.Placement.origins data roots first.owners) facts.authors) kept
  have width := kept.length.trans size
  exact ⟨form,Access.Placement.lexical ⟨width.ge,members⟩ form width (kept.ranked rank),
    listed,once⟩

end RustM4.Configured.SourceSettling
