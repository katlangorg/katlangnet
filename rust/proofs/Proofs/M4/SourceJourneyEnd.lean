import Proofs.M4.SourceDiscoveryCount
import Proofs.M4.SourceLoadedTraversal

/-! Retain the state before recovery at both exits of the production
loader. On cancellation the popped task is still at the head of the
logical queue. No assertion about a partially processed task is needed. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery modules.acquire

def Reached (o : Origin) (m : modules.source.Modules) (g : graph.Graph) : Prop :=
  ∃ l : Loader, ∃ n units tasks, l.state = m ∧ Journey 380 o l g n units tasks ∧
    Walking 380 o l g units tasks ∧ (tasks = [] ∨ m.cancelled = true)

theorem Reached.result {o m g} (endAt : Reached o m g) : o.result m g := by
  obtain ⟨_,_,_,_,rfl,_,before,_⟩ := endAt
  exact before.loaded.result

theorem Reached.traversal {o m g policy} (endAt : Reached o m g)
    (clear : Configured.Absent.initialFailure g policy = none) :
    ∃ cost, Ownership.TraversalSpace g cost := by
  obtain ⟨_,_,_,_,_,path,_⟩ := endAt
  exact path.traversal clear

theorem OneDocument.heads (one : OneDocument) (live : LiveDeclarations) :
    ∀ o, Heads 380 o :=
  heads_of_sites allocation_rate one.root (physical_sites 380)
    (scan_holders one.root (root_linked one.root live.owners native_excluded collect_holders)
      (child_linked live.owners collect_holders)) one.children

private theorem stops {o : Origin} {l g n tasks}
    (plan : Plan o.table o.result l g n tasks (Following 380 o)) :
    Plan o.table (Reached o) l g n tasks (Following 380 o) where
  initial := plan.initial
  step := plan.step
  ordinary k h out state := by
    obtain ⟨units,path,ready⟩ := state
    exact ⟨k,out,units,[],rfl,path,ready,.inl rfl⟩
  interrupted k h out x todo state stop := by
    obtain ⟨units,path,ready⟩ := state
    exact ⟨k,out,units,x::todo,rfl,path,ready,.inr stop⟩

theorem OneDocument.terminal (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops table d g h p v} (fit : CallerTables.Fits ops (some table))
    (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (stage : Initial t d ops g h p v) (policy : budget.Policy)
    {a n} (found : graph.Graph.property v p.directive = .ok a)
    (reports : reports.Reports.new d.diagnostics = .ok n) :
    ∃ m b out, modules.acquire.load v d.root p (settings t d profile a.name) (some table) n =
      .ok (m,b,out) ∧ Reached ⟨v,Lowering.baseOf 0#usize g,d,profile,p,ops,table⟩ m b := by
  obtain ⟨_,_,other,base,again,registered⟩ := launch read clean legal allocation_rate
    (Imported.narrow table) fit
  cases Result.ok_injective (again.first.symm.trans stage.first)
  cases (Prod.mk.inj (Result.ok_injective (again.appended.symm.trans stage.appended))).2
  obtain ⟨hp,hv⟩ := Prod.mk.inj (Result.ok_injective (again.install.symm.trans stage.install))
  subst other base
  obtain ⟨root,hit⟩ := Option.isSome_iff_exists.mp (ParserRoom.clean_root read clean)
  obtain ⟨l,names,init,built,space,files,stack⟩ := registered (settings t d profile a.name) rfl
  obtain ⟨xs,scan,credit⟩ := initial_reserve read clean legal region_rate
    (Imported.narrow table) fit policy (one.root t cap profile d read clean) stage hit built rfl space
  let o : Origin := ⟨v,Lowering.baseOf 0#usize g,d,profile,p,ops,table⟩
  let tasks := Loading.visits top xs.val
  have linked := Linked.start (initial read stage) built files scan credit
  have dep := @Departure.start 380 o t cap g h root a n l names xs
    fit legal read clean stage rfl hit found reports init built scan linked
  have plan := @Following.plan 380 o l {v with names} n tasks fit allocation_rate region_rate
    (one.heads live o) dep (fun w work =>
      @Walking.initial 380 o {l with work := w} {v with names} n tasks one.root root_regions
        (dep w work))
  rw [hit]
  exact Imported.walk init stack ⟨xs,scan,Following 380 o,stops plan⟩

end RustM4.SourceAdmission.SourceBranches
