import Proofs.M4.SourceLoadedStart
import Proofs.M4.SourceWaitingFiles

/-! Recover the original resource index before a selected load.
The loader can extend the interning table and record completed units,
but none of its steps renumbers a target. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported modules.acquire

private theorem Journey.targets {price o l g n ids tasks}
    (run : Journey price o l g n ids tasks) :
    ∃ (cfg : Settings) (first : Loader) (names : graph.Names),
      Loader.new o.graph cfg o.table = .ok (first,{o.graph with names}) ∧
      l.targets = first.targets ∧ Words.Embeds names g.names := by
  induction run with
  | beginAt first =>
    cases first with
    | start _ _ _ _ _ _ _ _ _ init _ _ _ _ _ =>
      exact ⟨_,_,_,init,rfl,.refl _⟩
  | advance _ before _ _ _ _ _ change _ _ ih =>
    obtain ⟨cfg,first,names,call,eq,emb⟩ := ih
    exact ⟨cfg,first,names,call,(change.retained (before.work _)).keys.trans eq,
      emb.trans change.words⟩

def PriorRegistry (table : modules.source.Inputs) (state : modules.source.Modules)
    (now : graph.Names) : Prop :=
  ∃ (g : graph.Graph) (cfg : Settings) (first old : Loader) (names : graph.Names),
    Loader.new g cfg table = .ok (first,{g with names}) ∧
    Words.Indexed g.names ∧
    g.names.words.val.length + Resources.count table.resources.val ≤ Usize.max ∧
    Cached table.resources.val old ∧ old.state.sources = state.sources ∧
    old.state.splices = state.splices ∧ old.targets = first.targets ∧ Words.Embeds names now

theorem PriorRegistry.move {table state now next} {later : modules.source.Modules}
    (before : PriorRegistry table state now) (sources : later.sources = state.sources)
    (events : later.splices = state.splices) (keep : Words.Embeds now next) :
    PriorRegistry table later next := by
  obtain ⟨g,cfg,first,old,names,start,valid,room,files,src,splices,keys,words⟩ := before
  exact ⟨g,cfg,first,old,names,start,valid,room,files,src.trans sources.symm,
    splices.trans events.symm,keys,words.trans keep⟩

theorem OneDocument.prior_registry (one : OneDocument) (live : LiveDeclarations)
    {t cap profile ops table d policy l}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table))
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (call : katlang_kernel.acquire t d profile ops policy (some table) = .ok l) :
    PriorRegistry table l.modules l.program.names := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,v,stage,extra⟩ := initial_more (left := Resources.count table.resources.val)
    (ops := ops) first budget (Resources.sufficient (allocation_room read) fit)
  have room := extra.room.space.words
  obtain ⟨_,_,b,slot,atEnd⟩ := one.recovery live fit legal read clean stage call
  dsimp only at atEnd
  obtain ⟨old,_,_,_,modEq,path,walking,_⟩ := atEnd
  obtain ⟨cfg,init,names,start,eq,embed⟩ := path.targets
  have keep : l.program.names = b.names := by
    simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at slot
    obtain ⟨_,_,slot⟩ := returned slot
    exact (congrArg (fun p : graph.Instance × graph.Graph => p.2.names)
      (Result.ok_injective slot)).symm
  refine ⟨v,cfg,init,old,names,start,extra.room.indexed,by omega,walking.registry.files,?_,?_,eq,?_⟩
  · rw [modEq]
  · rw [modEq]
  rwa [keep]

end RustM4.SourceAdmission.SourceBranches
