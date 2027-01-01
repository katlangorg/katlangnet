import Proofs.M4.FragmentEntrance
import Proofs.M4.SourceScheduledEntry
import Proofs.M4.SourceParserActions

/-! The standard analysis of one accepted worksheet, cut at the stages
of the extracted pipeline. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2

variable {t : Text} {p : Parsed} {a : Analysis} {d : raw.Document} {b g v : graph.Graph}
  {q : prelude.Prelude} {l : Loaded} {z : Analysis}

/-- An accepted graph of the right shape is all that elaboration needs. -/
theorem elaborated {g : graph.Graph} (input : Input t p) (clean : issueFor p = none)
    (call : analyze t lexer.MAX_NOTICES .Native = .ok a) (accepted : a.admission = some .Admitted)
    (keys : Words.Identifies g.names) (shape : Presents t g a p.worksheet) :
    ∃ id program, a.root = some id ∧ elaboration.elaborate t a id = .ok (.Ok program) := by
  obtain ⟨_,run,_⟩ := run_fragment input clean call accepted keys shape
  obtain ⟨_,id,program,root,_,call,_⟩ := RustM3.result_from_graph t run rfl
  exact ⟨id,program,root,call⟩

def blank : Slice prelude.Operation := Array.to_slice (Aeneas.Std.Array.empty prelude.Operation)

def ordinary : budget.Policy := ⟨1073741824#usize,none⟩

theorem blank_fits : CallerTables.Fits blank none := by
  have nil : blank.val = [] := rfl
  simp [CallerTables.Fits,CallerTables.resources,nil]

/-- The calls that the standard analysis made, with their results. -/
structure Stages (t : Text) (p : Parsed) (a : Analysis) (d : raw.Document) (b g v : graph.Graph)
    (q : prelude.Prelude) (l : Loaded) (z : Analysis) : Prop where
  read : parser.parse t lexer.MAX_NOTICES .Native = .ok d
  image : RustM3.Fragment.Image d p
  stage : SourceImage.Initial t d blank b g q v
  load : acquire t d .Native blank ordinary none = .ok l
  run : passes l = .ok z
  finish : publish z = .ok a

theorem stages (input : Input t p) (call : analyze t lexer.MAX_NOTICES .Native = .ok a) :
    ∃ d b g v q l z, Stages t p a d b g v q l z := by
  obtain ⟨d,get,image⟩ := RustM3.Fragment.preservation t p input
  rw [Configured.standard t _ _ (ops := blank) rfl,with_modules] at call
  obtain ⟨d',read,call⟩ := returned call
  cases Result.ok_injective (get.symm.trans read)
  obtain ⟨l,load,call⟩ := returned call
  rw [complete] at call
  obtain ⟨z,run,finish⟩ := returned call
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t lexer.MAX_NOTICES .Native
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨g,q,v,stage⟩ := SourceImage.initial first budget
    (SourceImage.sufficient (SourceImage.allocation_room read) blank_fits)
  exact ⟨d,_,g,v,q,l,z,read,image,stage,load,run,finish⟩

/-- The loaded program is the lowered graph with the prelude and one
recovery body. The scan for modules saw the graph before that body. -/
theorem Stages.fields (x : Stages t p a d b g v q l z) :
    l.document = d ∧ l.root = d.root ∧ l.prelude = q ∧
    graph.Graph.slot v .Inferred = .ok (l.deferred.recovery,l.program) ∧
    ∃ r, reports.Reports.new d.diagnostics = .ok r ∧
      modules.unavailable v d.root q r = .ok (l.modules.missing,l.initial) := by
  have load := x.load
  simp only [acquire,x.stage.first,x.stage.appended,x.stage.root,x.stage.install,
    bind_ok,uncurry_apply_pair] at load
  obtain ⟨_,_,load⟩ := returned load
  obtain ⟨_,_,load⟩ := returned load
  obtain ⟨_,_,load⟩ := returned load
  obtain ⟨r,new,load⟩ := returned load
  obtain ⟨_,_,load⟩ := returned load
  obtain ⟨_,_,load⟩ := returned load
  obtain ⟨⟨m,u,out⟩,walk,load⟩ := returned load
  simp only [modules.acquire.load,modules.source.Modules.new,bind_ok] at walk
  obtain ⟨⟨flag,notices⟩,scan,walk⟩ := returned walk
  simp only [uncurry_apply_pair] at walk
  obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective walk)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
  obtain ⟨⟨i,w⟩,push,load⟩ := returned load
  obtain ⟨_,make,load⟩ := returned load
  rw [materialization.Deferred.new] at make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  cases Result.ok_injective load
  exact ⟨rfl,rfl,rfl,push,r,new,scan⟩

end RustM4.Sheet.SourceSheetPrograms
