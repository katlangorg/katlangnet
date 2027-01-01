import Proofs.M4.SourceSheetProgramsLoaded

/-! The state in which the passes start on an accepted worksheet. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2

variable {t : Text} {p : Parsed} {a : Analysis} {d : raw.Document} {b g v : graph.Graph}
  {q : prelude.Prelude} {l : Loaded} {z : Analysis}

/-- The facts that every pass starts from. -/
structure Loads (t : Text) (p : Parsed) (d : raw.Document) (g : graph.Graph) (l : Loaded)
    (x : graph.Algorithm) (row : graph.Node) (c : Option Cast) : Prop where
  root : l.root = some 0#usize
  scene : Scene t l.program 0#usize x row c p.worksheet
  plan : ∃ program, Elab.Prepared t p.worksheet program
  keys : Words.Identifies g.names
  keep : SourceImage.Preserved g l.program
  known : l.modules.missing = false
  quiet : reports.Reports.new d.diagnostics = .ok l.initial
  clean : d.diagnostics.errors.val = 0
  blank : ∃ u, l.program.patterns.val[0]? = some u ∧ u.val = []
  narrow : ∀ w, p.worksheet = .Application w → w.parameters.val.length ≤ 1000000

private theorem clause_key {t s n} {words : graph.Names} (valid : NameAt t s)
    (word : Words.Spells words n (Words.SourceWord t s))
    (other : Words.Spells words n (.text (RustM2.Encoding.units "load"))) : False := by
  have eq := Option.some.inj (word.symm.trans other)
  have atS : Words.SourceWord t s = .text (unitsAt t s) := by
    simp only [Words.SourceWord,unitsAt,List.drop_take]
  rw [atS,Words.Word.text.injEq] at eq
  apply valid.free
  have : ident t s = "load" := by
    rw [ident,eq]
    decide
  simp [this,reserved]

private theorem directive_word {ops} (cat : SourceImage.Catalogue g q ops) :
    ∃ n, graph.Graph.property g q.directive = .ok n ∧
      Words.Spells g.names n.name (.text (RustM2.Encoding.units "load")) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨⟨_,word,read⟩,_⟩,_⟩ := cat
  exact ⟨_,Admit.member read,word⟩

private theorem keeps_trans {g h i} (x : SourceImage.Preserved g h) (y : SourceImage.Preserved h i) :
    SourceImage.Preserved g i := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := x
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩ := y
  exact ⟨fun i x h => b1 i x (a1 i x h),fun i x h => b2 i x (a2 i x h),
    fun i x h => b3 i x (a3 i x h),fun i x h => b4 i x (a4 i x h),
    fun i x h => b5 i x (a5 i x h),fun i x h => b6 i x (a6 i x h),
    fun i x h => b7 i x (a7 i x h),b8.trans a8⟩

/-- The text is short, so the clause declares few names. -/
private theorem few {i} (read : parser.parse t lexer.MAX_NOTICES .Native = .ok d) (input : Input t p)
    (form : RustM3.Fragment.Root d.tree i p.worksheet) :
    ∀ w, p.worksheet = .Application w → w.parameters.val.length ≤ 1000000 := by
  intro w eq
  rw [eq] at form
  cases form with
  | call _ group _ =>
    obtain ⟨_,c,_,_,_,_,_,branch⟩ := group
    obtain ⟨ps,at_,pairs⟩ := branch.parameters
    have bound := ParserRoom.Meter.narrow_cells read
    have one : ps.val.length ≤ (d.tree.patterns.val.map fun v => v.val.length).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨ps,List.mem_of_getElem? at_,rfl⟩)
    have len := pairs.length_eq
    have := input.length
    unfold ParserRoom.Meter.cells at bound
    omega

theorem Stages.loaded (x : Stages t p a d b g v q l z) (input : Input t p)
    (clean : issueFor p = none) : ∃ y row c, Loads t p d g l y row c := by
  obtain ⟨program,_,plan⟩ := Front.checked t p input x.image clean
  have observed := x.image.2
  rw [clean] at observed
  obtain ⟨errors,_,i,hit,form⟩ := observed
  have small : t.val.length ≤ 2097152 := by have := input.length; omega
  have zero := (ParserRoom.Journal.clean_parse small x.read errors).1
  obtain ⟨b',start,index,count,empty,_,_,_,heads⟩ := Lowering.start
  obtain ⟨_,_,again,base,budget,_⟩ := ParserRoom.Meter.parser_storage t lexer.MAX_NOTICES .Native
  cases Result.ok_injective (again.symm.trans x.read)
  cases Result.ok_injective (base.symm.trans start)
  cases Result.ok_injective (x.stage.first.symm.trans start)
  obtain ⟨g',existing,write,words,_,linked,_⟩ := Lowering.append_keep index count budget
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (x.stage.appended.symm.trans write))
  have pos : Lowering.Edge (Lowering.baseOf 0#usize b).bodies i i := by
    simp [Lowering.Edge,Lowering.baseOf,empty]
  obtain ⟨y,row,c,scene⟩ := Source.scene words.identifies index budget write linked x.read errors
    hit form pos plan
  cases Option.some.inj (hit.symm.trans zero)
  obtain ⟨_,root,_,slot,r,new,scan⟩ := x.fields
  have room : v.bodies.val.length < Usize.max := by
    have := x.stage.ready.room.space.bodies; omega
  obtain ⟨_,_,push,_,later⟩ := Configured.recovery room
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective (push.symm.trans slot))
  have before := x.stage.ready.holds
  obtain ⟨n,found,word⟩ := directive_word x.stage.catalogue
  have all := scene.keep before
  rw [hit] at scan
  have silent : (l.modules.missing,l.initial) = (false,r) := by
    cases c with
    | none =>
      refine unavailable (all.calm (j := if n.name = 0#usize then 1#usize else 0#usize)) found ?_
        (.inl rfl) scan
      change n.name ≠ if n.name = 0#usize then 1#usize else 0#usize
      split <;> simp_all
    | some c =>
      refine unavailable (all.calm (j := n.name)) found ?_ (.inl rfl) scan
      generalize p.worksheet = w at all plan
      cases all with
      | call _ _ clause =>
        intro eq
        have eq : n.name = c.prop.name := eq
        cases program with
        | Literal => exact plan.elim
        | Call => exact clause_key plan.1.source.decl clause.word (eq ▸ word)
  obtain ⟨missing,initial⟩ := Prod.mk.inj silent
  refine ⟨y,row,c,root.trans hit,all.keep later,⟨_,plan⟩,words.identifies,keeps_trans before later,
    missing,by rw [initial]; exact new,errors,?_,few x.read input form⟩
  have size := congrArg List.length heads
  rw [List.length_map,List.length_singleton] at size
  have hit := List.getElem?_eq_getElem (l := b.patterns.val) (i := 0) (by omega)
  have nil := congrArg (fun xs => xs[0]?) heads
  simp only [List.getElem?_map,hit,Option.map_some,List.getElem?_cons_zero,Option.some.injEq] at nil
  exact ⟨_,(keeps_trans before later).2.2.2.2.2.1 _ _ (existing.heads _ _ hit),nil⟩

end RustM4.Sheet.SourceSheetPrograms
