import Proofs.M4.SourceAliasRows

/-! Replay the source that refuted the physical-output formulation.
The written survey uses the unchanged closed-body test on every owner
in scope order. The eager survey uses both returned equations. -/

namespace RustM4.Configured.AliasSurvey

open Aeneas.Std katlang_kernel SourceRuns

private def bytes := [65, 61, 105, 102]

private noncomputable def openAt (ids : Vect Nat)
    (bs : Vect KernelRuns.graph.Algorithm) (i : Nat) : Option Unit := do
  let id ← ids.get i
  let b ← bs.get id
  guard (@KernelRuns.graph.Algorithm.rec (fun _ => Bool) (fun _ _ _ _ _ kind _ _ _ _ _ _ _ =>
    @KernelRuns.graph.Definition.rec (fun _ => Bool) true false false true
      (fun _ _ _ => true) (fun _ => true) kind) b)

private noncomputable def allOpen (ids : Vect Nat) (bs : Vect KernelRuns.graph.Algorithm) : Bool :=
  (List.range ids.len).all fun i => (openAt ids bs i).isSome

private theorem at_copy {α β} {R : α → β → Prop} {v : Vect α} {xs : alloc.vec.Vec β}
    (h : Vec R v xs) {i x} (get : v.get i = some x) :
    ∃ y, xs.val[i]? = some y ∧ R x y := by
  have item := Lists.get h i
  rw [get] at item
  generalize xs.val[i]? = o at item ⊢
  cases item with
  | some _ y same => exact ⟨y,rfl,same⟩

private theorem written_ok {a : Analysis} {ids bs}
    (order : Vec Num ids a.scopes.order) (bodies : Vec KernelRuns.graph.Algorithm.same bs a.program.bodies)
    (ok : allOpen ids bs = true) (m : Roles.Inputs) :
    Completion.WrittenSurvey a.selection a.program ⟨a.scopes,a.facts,a.map⟩ m := by
  intro id b l atB closed _ listed
  obtain ⟨i,get⟩ := List.getElem?_of_mem listed
  have bound : i < ids.len := (Lists.length order) ▸ (List.getElem?_eq_some_iff.mp get).choose
  have seen := List.all_eq_true.mp ok i (List.mem_range.mpr bound)
  obtain ⟨v,read⟩ := Option.isSome_iff_exists.mp seen
  simp [openAt,guard,Option.bind_eq_some_iff] at read
  obtain ⟨n,index,b',body,kind⟩ := read
  obtain ⟨id',atId,relId⟩ := at_copy order index
  cases Option.some.inj (get.symm.trans atId)
  have addr : id.val = n := relId
  rw [← addr] at body
  obtain ⟨_,atB',rel⟩ := at_copy bodies body
  cases Option.some.inj (atB.symm.trans atB')
  induction rel using KernelRuns.graph.Algorithm.same.rec
  rename_i kind' k same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  induction same using KernelRuns.graph.Definition.same.rec <;> cases kind <;> cases closed

private theorem all_open {x y} (h : KernelRuns.Analysis.same x y)
    (ok : allOpen x.9.2 x.5.8 = true) :
    ∀ m, Completion.WrittenSurvey y.selection y.program (refs y) m := by
  have pair : KernelRuns.scope.Scopes.same x.9 y.scopes ∧
      KernelRuns.graph.Graph.same x.5 y.program := by
    induction h using KernelRuns.Analysis.same.rec
    exact ⟨by assumption,by assumption⟩
  have order {s t} (hs : KernelRuns.scope.Scopes.same s t) : Vec Num s.2 t.order := by
    induction hs using KernelRuns.scope.Scopes.same.rec
    assumption
  have bodies {g p} (hg : KernelRuns.graph.Graph.same g p) :
      Vec KernelRuns.graph.Algorithm.same g.8 p.bodies := by
    induction hg using KernelRuns.graph.Graph.same.rec
    assumption
  exact written_ok (order pair.1) (bodies pair.2) ok

private theorem parsed_root {x y} (h : KernelRuns.raw.Document.same x y) (root : x.4 ≠ none) :
    y.root ≠ none := by
  induction h using KernelRuns.raw.Document.same.rec
  rename_i a b r _ _ _ _ _ _ _ _ _
  cases r <;> simp_all only [ne_eq,not_true_eq_false,reduceCtorEq,not_false_eq_true]

private noncomputable def runCase (text : Vect Nat) : Option Unit := do
  let d ← KernelRuns.parser.parse text 1000 .Native
  guard (@KernelRuns.raw.Document.rec (fun _ => Bool) (fun _ _ _ root _ _ _ => root.isSome) d)
  let l ← KernelRuns.acquire text d .Native Vect.empty policy' none
  let (a, _, root) ← KernelRuns.begin l
  let b ← KernelRuns.resolve a root
  guard (allOpen b.9.2 b.5.8)
  let _ ← KernelRuns.Alias.survey b
  let done ← KernelRuns.with_modules text 1000 .Native Vect.empty policy' none
  KernelRuns.Look.admitted done.3

private theorem ran : runCase (Vect.of bytes) = some () := by by_running

/-- The complete survey on the original counterexample. Both physical
lists are checked, including the empty root. The alias transports a
callable read with its actual callee. Admission is checked separately. -/
theorem source_alias_run :
    ∃ t, ∃ ops : Slice prelude.Operation, ∃ d l first original root staged a,
      t.val = RustM2.Encoding.units "A=if" ∧
      ops.val = [] ∧ CallerTables.Fits ops none ∧ ¬ Loading.Over t none ∧
      parser.parse t 1000#usize .Native = .ok d ∧ d.root ≠ none ∧
      acquire t d .Native ops ⟨1073741824#usize,none⟩ none = .ok l ∧
      katlang_kernel.begin l = .ok (first,original,root) ∧
      resolve first root = .ok staged ∧
      with_modules t 1000#usize .Native ops ⟨1073741824#usize,none⟩ none = .ok a ∧
      a.admission = some .Admitted ∧ staged.rewrites.complete = true ∧
      (∃ start other, staged.selection.system.equations.val = [start,other] ∧
        Root staged start ∧ Transport staged other) ∧
      ∀ m, Completion.Survey staged.selection staged.program (refs staged) m ∧
        Completion.WrittenSurvey staged.selection staged.program (refs staged) m := by
  have ok := ran
  simp [runCase,guard,Option.bind_eq_some_iff] at ok
  obtain ⟨d',parse,rooted,l',acquired,x',old',root',entry,b',next,all,⟨_,check⟩,a',call,verdict⟩ := ok
  obtain ⟨t,text,units⟩ := submitted (s := "A=if") (l := bytes) (by rfl) (by decide)
  obtain ⟨ops,empty,opsRel⟩ := operations
  obtain ⟨d,read,doc⟩ := KernelRuns.parser.parse.same _ _ units _ 1000#usize rfl _ _ .Native _ parse
  obtain ⟨l,load,loaded⟩ := KernelRuns.acquire.same _ _ units _ _ doc _ _ .Native _ _ opsRel
    _ _ policy_same _ _ .none _ acquired
  obtain ⟨_,startAt,firstRel⟩ := KernelRuns.begin.same _ _ loaded _ entry
  cases firstRel with
  | mk _ first same _ _ rest =>
    cases rest with
    | mk _ old _ _ root address =>
      obtain ⟨b,step,rel⟩ := KernelRuns.resolve.same _ _ same _ _ address _ next
      obtain ⟨_,checked,_⟩ := KernelRuns.Alias.survey.same _ _ rel _ check
      obtain ⟨done,start,other,both,one,two,holds⟩ := Alias.survey_ok checked
      obtain ⟨a,actual,published⟩ := KernelRuns.with_modules.same _ _ units _ 1000#usize rfl _ _ .Native
        _ _ opsRel _ _ policy_same _ _ .none _ call
      have status : Opt KernelRuns.admission.Verdict.same a'.3 a.admission := by
        induction published using KernelRuns.Analysis.same.rec
        assumption
      obtain ⟨_,passed,_⟩ := KernelRuns.Look.admitted.same _ _ status _ verdict
      have fit : CallerTables.Fits ops none := by simp [CallerTables.Fits,CallerTables.resources,empty]
      have legal : ¬ Loading.Over t none := by simp [Loading.Over]
      exact ⟨t,ops,d,l,_,_,_,_,a,text,empty,fit,legal,read,parsed_root doc rooted,load,
        startAt,step,actual,Look.admitted_ok passed,done,⟨_,_,both,one,two⟩,
        fun m => ⟨holds m,all_open rel all m⟩⟩

end RustM4.Configured.AliasSurvey
