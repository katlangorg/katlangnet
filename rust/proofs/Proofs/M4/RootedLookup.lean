import Proofs.M4.RootlessLookup
import Proofs.M4.RootWork

/-! A module history still needs construction if a parsed root
could load a module, even when the run will not publish a result.
Keep both resource orders and the separate lexical provider witness. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

def LookupWitnesses : Prop :=
  (∀ reversed : Bool, ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation,
    ∃ table : modules.source.Inputs, ∃ left right a,
      t.val = RustM2.Encoding.units "A = load('a')\nB = load('b')\nA.X, B.Y" ∧ ops.val = [] ∧
      Required.Provided left "a" "public X = 1" ∧ Required.Provided right "b" "public Y = 2" ∧
      table.resources.val = (if reversed then [right,left] else [left,right]) ∧
      table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t 1000#usize .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.TwoImports a) ∧
  (∃ t : RustM3.Units, ∃ out, t.val = RustM2.Encoding.units "open Lib\nLib = { public X = 1 }\nA = X + y" ∧
    katlang_kernel.run t = .ok out ∧ Required.Provider out.input)

def Fetched : Prop :=
  ∀ t cap profile ops policy table, CallerTables.Fits ops (some table) →
    ¬Loading.Over t (some table) → ∀ d l a,
    parser.parse t cap profile = .ok d → d.root ≠ none → d.diagnostics.errors.val = 0 →
    acquire t d profile ops policy (some table) = .ok l →
    with_modules t cap profile ops policy (some table) = .ok a →
    SourceImage.Acquired t d profile ops (some table) l

def RootedLookup : Prop :=
  ∀ t cap profile ops policy inputs, CallerTables.Fits ops inputs → ¬Loading.Over t inputs →
  ∀ d l a, parser.parse t cap profile = .ok d → d.root ≠ none →
    acquire t d profile ops policy inputs = .ok l →
    with_modules t cap profile ops policy inputs = .ok a →
    SourceImage.Acquired t d profile ops inputs l → EntryChecks l policy inputs →
    a.rewrites.complete = true → LookupAt l a

private theorem inspected (all : Completion.SourceLookup) {t cap profile ops policy inputs d l a}
    (fit : CallerTables.Fits ops inputs) (within : ¬Loading.Over t inputs)
    (read : parser.parse t cap profile = .ok d)
    (run : acquire t d profile ops policy inputs = .ok l)
    (call : with_modules t cap profile ops policy inputs = .ok a) :
    SourceImage.Acquired t d profile ops inputs l ∧
      (a.rewrites.complete = true → LookupAt l a) := by
  obtain ⟨_,_,_,get,take,done,acquired,full⟩ := all.2.2 t cap profile ops policy inputs fit within
  cases Result.ok_injective (get.symm.trans read)
  cases Result.ok_injective (take.symm.trans run)
  cases Result.ok_injective (done.symm.trans call)
  exact ⟨acquired,full⟩

theorem source_lookup :
    Completion.SourceLookup ↔ LookupWitnesses ∧ Total ∧ Fetched ∧ RootedLookup := by
  constructor
  · intro all
    refine ⟨⟨all.1,all.2.1⟩,regular.mpr ?_,?_,?_⟩
    · intro t cap profile ops policy inputs fit within
      obtain ⟨_,_,_,_,_,call,_⟩ := all.2.2 t cap profile ops policy inputs fit within
      exact ⟨_,call⟩
    · intro t cap profile ops policy table fit within d l a read _ _ run call
      exact (inspected all fit within read run call).1
    intro t cap profile ops policy inputs fit within d l a read _ run call _ _
    exact (inspected all fit within read run call).2
  rintro ⟨⟨imports,provider⟩,total,fetched,rooted⟩
  refine ⟨imports,provider,?_⟩
  intro t cap profile ops policy inputs fit within
  obtain ⟨a,call⟩ := total t cap profile ops policy inputs fit
  obtain ⟨d,l,_,_,_,_,read,run,_⟩ := Applied.receipt call within
  by_cases nil : d.root = none
  · obtain ⟨_,_,got,last,image,full⟩ := Idle.lookup read nil fit within policy
    exact ⟨_,_,_,read,got,last,image,full⟩
  have image : SourceImage.Acquired t d profile ops inputs l := by
    apply from_table read fit run
    intro configured _ noErrors
    cases inputs with
    | none => exact (configured rfl).elim
    | some table => exact fetched t cap profile ops policy table fit within d l a read nil noErrors run call
  exact ⟨d,l,a,read,run,call,image,fun active =>
    rooted t cap profile ops policy inputs fit within d l a read nil run call image
      (checks read fit run call active) active⟩

end RustM4.Configured
