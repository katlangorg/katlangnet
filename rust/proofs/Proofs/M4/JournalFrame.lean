import Proofs.M4.BlockBudget

/-! The reader stays on its original token tape. The significant
token index and the last trivia offset both make progress. Neither an
earlier error nor a terminal stop can be erased by a later action.
The retained diagnostic prefix can be empty throughout. -/

namespace RustM4.ParserRoom.Journal

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

structure Stamp where
  index : Nat
  used : Nat
  errors : Nat
  stopped : Bool
  tape : layout.Tape

def stamp (r : reader.Reader) : Stamp :=
  ⟨r.at.val,Driver.mark r.fill,r.notes.errors.val,r.stopped,r.tape⟩

def Clean (s : Stamp) := s.errors = 0 ∧ s.stopped = false

structure Preserved (a b : Stamp) : Prop where
  index : a.index ≤ b.index
  used : a.used ≤ b.used
  errors : a.errors ≤ b.errors
  stopped : b.stopped = false → a.stopped = false

theorem Preserved.refl (a) : Preserved a a := ⟨le_rfl,le_rfl,le_rfl,id⟩

theorem Preserved.trans {a b c} (ab : Preserved a b) (bc : Preserved b c) : Preserved a c :=
  ⟨ab.index.trans bc.index,ab.used.trans bc.used,ab.errors.trans bc.errors,
   ab.stopped ∘ bc.stopped⟩

theorem Preserved.clean {a b} (ab : Preserved a b) (last : Clean b) : Clean a :=
  ⟨Nat.eq_zero_of_le_zero (last.1 ▸ ab.errors : a.errors ≤ 0),ab.stopped last.2⟩

def OnTape (w : Driver.SourceFile) (s : Stamp) :=
  s.tape = w.initial.input.tape ∧ s.index ≤ w.s.page.words.length

structure Tracked (a b : Stamp) : Prop extends Preserved a b where
  tape : b.tape = a.tape
  bound : ∀ {w}, OnTape w a → OnTape w b

theorem Tracked.refl (a) : Tracked a a := ⟨.refl _,rfl,fun ok => ok⟩

theorem Tracked.trans {a b c} (ab : Tracked a b) (bc : Tracked b c) : Tracked a c :=
  ⟨ab.toPreserved.trans bc.toPreserved,bc.tape.trans ab.tape,fun ok => bc.bound (ab.bound ok)⟩

class Read (α : Type) where
  get : α → Stamp

instance : Read reader.Reader := ⟨stamp⟩
instance : Read Parser := ⟨fun p => stamp p.input⟩
instance (priority := high) {α : Type} : Read (reader.Reader × α) := ⟨fun z => stamp z.1⟩
instance (priority := high) {α : Type} : Read (Parser × α) := ⟨fun z => stamp z.1.input⟩
instance (priority := high) {α : Type} : Read (layout.Tape × Usize × diagnostics.Notices ×
    recovery.Owed × Option source.Offset × Option source.Offset × Usize × Bool × α) :=
  ⟨fun ⟨t,i,d,_,used,_,_,halt,_⟩ => ⟨i.val,Driver.mark used,d.errors.val,halt,t⟩⟩
instance (priority := low) {α β : Type} [Read β] : Read (α × β) := ⟨fun z => Read.get z.2⟩

variable {a : Stamp} {α β : Type}

abbrev Keeps (a : Stamp) {α : Type} [Read α] (m : Result α) :=
  Returns (fun u => Tracked a (Read.get u)) m

theorem bind [Read α] [Read β] {m : Result α} {k : α → Result β}
    (first : Keeps a m) (thenDo : ∀ u, Keeps (Read.get u) (k u)) :
    Keeps a (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,call,step⟩ := returned get
  exact (first _ call).trans (thenDo u v step)

theorem skip [Read β] {m : Result α} {k : α → Result β}
    (thenDo : ∀ u, Keeps a (k u)) : Keeps a (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,_,step⟩ := returned get
  exact thenDo u v step

theorem done [Read α] (v : α) (h : Tracked a (Read.get v)) :
    Keeps a (.ok v) := by
  intro _ get
  cases Result.ok_injective get
  exact h

theorem impossible [Read α] (e) : Keeps a (Result.fail e : Result α) := by
  intro v get
  simp at get

scoped macro "journal_step" : tactic => `(tactic|
  first
  | (apply Journal.done; exact Tracked.refl _)
  | apply Journal.impossible
  | (apply Journal.bind <;> [skip; port_arg])
  | (apply Journal.skip; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

end RustM4.ParserRoom.Journal
