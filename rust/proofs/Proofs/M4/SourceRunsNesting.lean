import Proofs.M4.SourceRunsTexts
import Proofs.M4.SourceRunsChecks

/-! Runs without a resource table for every capacity and every profile with enough room. Only the
reader looks at the profile, as the largest nesting that it allows. So `parse` takes that limit
instead, and a run carries an unknown limit of the form `m + 13`. -/

open Aeneas Aeneas.Std Result

set_option backward.match.sparseCases false

namespace RustM4.SourceRuns

open katlang_kernel

namespace Look

/-- `reader.Reader.new` with the nesting limit of the profile. -/
def entered (tape : layout.Tape) (notes : diagnostics.Notices) (maximum : Usize) : Result reader.Reader := do
  let owed ← recovery.Owed.empty
  ok { tape, «at» := 0#usize, notes, owed, fill := none, first_reserved := none,
       recovered_literals := 0#usize, stopped := false, owned := none, reported := none,
       reserved := 0#usize, nesting := 0#usize, maximum }

/-- `parser.parse` with the nesting limit of the profile. -/
def parse (text : Slice U16) (capacity maximum : Usize) : Result raw.Document := do
  let lexed ← lexer.tokenize text capacity
  let tree ← raw.Tree.new
  let b ← alloc.vec.Vec.is_empty lexed.items
  if b then
    ok { tokens := lexed.items, numbers := lexed.numbers, tree, root := none,
         diagnostics := lexed.diagnostics, first_reserved := none, height := none }
  else
    let t ← layout.Tape.new lexed.items
    let input ← entered t lexed.diagnostics maximum
    let (output,tree1) ← raw.Tree.bundle tree
    let (root,tree2) ← raw.Tree.body tree1 output false
    let d ← parser.declarations.Declarations.new
    let machine ← parser.declarations.Parser.start_root
      { input, tree := tree2, numbers := lexed.numbers, declarations := d,
        stack := { slots := alloc.vec.Vec.new parser.Action, depth := 0#usize }, result := none } root
    parser.Parser.complete machine text root

/-- `with_modules` without a table, with the nesting limit beside the profile. -/
def limited (text : Slice U16) (capacity maximum : Usize) (profile : reader.Profile)
    (operations : Slice prelude.Operation) (policy : budget.Policy) : Result Analysis := do
  let document ← parse text capacity maximum
  let l ← acquire text document profile operations policy none
  complete l

private theorem new_eq {maximum : Usize} {profile : reader.Profile}
    (h : maximum.val = RustM3.Grammar.ceiling profile)
    (tape : layout.Tape) (notes : diagnostics.Notices) :
    reader.Reader.new tape notes profile = entered tape notes maximum := by
  unfold reader.Reader.new entered
  cases profile with
  | Native =>
    have e : maximum = 8192#usize := UScalar.eq_of_val_eq h
    simp only [e,bind_ok]
  | Reference =>
    have e : maximum = reader.REFERENCE := UScalar.eq_of_val_eq (by rw [h,reader.REFERENCE]; rfl)
    simp only [e,bind_ok]
  | Nested used =>
    have e : maximum = core.num.Usize.saturating_sub reader.REFERENCE used :=
      UScalar.eq_of_val_eq (by rw [h,RustM3.sub_val,reader.REFERENCE]; rfl)
    simp only [e,bind_ok]

private theorem parse_eq {text : Slice U16} {capacity maximum : Usize} {profile : reader.Profile}
    (h : maximum.val = RustM3.Grammar.ceiling profile) :
    parser.parse text capacity profile = parse text capacity maximum := by
  unfold parser.parse parse
  simp only [new_eq h]

private theorem limited_eq {text : Slice U16} {capacity maximum : Usize} {profile : reader.Profile}
    {operations : Slice prelude.Operation} {policy : budget.Policy}
    (h : maximum.val = RustM3.Grammar.ceiling profile) :
    with_modules text capacity profile operations policy none =
      limited text capacity maximum profile operations policy := by
  unfold with_modules limited
  rw [parse_eq h]

/-! ### The end of the support search -/

def undetermined (o : signature.Outcome) : Result Unit :=
  match o with
  | .Undetermined => ok ()
  | _ => fail .panic

private theorem undetermined_ok {o : signature.Outcome} {u : Unit} (h : undetermined o = ok u) :
    o = .Undetermined := by
  unfold undetermined at h
  split at h
  · rfl
  · exact absurd h fail_not_ok

/-- The search finished without a stop. -/
def settledSearch (a : Analysis) : Result Unit := do
  massert (a.document.diagnostics.errors = 0#usize)
  massert (a.selection.finished = true)
  absent a.meter.failure

/-- Every signature has its answer. -/
def answeredAll (a : Analysis) : Result Unit := do
  settledSearch a
  admitted a.admission
  massert (a.reports.errors = 0#usize)
  empty a.selection.refusals

/-- One group without an answer, with this many equations and links. -/
def undecided (errors links : Usize) (a : Analysis) : Result Unit := do
  settledSearch a
  absent a.admission
  massert (a.reports.errors = errors)
  let r ← lone a.selection.refusals
  undetermined r.outcome
  massert (alloc.vec.Vec.len r.equations = errors)
  massert (alloc.vec.Vec.len r.links = links)

private theorem answeredAll_ok {a : Analysis} {u : Unit} (h : answeredAll a = ok u) (errors links : Nat) :
    Required.SupportDecision a true errors links := by
  simp only [answeredAll,settledSearch,bind_iff,massert_iff,absent_iff,empty_iff] at h
  obtain ⟨_,⟨_,h1,_,h2,h3⟩,_,h4,_,h5,h6⟩ := h
  exact ⟨by rw [h1]; rfl,h2,h3,admitted_ok h4,by rw [h5]; rfl,h6⟩

private theorem undecided_ok {errors links : Usize} {a : Analysis} {u : Unit}
    (h : undecided errors links a = ok u) :
    Required.SupportDecision a false errors.val links.val := by
  simp only [undecided,settledSearch,bind_iff,massert_iff,absent_iff,lone_iff] at h
  obtain ⟨_,⟨_,h1,_,h2,h3⟩,_,h4,_,h5,r,h6,_,h7,_,h8,h9⟩ := h
  refine ⟨by rw [h1]; rfl,h2,h3,h4,by rw [h5],r,h6,undetermined_ok h7,?_,?_⟩
  · simpa using congrArg UScalar.val h8
  · simpa using congrArg UScalar.val h9

def answeredRun (text : Slice U16) (capacity maximum : Usize) (profile : reader.Profile)
    (operations : Slice prelude.Operation) (policy : budget.Policy) : Result Unit := do
  let a ← limited text capacity maximum profile operations policy
  answeredAll a

def undecidedRun (errors links : Usize) (text : Slice U16) (capacity maximum : Usize)
    (profile : reader.Profile) (operations : Slice prelude.Operation) (policy : budget.Policy) :
    Result Unit := do
  let a ← limited text capacity maximum profile operations policy
  undecided errors links a

end Look

end RustM4.SourceRuns

copy_runs RustM4.SourceRuns.Look.answeredRun RustM4.SourceRuns.Look.undecidedRun

namespace RustM4.SourceRuns

open katlang_kernel

/-- The unknown parts of a run: the capacity, the spare nesting and the profile. -/
abbrev Host := Nat × Nat × KernelRuns.reader.Profile

/-- An unknown host that breaks the claim if any host does. -/
theorem everywhere {Q : Host → Prop} (h : Q (@Classical.epsilon Host ⟨(0,0,.Native)⟩ fun x => ¬ Q x))
    (x : Host) : Q x :=
  Classical.byContradiction fun k =>
    @Classical.epsilon_spec Host (fun x => ¬ Q x) ⟨x,k⟩ h

noncomputable def answers (l : List Nat) (x : Host) : Prop :=
  KernelRuns.Look.answeredRun (Vect.of l) x.1 (Nat.add x.2.1 13) x.2.2 Vect.empty policy' = some ()
noncomputable def undecides (errors links : Nat) (l : List Nat) (x : Host) : Prop :=
  KernelRuns.Look.undecidedRun errors links (Vect.of l) x.1 (Nat.add x.2.1 13) x.2.2 Vect.empty policy' =
    some ()

private theorem profile_copy (p : reader.Profile) : ∃ p', KernelRuns.reader.Profile.same p' p := by
  cases p with
  | Native => exact ⟨_,.Native⟩
  | Reference => exact ⟨_,.Reference⟩
  | Nested used => exact ⟨_,.Nested _ _ rfl⟩

/-- What every host gives for one text. -/
def Decides (s : String) (keep : Bool) (errors links : Nat) : Prop :=
  ∀ (cap : Usize) (profile : reader.Profile), 13 ≤ RustM3.Grammar.ceiling profile →
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ a,
      t.val = RustM2.Encoding.units s ∧ ops.val = [] ∧
      with_modules t cap profile ops ⟨1073741824#usize,none⟩ none = .ok a ∧
      Required.SupportDecision a keep errors links

theorem room (profile : reader.Profile) (h : 13 ≤ RustM3.Grammar.ceiling profile) :
    ∃ (m : Nat) (maximum : Usize), maximum.val = RustM3.Grammar.ceiling profile ∧ Num (Nat.add m 13) maximum := by
  have small : RustM3.Grammar.ceiling profile ≤ 8192 := by cases profile <;> simp only [RustM3.Grammar.ceiling] <;> omega
  obtain ⟨x,hx⟩ := number (RustM3.Grammar.ceiling profile) (by omega)
  exact ⟨RustM3.Grammar.ceiling profile - 13,x,hx,by change x.val = _ + 13; omega⟩

theorem decides_true {s : String} {l : List Nat} (hl : Spelled s l) (small : l.length ≤ 4294967295)
    (run : ∀ x, answers l x) (errors links : Nat) : Decides s true errors links := by
  intro cap profile h
  obtain ⟨m,maximum,eq,num⟩ := room profile h
  obtain ⟨p,sp⟩ := profile_copy profile
  obtain ⟨t,ht,st⟩ := submitted hl small
  obtain ⟨ops,ho,so⟩ := operations
  obtain ⟨_,go,_⟩ := KernelRuns.Look.answeredRun.same _ _ st _ cap rfl _ _ num _ _ sp _ _ so _ _ policy_same
    _ (run (cap.val,m,p))
  simp only [Look.answeredRun,Look.bind_iff] at go
  obtain ⟨a,call,done⟩ := go
  exact ⟨t,ops,a,ht,ho,(Look.limited_eq eq).trans call,Look.answeredAll_ok done errors links⟩

theorem decides_false {s : String} {l : List Nat} (hl : Spelled s l) (small : l.length ≤ 4294967295)
    {errors links : Nat} (run : ∀ x, undecides errors links l x) (e : errors ≤ 4294967295)
    (k : links ≤ 4294967295) : Decides s false errors links := by
  intro cap profile h
  obtain ⟨m,maximum,eq,num⟩ := room profile h
  obtain ⟨p,sp⟩ := profile_copy profile
  obtain ⟨t,ht,st⟩ := submitted hl small
  obtain ⟨ops,ho,so⟩ := operations
  obtain ⟨i,rfl⟩ := number errors e
  obtain ⟨j,rfl⟩ := number links k
  obtain ⟨_,go,_⟩ := KernelRuns.Look.undecidedRun.same _ i rfl _ j rfl _ _ st _ cap rfl _ _ num _ _ sp _ _ so
    _ _ policy_same _ (run (cap.val,m,p))
  simp only [Look.undecidedRun,Look.bind_iff] at go
  obtain ⟨a,call,done⟩ := go
  exact ⟨t,ops,a,ht,ho,(Look.limited_eq eq).trans call,Look.undecided_ok done⟩

end RustM4.SourceRuns
