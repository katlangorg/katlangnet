import Proofs.M4.SourceOwnedComparisonFrame

/-! A property or an assignment waits directly on the scope that it will
write into. The row that schedules such a job has just put that scope
back. No other step adds a writer. These rules follow the condition
through an extracted body. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedWriters

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open SourceOwnedComparison (State Fields)

variable {α β γ δ : Type} {P Q R : katlang_kernel.parser.Stack → Prop} {p : Parser}
  {s u : katlang_kernel.parser.Stack} {o : Option raw.Body} {x : Action} {xs : List Action}

/-- The body that a suspended property or assignment will write into. -/
def writes : Action → Option raw.Body
  | .Body (.Property i _ _ _ _) => some i
  | .Body (.Assignment a) => some a.scope.body
  | _ => none

/-- The body of the scope that runs next, if a scope does. -/
def top : List Action → Option raw.Body
  | .Body (.Scope st) :: _ => some st.body
  | _ => none

/-- Every suspended writer has its own scope directly below it. -/
def Seated : List Action → Prop
  | [] => True
  | x :: xs => (∀ i, writes x = some i → top xs = some i) ∧ Seated xs

/-- The jobs of the stack are seated. If a body is given, its scope runs next. -/
def Held (o : Option raw.Body) (s : katlang_kernel.parser.Stack) : Prop :=
  ∃ xs, Machine.Pending s xs ∧ Seated xs ∧ ∀ i, o = some i → top xs = some i

abbrev Ready := Held none

theorem Held.free (h : Held o s) : Ready s :=
  let ⟨xs,here,seated,_⟩ := h
  ⟨xs,here,seated,nofun⟩

private theorem top_cons : top (x :: xs) = top [x] := by
  cases x with
  | Body step => cases step <;> rfl
  | _ => rfl

/-- A new writer needs its scope on top. Any other job fits every stack. -/
theorem Held.push (h : Held o s) (call : katlang_kernel.parser.Stack.push s x = .ok u)
    (fit : ∀ i, writes x = some i → o = some i := by rintro _ ⟨⟩) : Held (top [x]) u :=
  let ⟨_,here,seated,own⟩ := h
  ⟨_,ParserRoom.Targets.pushed here call,⟨fun i eq => own i (fit i eq),seated⟩,
    fun _ eq => top_cons.trans eq⟩

/-! ## Calls -/

/-- A call that starts with `P` returns with `Q`. A result without a stack
keeps the one it started from. -/
abbrev Moves [State β] (P Q : katlang_kernel.parser.Stack → Prop) (m : Result β)
    (s : katlang_kernel.parser.Stack) :=
  Returns (fun r => P s → Q (State.stack s r)) m

abbrev Keeps [State β] (P : katlang_kernel.parser.Stack → Prop) (m : Result β)
    (s : katlang_kernel.parser.Stack) := Moves P P m s

section
variable [State β]

theorem done {r : β} (h : P s → Q (State.stack s r)) : Moves P Q (.ok r) s := by
  intro _ call
  cases Result.ok_injective call
  exact h

theorem refused {e} : Moves P Q (.fail e : Result β) s := by
  intro _ call
  simp at call

/-- A call that returns the stack it was given keeps any condition on it. -/
theorem still {m : Result β} (same : ∀ r, m = .ok r → State.stack s r = s) : Keeps P m s := by
  intro r call held
  rw [same r call]
  exact held

theorem relax {i} {m : Result β} (h : Moves Ready Q m s) : Moves (Held (some i)) Q m s :=
  fun r call held => h r call held.free

theorem then_skip {m : Result α} {k : α → Result β} (tail : ∀ x, Moves P Q (k x) s) :
    Moves P Q (Aeneas.Std.bind m k) s := by
  intro r call
  obtain ⟨x,_,rest⟩ := returned call
  exact tail x r rest

theorem then_drop {m : Result (α × γ)} {k : α → γ → Result β}
    (tail : ∀ x y, Moves P Q (k x y) s) :
    Moves P Q (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) s :=
  then_skip fun ⟨x,y⟩ => tail x y

private theorem then_state [State α] {m : Result α} {k : α → Result β} (first : Keeps P m s)
    (tail : ∀ x, Moves P Q (k x) (State.stack s x))
    (own : ∀ (x : α) (r : β), State.stack (State.stack s x) r = State.stack s r) :
    Moves P Q (Aeneas.Std.bind m k) s := by
  intro r call held
  obtain ⟨x,step,rest⟩ := returned call
  rw [← own x r]
  exact tail x r rest (first x step held)

/- The remaining rules can move the stack, so the final result has to carry its own. -/
variable (own : ∀ s u (r : β), State.stack s r = State.stack u r := by
  with_unfolding_all exact fun _ _ _ => rfl)
include own

theorem then_parser {m : Result Parser} {k : Parser → Result β} (first : Keeps P m s)
    (tail : ∀ q, Moves P Q (k q) q.stack) : Moves P Q (Aeneas.Std.bind m k) s :=
  then_state first tail fun _ => own _ _

theorem then_pair {m : Result (α × Parser)} {k : α → Parser → Result β} (first : Keeps P m s)
    (tail : ∀ x q, Moves P Q (k x q) q.stack) :
    Moves P Q (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) s :=
  then_state first (fun ⟨x,q⟩ => tail x q) fun _ => own _ _

theorem then_head {m : Result (Parser × α)} {k : Parser → α → Result β} (first : Keeps P m s)
    (tail : ∀ q x, Moves P Q (k q x) q.stack) :
    Moves P Q (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) s :=
  then_state first (fun ⟨q,x⟩ => tail q x) fun _ => own _ _

theorem then_fields {m : Result (Fields α γ δ)} {k : Fields α γ δ → Result β}
    (first : Keeps P m s) (tail : ∀ r t x y u z, Moves P Q (k (r,t,x,y,u,z)) u) :
    Moves P Q (Aeneas.Std.bind m k) s :=
  then_state first (fun ⟨r,t,x,y,u,z⟩ => tail r t x y u z) fun _ => own _ _

/-- A job that writes into no scope fits every stack. -/
theorem then_push {k : katlang_kernel.parser.Stack → Result β} (free : writes x = none)
    (tail : ∀ u, Moves Ready Q (k u) u) :
    Moves Ready Q (Aeneas.Std.bind (katlang_kernel.parser.Stack.push s x) k) s := by
  intro r call held
  obtain ⟨u,push,rest⟩ := returned call
  rw [own s u r]
  exact tail u r rest (held.push push fun _ eq => nomatch free.symm.trans eq).free

private theorem then_body {x} {k : Parser → Result β}
    (turn : ∀ u, katlang_kernel.parser.Stack.push p.stack (.Body x) = .ok u → P p.stack → R u)
    (tail : ∀ q, Moves R Q (k q) q.stack) :
    Moves P Q (Aeneas.Std.bind (Parser.body p x) k) p.stack := by
  intro r call held
  obtain ⟨q,step,rest⟩ := returned call
  rw [Parser.body] at step
  obtain ⟨u,push,step⟩ := returned step
  cases Result.ok_injective step
  rw [own p.stack u r]
  exact tail _ r rest (turn u push held)

/-- A scope that was just put back can take a writer. -/
theorem then_enter {st} {k : Parser → Result β}
    (tail : ∀ q, Moves (Held (some st.body)) Q (k q) q.stack) :
    Moves (Held o) Q (Aeneas.Std.bind (Parser.body p (.Scope st)) k) p.stack :=
  then_body own (fun _ push held => held.push push) tail

/-- The writer takes its place on that scope. -/
theorem then_seat {i x} {k : Parser → Result β} (fit : writes (.Body x) = some i)
    (tail : ∀ q, Moves Ready Q (k q) q.stack) :
    Moves (Held (some i)) Q (Aeneas.Std.bind (Parser.body p x) k) p.stack :=
  then_body own (fun _ push held => (held.push push fun _ eq => fit.symm.trans eq).free) tail

end

/-! ## Scheduling -/

theorem expr {x} : Keeps Ready (Parser.expression p x) p.stack := by
  unfold Parser.expression
  exact then_push (free := rfl) (tail := fun _ => done id)

theorem plan {x} (free : writes (.Body x) = none) : Keeps Ready (Parser.body p x) p.stack := by
  unfold Parser.body
  exact then_push (free := free) (tail := fun _ => done id)

/-- One step through an extracted body. A result that does not carry the
stack is unrestricted in the continuation. The scope on top is forgotten
only when no other step applies. -/
scoped macro "writers_step" : tactic => `(tactic|
  first
  | ((with_reducible refine done ?_); first | exact id | exact Held.free)
  | with_reducible exact refused
  | with_reducible refine then_enter (tail := fun _ => ?_)
  | ((with_reducible refine then_seat (fit := ?_) (tail := fun _ => ?_)); exact rfl)
  | ((with_reducible refine then_push (free := ?_) (tail := fun _ => ?_)); exact rfl)
  | with_reducible first
      | refine then_parser (first := ?_) (tail := fun _ => ?_)
      | refine then_fields (first := ?_) (tail := fun _ _ _ _ _ _ => ?_)
      | refine then_pair (first := ?_) (tail := fun _ _ => ?_)
      | refine then_head (first := ?_) (tail := fun _ _ => ?_)
      | refine then_drop fun _ _ => ?_
      | refine then_skip fun _ => ?_
  | split
  | simp only [Access.Placement.Pass.uncurryPair]
  | with_reducible refine relax ?_)

/-- Walks an unfolded body with the listed calls and the two ways to schedule a job. -/
scoped macro "writers_walk" "[" calls:ident,* "]" : tactic => do
  let known ← calls.getElems.mapM fun call => `(tactic| with_reducible apply $call)
  `(tactic| repeat' first
    $[| $known:tactic]*
    | with_reducible exact expr
    | ((with_reducible refine plan ?_); exact rfl)
    | writers_step)

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedWriters
