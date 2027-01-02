import Proofs.M4.SourceOwnedComparisonFrame
import Proofs.M4.SourceSharedFallbacksTable

/-! The parser appends expressions and suspends steps. A dot with arguments is
stored only after they are read, so its step keeps the receiver and the name
until then. These rules follow one choice of receivers for the stored dots,
the suspended dots and the one dot that the current operation works on. Such
an operation stores and suspends no other dot. -/

namespace RustM4.Configured.SourceSharedFallbacks

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedComparison (State Fields)

variable {a b c : raw.Tree} {s u v : katlang_kernel.parser.Stack} {α β γ δ : Type} {h y : Cell}

/-- The cell of an expression in a document. -/
def ofForm : raw.Form → Cell
  | .Dot r _ _ f => .dot r.val f.val
  | .Grace n _ => .grace n.val
  | _ => .other

/-- The expressions of a document as cells. -/
def forms (a : raw.Tree) : List Cell := a.nodes.val.map fun e => ofForm e.form

/-- The dot that waits for its arguments. -/
def supplied : expression.Supply → Cell
  | .Member r _ f _ => .dot r.val f.val
  | _ => .other

/-- The dot that waits at an open bracket. -/
def waiting : expression.Delimited → Cell
  | .Arguments how | .Trailing how => supplied how
  | _ => .other

/-- The dot that a suspended step will store. -/
def awaited : Action → Cell
  | .Expr (.Body what _ _) => waiting what
  | _ => .other

/-- One choice fits the stored dots, the suspended dots and the dot in hand. -/
def Held (h : Cell) (a : raw.Tree) (s : katlang_kernel.parser.Stack) : Prop :=
  ∃ K xs, Fine K (forms a) ∧ Machine.Pending s xs ∧
    ∀ x ∈ h :: xs.map awaited, Sound K (forms a) x

/-- A choice before an operation leads to a choice after it. -/
def Moves (h : Cell) (a : raw.Tree) (s : katlang_kernel.parser.Stack) (b : raw.Tree)
    (u : katlang_kernel.parser.Stack) : Prop := Held h a s → Held h b u

/-- No dot, or the one in hand. -/
def Fits (h x : Cell) : Prop := x = .other ∨ x = h

theorem Held.same (old : Held h a s) (cells : forms b = forms a) : Held h b s := by
  rwa [Held,cells]

theorem Held.drop (old : Held h a s) : Held .other a s := by
  obtain ⟨K,xs,fine,stack,all⟩ := old
  refine ⟨K,xs,fine,stack,fun x mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · trivial
  exact all x (List.mem_cons_of_mem _ mem)

theorem Held.grow {t : List Cell} (old : Held h a s) (cells : forms b = forms a ++ t)
    (new : ∀ K, Fine K (forms a) → Sound K (forms a) h → ∀ x ∈ t, Sound K (forms a ++ t) x) :
    Held h b s := by
  obtain ⟨K,xs,fine,stack,all⟩ := old
  rw [Held,cells]
  exact ⟨K,xs,fine.add (new K fine (all _ List.mem_cons_self)),stack,
    fun x mem => fine.later (all x mem)⟩

theorem Moves.edit (nodes : b.nodes = a.nodes) : Moves h a s b s := fun old =>
  old.same (by rw [forms,nodes]; rfl)

theorem Moves.trans (f : Moves h a s b u) (g : Moves h b u c v) : Moves h a s c v := g ∘ f

private theorem Moves.push {x : Action} (call : katlang_kernel.parser.Stack.push s x = .ok u)
    (fits : Fits h (awaited x)) : Moves h a s a u := by
  rintro ⟨K,xs,fine,stack,all⟩
  refine ⟨K,x :: xs,fine,ParserRoom.Targets.pushed stack call,fun z mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact all _ List.mem_cons_self
  rcases List.mem_cons.mp mem with rfl | mem
  · rcases fits with eq | eq <;> rw [eq]
    · trivial
    exact all _ List.mem_cons_self
  exact all _ (List.mem_cons_of_mem _ mem)

/-- The call precedes the starting tree and stack, so unification fixes the parser first. -/
abbrev Stays [State β] (h : Cell) (m : Result β) (a : raw.Tree)
    (s : katlang_kernel.parser.Stack) :=
  Returns (fun r => Moves h a s (State.tree r) (State.stack s r)) m

section
variable [State β]

theorem done {r : β} (step : Moves h a s (State.tree r) (State.stack s r)) :
    Stays h (.ok r) a s := by
  intro _ call
  cases Result.ok_injective call
  exact step

theorem refused {e} : Stays h (.fail e : Result β) a s := by
  intro _ call
  simp at call

theorem then_skip {m : Result α} {k : α → Result β} (tail : ∀ x, Stays h (k x) a s) :
    Stays h (Aeneas.Std.bind m k) a s := by
  intro r call
  obtain ⟨x,_,rest⟩ := returned call
  exact tail x r rest

theorem then_drop {m : Result (α × γ)} {k : α → γ → Result β}
    (tail : ∀ x y, Stays h (k x y) a s) :
    Stays h (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_skip fun ⟨x,y⟩ => tail x y

private theorem then_state [State α] {m : Result α} {k : α → Result β} (first : Stays h m a s)
    (tail : ∀ x, Stays h (k x) (State.tree x) (State.stack s x))
    (own : ∀ (x : α) (r : β), State.stack (State.stack s x) r = State.stack s r) :
    Stays h (Aeneas.Std.bind m k) a s := by
  intro r call
  obtain ⟨x,step,rest⟩ := returned call
  exact own x r ▸ (first x step).trans (tail x r rest)

theorem then_tree {m : Result raw.Tree} {k : raw.Tree → Result β} (first : Stays h m a s)
    (tail : ∀ t, Stays h (k t) t s) : Stays h (Aeneas.Std.bind m k) a s :=
  then_state first tail fun _ _ => rfl

theorem then_slot {m : Result (α × raw.Tree)} {k : α → raw.Tree → Result β}
    (first : Stays h m a s) (tail : ∀ x t, Stays h (k x t) t s) :
    Stays h (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_state first (fun ⟨x,t⟩ => tail x t) fun _ _ => rfl

theorem then_front {m : Result (raw.Tree × α)} {k : raw.Tree → α → Result β}
    (first : Stays h m a s) (tail : ∀ t x, Stays h (k t x) t s) :
    Stays h (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_state first (fun ⟨t,x⟩ => tail t x) fun _ _ => rfl

/- The remaining rules can move the stack, so the final result has to carry its own. -/
variable (own : ∀ s u (r : β), State.stack s r = State.stack u r := by
  with_unfolding_all exact fun _ _ _ => rfl)
include own

theorem then_parser {m : Result Parser} {k : Parser → Result β} (first : Stays h m a s)
    (tail : ∀ q, Stays h (k q) q.tree q.stack) : Stays h (Aeneas.Std.bind m k) a s :=
  then_state first tail fun _ => own _ _

theorem then_pair {m : Result (α × Parser)} {k : α → Parser → Result β}
    (first : Stays h m a s) (tail : ∀ x q, Stays h (k x q) q.tree q.stack) :
    Stays h (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_state first (fun ⟨x,q⟩ => tail x q) fun _ => own _ _

theorem then_head {m : Result (Parser × α)} {k : Parser → α → Result β}
    (first : Stays h m a s) (tail : ∀ q x, Stays h (k q x) q.tree q.stack) :
    Stays h (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_state first (fun ⟨q,x⟩ => tail q x) fun _ => own _ _

theorem then_fields {m : Result (Fields α γ δ)} {k : Fields α γ δ → Result β}
    (first : Stays h m a s) (tail : ∀ r t x y u z, Stays h (k (r,t,x,y,u,z)) t u) :
    Stays h (Aeneas.Std.bind m k) a s :=
  then_state first (fun ⟨r,t,x,y,u,z⟩ => tail r t x y u z) fun _ => own _ _

theorem then_push {x : Action} {k : katlang_kernel.parser.Stack → Result β}
    (fits : Fits h (awaited x)) (tail : ∀ u, Stays h (k u) a u) :
    Stays h (Aeneas.Std.bind (katlang_kernel.parser.Stack.push s x) k) a s := by
  intro r call
  obtain ⟨u,step,rest⟩ := returned call
  exact own u s r ▸ (Moves.push step fits).trans (tail u r rest)

end

/-- One step through an extracted body. A result that carries neither the
tree nor the stack is unrestricted in the continuation. -/
scoped macro "shared_step" : tactic => `(tactic|
  first
  | ((with_reducible refine done ?_)
     first | exact Moves.edit rfl | apply_assumption)
  | with_reducible exact refused
  | ((with_reducible show Fits _ _) ; first | assumption | exact .inl rfl | exact .inr rfl)
  | with_reducible first
      | refine then_parser (first := ?_) (tail := fun _ => ?_)
      | refine then_fields (first := ?_) (tail := fun _ _ _ _ _ _ => ?_)
      | refine then_pair (first := ?_) (tail := fun _ _ => ?_)
      | refine then_head (first := ?_) (tail := fun _ _ => ?_)
      | refine then_tree ?_ fun _ => ?_
      | refine then_slot ?_ fun _ _ => ?_
      | refine then_front ?_ fun _ _ => ?_
      | refine then_push (fits := ?_) (tail := fun _ => ?_)
      | refine then_drop fun _ _ => ?_
      | refine then_skip fun _ => ?_
  | (with_reducible intro)
  | split
  | simp only [Access.Placement.Pass.uncurryPair])

end RustM4.Configured.SourceSharedFallbacks
