import Proofs.M4.AssignmentWalk
import Proofs.M4.PlacementCalls

/-! A comparison owns the link list that it is still writing. Every
other parser step leaves the link table alone, adds no frame that holds
a chain and stores no comparison over a chain the tree did not name
before. These rules follow that frame through an extracted body. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedComparison

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

variable {a b c : raw.Tree} {s u v : katlang_kernel.parser.Stack} {α β γ δ : Type}

/-- The chain that a suspended comparison will extend next. -/
def pending : Action → Option raw.Chain
  | .Expr (.Compare _ k _ _) => k
  | _ => none

/-- Newest frame first, with one entry for every frame that holds a chain. -/
def chains (xs : List Action) : List raw.Chain := xs.filterMap pending

/-- Some stored comparison refers to the chain. -/
def Named (a : raw.Tree) (k : raw.Chain) : Prop :=
  ∃ e ∈ a.nodes.val, ∃ n, e.form = .Comparison n k

/-- The frames below keep their order. Frames added above them hold no chain. -/
structure Quiet (a : raw.Tree) (s : katlang_kernel.parser.Stack) (b : raw.Tree)
    (u : katlang_kernel.parser.Stack) : Prop where
  links : b.links = a.links
  named : ∀ k, Named b k → Named a k
  stack : ∀ xs, Machine.Pending s xs → ∃ ys, Machine.Pending u ys ∧ chains ys = chains xs

theorem Quiet.edit (links : b.links = a.links) (nodes : b.nodes = a.nodes) : Quiet a s b s :=
  ⟨links,fun _ ⟨e,mem,h⟩ => ⟨e,nodes ▸ mem,h⟩,fun xs h => ⟨xs,h,rfl⟩⟩

theorem Quiet.refl (a s) : Quiet a s a s := .edit rfl rfl

theorem Quiet.trans (f : Quiet a s b u) (g : Quiet b u c v) : Quiet a s c v := by
  refine ⟨g.links.trans f.links,fun k h => f.named k (g.named k h),fun xs h => ?_⟩
  obtain ⟨ys,mid,same⟩ := f.stack xs h
  obtain ⟨zs,last,eq⟩ := g.stack ys mid
  exact ⟨zs,last,eq.trans same⟩

private theorem Quiet.push {x : Action} (call : katlang_kernel.parser.Stack.push s x = .ok u)
    (free : pending x = none) : Quiet a s a u :=
  ⟨rfl,fun _ h => h,
    fun _ h => ⟨_,ParserRoom.Targets.pushed h call,List.filterMap_cons_none free⟩⟩

/-! ## Results

An intermediate result may carry the whole parser or just a new tree.
A result without a stack keeps the one it started from. -/

class State (β : Type) where
  tree : β → raw.Tree
  stack : katlang_kernel.parser.Stack → β → katlang_kernel.parser.Stack

instance : State Parser := ⟨(·.tree),fun _ p => p.stack⟩
instance : State raw.Tree := ⟨id,fun s _ => s⟩
instance [State β] : State (α × β) := ⟨fun r => State.tree r.2,fun s r => State.stack s r.2⟩
instance (priority := low) [State α] : State (α × β) :=
  ⟨fun r => State.tree r.1,fun s r => State.stack s r.1⟩

/-- Loops return the fields of a parser side by side. -/
abbrev Fields (α β γ : Type) :=
  reader.Reader × raw.Tree × α × β × katlang_kernel.parser.Stack × γ

instance (priority := high) : State (Fields α β γ) := ⟨(·.2.1),fun _ r => r.2.2.2.2.1⟩

/-- The call precedes the starting tree and stack, so unification fixes the parser first. -/
abbrev Stays [State β] (m : Result β) (a : raw.Tree) (s : katlang_kernel.parser.Stack) :=
  Returns (fun r => Quiet a s (State.tree r) (State.stack s r)) m

section
variable [State β]

theorem done {r : β} (h : Quiet a s (State.tree r) (State.stack s r)) : Stays (.ok r) a s := by
  intro _ call
  cases Result.ok_injective call
  exact h

theorem refused {e} : Stays (.fail e : Result β) a s := by
  intro _ call
  simp at call

theorem then_skip {m : Result α} {k : α → Result β} (tail : ∀ x, Stays (k x) a s) :
    Stays (Aeneas.Std.bind m k) a s := by
  intro r call
  obtain ⟨x,_,rest⟩ := returned call
  exact tail x r rest

theorem then_drop {m : Result (α × γ)} {k : α → γ → Result β}
    (tail : ∀ x y, Stays (k x y) a s) :
    Stays (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_skip fun ⟨x,y⟩ => tail x y

private theorem then_state [State α] {m : Result α} {k : α → Result β} (first : Stays m a s)
    (tail : ∀ x, Stays (k x) (State.tree x) (State.stack s x))
    (own : ∀ (x : α) (r : β), State.stack (State.stack s x) r = State.stack s r) :
    Stays (Aeneas.Std.bind m k) a s := by
  intro r call
  obtain ⟨x,step,rest⟩ := returned call
  exact own x r ▸ (first x step).trans (tail x r rest)

theorem then_tree {m : Result raw.Tree} {k : raw.Tree → Result β} (first : Stays m a s)
    (tail : ∀ t, Stays (k t) t s) : Stays (Aeneas.Std.bind m k) a s :=
  then_state first tail fun _ _ => rfl

theorem then_slot {m : Result (α × raw.Tree)} {k : α → raw.Tree → Result β}
    (first : Stays m a s) (tail : ∀ x t, Stays (k x t) t s) :
    Stays (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_state first (fun ⟨x,t⟩ => tail x t) fun _ _ => rfl

theorem then_front {m : Result (raw.Tree × α)} {k : raw.Tree → α → Result β}
    (first : Stays m a s) (tail : ∀ t x, Stays (k t x) t s) :
    Stays (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_state first (fun ⟨t,x⟩ => tail t x) fun _ _ => rfl

/- The remaining rules can move the stack, so the final result has to carry its own. -/
variable (own : ∀ s u (r : β), State.stack s r = State.stack u r := by
  with_unfolding_all exact fun _ _ _ => rfl)
include own

theorem then_parser {m : Result Parser} {k : Parser → Result β} (first : Stays m a s)
    (tail : ∀ q, Stays (k q) q.tree q.stack) : Stays (Aeneas.Std.bind m k) a s :=
  then_state first tail fun _ => own _ _

theorem then_pair {m : Result (α × Parser)} {k : α → Parser → Result β}
    (first : Stays m a s) (tail : ∀ x q, Stays (k x q) q.tree q.stack) :
    Stays (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_state first (fun ⟨x,q⟩ => tail x q) fun _ => own _ _

theorem then_head {m : Result (Parser × α)} {k : Parser → α → Result β}
    (first : Stays m a s) (tail : ∀ q x, Stays (k q x) q.tree q.stack) :
    Stays (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_state first (fun ⟨q,x⟩ => tail q x) fun _ => own _ _

theorem then_fields {m : Result (Fields α γ δ)} {k : Fields α γ δ → Result β}
    (first : Stays m a s) (tail : ∀ r t x y u z, Stays (k (r,t,x,y,u,z)) t u) :
    Stays (Aeneas.Std.bind m k) a s :=
  then_state first (fun ⟨r,t,x,y,u,z⟩ => tail r t x y u z) fun _ => own _ _

theorem then_push {x : Action} {k : katlang_kernel.parser.Stack → Result β}
    (free : pending x = none) (tail : ∀ u, Stays (k u) a u) :
    Stays (Aeneas.Std.bind (katlang_kernel.parser.Stack.push s x) k) a s := by
  intro r call
  obtain ⟨u,step,rest⟩ := returned call
  exact own u s r ▸ (Quiet.push step free).trans (tail u r rest)

end

/-- One step through an extracted body. A result that carries neither the
tree nor the stack is unrestricted in the continuation. -/
scoped macro "stays_step" : tactic => `(tactic|
  first
  | ((with_reducible refine done ?_)
     first | exact Quiet.refl _ _ | exact Quiet.edit rfl rfl | apply_assumption)
  | with_reducible exact refused
  | ((with_reducible show pending _ = none); rfl)
  | with_reducible first
      | refine then_parser (first := ?_) (tail := fun _ => ?_)
      | refine then_fields (first := ?_) (tail := fun _ _ _ _ _ _ => ?_)
      | refine then_pair (first := ?_) (tail := fun _ _ => ?_)
      | refine then_head (first := ?_) (tail := fun _ _ => ?_)
      | refine then_tree ?_ fun _ => ?_
      | refine then_slot ?_ fun _ _ => ?_
      | refine then_front ?_ fun _ _ => ?_
      | refine then_push (free := ?_) (tail := fun _ => ?_)
      | refine then_drop fun _ _ => ?_
      | refine then_skip fun _ => ?_
  | (with_reducible intro)
  | split
  | simp only [Access.Placement.Pass.uncurryPair])

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedComparison
