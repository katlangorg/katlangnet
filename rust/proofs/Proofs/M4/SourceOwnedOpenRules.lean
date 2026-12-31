import Proofs.M4.SourceOwnedComparisonFrame
import Proofs.M4.SourceOwnedOpenState

/-! These rules follow the lists in hand through an extracted body. Most
calls keep them all. A new list is in hand until a scope or a frame takes
it over, an expression refers to it or the parser gives it up. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedOpen

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open SourceOwnedComparison (State Fields)

variable {a b c : raw.Tree} {s u v : katlang_kernel.parser.Stack} {α β γ δ : Type} {x : Action}
  {i : raw.Bundle} {ds : List raw.Body} {gs ks ls : List raw.Bundle}

/-- The lists `ks` are used up. Any other list in hand stays there. -/
def Moves (ds : List raw.Body) (gs ks : List raw.Bundle) (a : raw.Tree)
    (s : katlang_kernel.parser.Stack) (b : raw.Tree) (u : katlang_kernel.parser.Stack) : Prop :=
  ∀ js, Held ds gs a s (ks ++ js) → Held ds gs b u js

theorem Moves.edit (nodes : b.nodes = a.nodes) (opens : openLists b = openLists a)
    (outputs : outputLists b = outputLists a)
    (size : a.bundles.val.length ≤ b.bundles.val.length) : Moves ds gs ks a s b s :=
  fun js h => h.tree fun hs own =>
    (List.append_assoc ks js hs ▸ own).rest.edit nodes opens outputs size

theorem Moves.trans (f : Moves ds gs ls a s b u) (g : Moves ds gs ks b u c v) :
    Moves ds gs (ls ++ ks) a s c v :=
  fun js h => g js (f (ks ++ js) (List.append_assoc ls ks js ▸ h))

/-- The frame continues or writes to one of the scopes. -/
def Fits (ds : List raw.Body) (x : Action) : Prop := ∀ d, scope x = some d → d ∈ ds

/-- The next expression can take the list, if there is one. -/
def Fine (gs : List raw.Bundle) (o : Option raw.Bundle) : Prop := ∀ i, o = some i → i ∈ gs

/-- The call precedes the starting tree and stack, so unification fixes the parser first. -/
abbrev Stays [State β] (ds : List raw.Body) (gs ks : List raw.Bundle) (m : Result β)
    (a : raw.Tree) (s : katlang_kernel.parser.Stack) :=
  Returns (fun r => Moves ds gs ks a s (State.tree r) (State.stack s r)) m

section
variable [State β]

theorem done {r : β} (h : Moves ds gs ks a s (State.tree r) (State.stack s r)) :
    Stays ds gs ks (.ok r) a s := by
  intro _ call
  cases Result.ok_injective call
  exact h

theorem refused {e} : Stays ds gs ks (.fail e : Result β) a s := by
  intro _ call
  simp at call

theorem then_skip {m : Result α} {k : α → Result β} (tail : ∀ x, Stays ds gs ks (k x) a s) :
    Stays ds gs ks (Aeneas.Std.bind m k) a s := by
  intro r call
  obtain ⟨x,_,rest⟩ := returned call
  exact tail x r rest

theorem then_drop {m : Result (α × γ)} {k : α → γ → Result β}
    (tail : ∀ x y, Stays ds gs ks (k x y) a s) :
    Stays ds gs ks (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_skip fun ⟨x,y⟩ => tail x y

/-! ## Lists in hand -/

theorem then_bundle {k : raw.Bundle → raw.Tree → Result β}
    (tail : ∀ i t, Stays ds gs (i :: ks) (k i t) t s) :
    Stays ds gs ks (Aeneas.Std.bind (raw.Tree.bundle a) (Aeneas.Std.uncurry k)) a s := by
  intro r call js h
  obtain ⟨⟨i,t⟩,step,rest⟩ := returned call
  exact tail i t r rest js (h.tree fun _ own => own.bundle step)

theorem then_body {block} {k : raw.Body → raw.Tree → Result β}
    (tail : ∀ d t, Stays ds gs ks (k d t) t s) :
    Stays ds gs (i :: ks)
      (Aeneas.Std.bind (raw.Tree.body a i block) (Aeneas.Std.uncurry k)) a s := by
  intro r call js h
  obtain ⟨⟨d,t⟩,step,rest⟩ := returned call
  exact tail d t r rest js (h.tree fun _ own => own.body step)

/-- The parser gives up a list, so an expression may refer to it. -/
theorem loose {m : Result β} (tail : Stays ds (i :: gs) ks m a s) :
    Stays ds gs (i :: ks) m a s := by
  intro r call js ⟨xs,stack,own,rest⟩
  obtain ⟨ys,next,kept,rest⟩ := tail r call js ⟨xs,stack,own.spend,rest⟩
  exact ⟨ys,next,kept.less,rest⟩

/-- An expression may refer to the rows of a scope that is read. -/
theorem then_scope {id} {k : raw.Scope → Result β}
    (tail : ∀ v, Stays ds (v.output :: gs) ks (k v) a s) :
    Stays ds gs ks (Aeneas.Std.bind (raw.Tree.scope a id) k) a s := by
  intro r call js ⟨xs,stack,own,rest⟩
  obtain ⟨v,read,call⟩ := returned call
  have mem := List.mem_of_getElem? (ParserRoom.Blocks.read_body read)
  obtain ⟨ys,next,kept,rest⟩ := tail v r call js ⟨xs,stack,own.output mem,rest⟩
  exact ⟨ys,next,kept.less,rest⟩

/-! ## Results that carry the tree or the parser -/

private theorem then_state [State α] {m : Result α} {k : α → Result β}
    (first : Stays ds gs ls m a s)
    (tail : ∀ x, Stays ds gs ks (k x) (State.tree x) (State.stack s x))
    (own : ∀ (x : α) (r : β), State.stack (State.stack s x) r = State.stack s r) :
    Stays ds gs (ls ++ ks) (Aeneas.Std.bind m k) a s := by
  intro r call
  obtain ⟨x,step,rest⟩ := returned call
  exact own x r ▸ (first x step).trans (tail x r rest)

theorem then_tree {m : Result raw.Tree} {k : raw.Tree → Result β} (first : Stays ds gs [] m a s)
    (tail : ∀ t, Stays ds gs ks (k t) t s) : Stays ds gs ks (Aeneas.Std.bind m k) a s :=
  then_state first tail fun _ _ => rfl

theorem then_slot {m : Result (α × raw.Tree)} {k : α → raw.Tree → Result β}
    (first : Stays ds gs [] m a s) (tail : ∀ x t, Stays ds gs ks (k x t) t s) :
    Stays ds gs ks (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_state first (fun ⟨x,t⟩ => tail x t) fun _ _ => rfl

theorem then_front {m : Result (raw.Tree × α)} {k : raw.Tree → α → Result β}
    (first : Stays ds gs [] m a s) (tail : ∀ t x, Stays ds gs ks (k t x) t s) :
    Stays ds gs ks (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_state first (fun ⟨t,x⟩ => tail t x) fun _ _ => rfl

/- The remaining rules can move the stack, so the final result has to carry its own. -/
variable (own : ∀ s u (r : β), State.stack s r = State.stack u r := by
  with_unfolding_all exact fun _ _ _ => rfl)
include own

theorem then_parser {m : Result Parser} {k : Parser → Result β} (first : Stays ds gs [] m a s)
    (tail : ∀ q, Stays ds gs ks (k q) q.tree q.stack) :
    Stays ds gs ks (Aeneas.Std.bind m k) a s :=
  then_state first tail fun _ => own _ _

theorem then_pair {m : Result (α × Parser)} {k : α → Parser → Result β}
    (first : Stays ds gs [] m a s) (tail : ∀ x q, Stays ds gs ks (k x q) q.tree q.stack) :
    Stays ds gs ks (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_state first (fun ⟨x,q⟩ => tail x q) fun _ => own _ _

theorem then_head {m : Result (Parser × α)} {k : Parser → α → Result β}
    (first : Stays ds gs [] m a s) (tail : ∀ q x, Stays ds gs ks (k q x) q.tree q.stack) :
    Stays ds gs ks (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_state first (fun ⟨q,x⟩ => tail q x) fun _ => own _ _

theorem then_fields {m : Result (Fields α γ δ)} {k : Fields α γ δ → Result β}
    (first : Stays ds gs [] m a s) (tail : ∀ r t x y u z, Stays ds gs ks (k (r,t,x,y,u,z)) t u) :
    Stays ds gs ks (Aeneas.Std.bind m k) a s :=
  then_state first (fun ⟨r,t,x,y,u,z⟩ => tail r t x y u z) fun _ => own _ _

/-- The first call uses up the newest list in hand. -/
theorem then_spent {m : Result Parser} {k : Parser → Result β} (first : Stays ds gs [i] m a s)
    (tail : ∀ q, Stays ds gs ks (k q) q.tree q.stack) :
    Stays ds gs (i :: ks) (Aeneas.Std.bind m k) a s :=
  then_state first tail fun _ => own _ _

theorem then_spent_pair {m : Result (α × Parser)} {k : α → Parser → Result β}
    (first : Stays ds gs [i] m a s) (tail : ∀ x q, Stays ds gs ks (k x q) q.tree q.stack) :
    Stays ds gs (i :: ks) (Aeneas.Std.bind m (Aeneas.Std.uncurry k)) a s :=
  then_state first (fun ⟨x,q⟩ => tail x q) fun _ => own _ _

theorem then_push {k : katlang_kernel.parser.Stack → Result β} (free : buffer x = none)
    (fits : Fits ds x) (tail : ∀ u, Stays ds gs ks (k u) a u) :
    Stays ds gs ks (Aeneas.Std.bind (katlang_kernel.parser.Stack.push s x) k) a s := by
  intro r call
  obtain ⟨u,step,rest⟩ := returned call
  exact own u s r ▸ Moves.trans (ls := [])
    (fun js h => h.push (js := []) step (by rw [free]; rfl) fits) (tail u r rest)

end

/-- One step through an extracted body. A result that carries neither the
tree nor the stack is unrestricted in the continuation. A list is given up
only when no other rule applies. -/
scoped macro "owned_step" : tactic => `(tactic|
  first
  | ((with_reducible refine done ?_)
     first | exact Moves.edit rfl rfl rfl le_rfl | apply_assumption)
  | with_reducible exact refused
  | ((with_reducible show buffer _ = none); rfl)
  | ((with_reducible show Fits _ _)
     (intro _ e; cases e) <;> first | assumption | exact List.mem_cons_self)
  | ((with_reducible show Fine _ _)
     first | assumption | ((intro _ e; cases e) <;> exact List.mem_cons_self))
  | with_reducible first
      | refine then_bundle fun _ _ => ?_
      | refine then_body fun _ _ => ?_
      | refine then_parser (first := ?_) (tail := fun _ => ?_)
      | refine then_fields (first := ?_) (tail := fun _ _ _ _ _ _ => ?_)
      | refine then_pair (first := ?_) (tail := fun _ _ => ?_)
      | refine then_head (first := ?_) (tail := fun _ _ => ?_)
      | refine then_tree ?_ fun _ => ?_
      | refine then_slot ?_ fun _ _ => ?_
      | refine then_front ?_ fun _ _ => ?_
      | refine then_push (free := ?_) (fits := ?_) (tail := fun _ => ?_)
      | refine then_drop fun _ _ => ?_
      | refine then_skip fun _ => ?_
  | (with_reducible intro)
  | split
  | simp only [Access.Placement.Pass.uncurryPair]
  | with_reducible refine loose ?_)

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedOpen
