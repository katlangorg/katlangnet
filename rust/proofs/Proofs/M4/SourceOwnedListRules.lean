import Proofs.M4.SourceOwnedListState

/-! These rules follow the bundles through an extracted body. The current
tree, the suspended jobs and the bundles in hand form one state. A call
either leaves the bundles in hand alone or states what it takes. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

variable {a b : raw.Tree} {s : katlang_kernel.parser.Stack} {hs ks js : List raw.Bundle}
  {xs : List Action} {i : raw.Body} {k : raw.Bundle} {p : Parser} {α β γ δ : Type} {P : β → Prop}

structure Held (a : raw.Tree) (s : katlang_kernel.parser.Stack) (hs : List raw.Bundle)
    (xs : List Action) : Prop where
  frames : Machine.Pending s xs
  owned : Owned a hs xs

theorem Held.edit (h : Held a s ks xs) (step : Edit a b) : Held b s ks xs :=
  ⟨h.frames,h.owned.edit step⟩

theorem Held.spend (h : Held a s (k :: ks) xs) : Held a s ks xs ∧ Spare a ks xs k :=
  ⟨⟨h.frames,h.owned.spend.1⟩,h.owned.spend.2⟩

/-! ## Results

An intermediate result may pair the parser with other data. -/

class State (β : Type) where
  tree : β → raw.Tree
  stack : β → katlang_kernel.parser.Stack

instance : State Parser := ⟨(·.tree),(·.stack)⟩
instance [State β] : State (α × β) := ⟨fun r => State.tree r.2,fun r => State.stack r.2⟩
instance (priority := low) [State α] : State (α × β) :=
  ⟨fun r => State.tree r.1,fun r => State.stack r.1⟩

/-- Loops return the fields of a parser side by side. -/
abbrev Fields (α β γ : Type) :=
  reader.Reader × raw.Tree × α × β × katlang_kernel.parser.Stack × γ

instance (priority := high) : State (Fields α β γ) := ⟨(·.2.1),(·.2.2.2.2.1)⟩

/-- Exactly the bundles `hs` are in hand after every return. -/
abbrev Leaves [State β] (hs : List raw.Bundle) (m : Result β) : Prop :=
  Returns (fun r => ∃ ys, Held (State.tree r) (State.stack r) hs ys) m

/-- The call takes no bundle and gives none away. -/
abbrev Stays [State β] (m : Result β) (a : raw.Tree) (s : katlang_kernel.parser.Stack) : Prop :=
  ∀ ⦃hs xs⦄, Held a s hs xs → Leaves hs m

/-! ## Calls -/

theorem done {r : β} (h : P r) : Returns P (.ok r) := by
  intro _ call
  cases Result.ok_injective call
  exact h

theorem refused {e} : Returns P (.fail e) := by
  intro _ call
  simp at call

theorem then_known {Q : α → Prop} {m : Result α} {f : α → Result β} (first : Returns Q m)
    (tail : ∀ x, Q x → Returns P (f x)) : Returns P (Aeneas.Std.bind m f) := by
  intro r call
  obtain ⟨x,step,rest⟩ := returned call
  exact tail x (first x step) r rest

theorem then_skip {m : Result α} {f : α → Result β} (tail : ∀ x, Returns P (f x)) :
    Returns P (Aeneas.Std.bind m f) :=
  then_known (Q := fun _ => True) (fun _ _ => trivial) fun x _ => tail x

theorem then_drop {m : Result (α × γ)} {f : α → γ → Result β}
    (tail : ∀ x y, Returns P (f x y)) : Returns P (Aeneas.Std.bind m (Aeneas.Std.uncurry f)) :=
  then_skip fun ⟨x,y⟩ => tail x y

theorem then_scope {f : raw.Scope → Result β}
    (tail : ∀ s, Outputs a i s.output → Returns P (f s)) :
    Returns P (Aeneas.Std.bind (raw.Tree.scope a i) f) :=
  then_known (fun s read => ⟨s,ParserRoom.Blocks.read_body read,rfl⟩) tail

theorem then_tree {m : Result raw.Tree} {f : raw.Tree → Result β} (h : Held a s ks xs)
    (first : Returns (Edit a) m) (tail : ∀ t, Held t s ks xs → Returns P (f t)) :
    Returns P (Aeneas.Std.bind m f) :=
  then_known first fun t step => tail t (h.edit step)

theorem then_slot {m : Result (α × raw.Tree)} {f : α → raw.Tree → Result β}
    (h : Held a s ks xs) (first : Returns (fun r => Edit a r.2) m)
    (tail : ∀ x t, Held t s ks xs → Returns P (f x t)) :
    Returns P (Aeneas.Std.bind m (Aeneas.Std.uncurry f)) :=
  then_known first fun ⟨x,t⟩ step => tail x t (h.edit step)

theorem then_front {m : Result (raw.Tree × α)} {f : raw.Tree → α → Result β}
    (h : Held a s ks xs) (first : Returns (fun r => Edit a r.1) m)
    (tail : ∀ t x, Held t s ks xs → Returns P (f t x)) :
    Returns P (Aeneas.Std.bind m (Aeneas.Std.uncurry f)) :=
  then_known first fun ⟨t,x⟩ step => tail t x (h.edit step)

theorem then_bundle {f : raw.Bundle → raw.Tree → Result β} (h : Held a s ks xs)
    (tail : ∀ k t, Held t s (k :: ks) xs → Returns P (f k t)) :
    Returns P (Aeneas.Std.bind (raw.Tree.bundle a) (Aeneas.Std.uncurry f)) :=
  then_known (Q := fun r => Held r.2 s (r.1 :: ks) xs)
    (fun _ step => ⟨h.frames,h.owned.bundle step⟩) fun ⟨k,t⟩ next => tail k t next

theorem then_body {block} {f : raw.Body → raw.Tree → Result β} (h : Held a s (k :: ks) xs)
    (tail : ∀ i t, Held t s ks xs → Fresh t xs i → Returns P (f i t)) :
    Returns P (Aeneas.Std.bind (raw.Tree.body a k block) (Aeneas.Std.uncurry f)) :=
  then_known (Q := fun r => Held r.2 s ks xs ∧ Fresh r.2 xs r.1)
    (fun _ step => ⟨⟨h.frames,(h.owned.body step).1⟩,(h.owned.body step).2⟩)
    fun ⟨i,t⟩ next => tail i t next.1 next.2

/-! ## Handlers

A handler may schedule jobs. Only the bundles in hand are known after it. -/

/-- The bundles in hand before a call are also the ones after it. -/
theorem keep [State β] {m : Result β} (_ : Held a s ks xs) (first : Leaves ks m) :
    Leaves ks m := first

theorem then_parser {m : Result Parser} {f : Parser → Result β} (first : Leaves ks m)
    (tail : ∀ q ys, Held q.tree q.stack ks ys → Returns P (f q)) :
    Returns P (Aeneas.Std.bind m f) :=
  then_known first fun q ⟨ys,next⟩ => tail q ys next

theorem then_pair {m : Result (α × Parser)} {f : α → Parser → Result β} (first : Leaves ks m)
    (tail : ∀ x q ys, Held q.tree q.stack ks ys → Returns P (f x q)) :
    Returns P (Aeneas.Std.bind m (Aeneas.Std.uncurry f)) :=
  then_known first fun ⟨x,q⟩ ⟨ys,next⟩ => tail x q ys next

theorem then_head {m : Result (Parser × α)} {f : Parser → α → Result β} (first : Leaves ks m)
    (tail : ∀ q x ys, Held q.tree q.stack ks ys → Returns P (f q x)) :
    Returns P (Aeneas.Std.bind m (Aeneas.Std.uncurry f)) :=
  then_known first fun ⟨q,x⟩ ⟨ys,next⟩ => tail q x ys next

theorem then_fields {m : Result (Fields α γ δ)} {f : Fields α γ δ → Result β}
    (first : Leaves ks m)
    (tail : ∀ r t x y u z ys, Held t u ks ys → Returns P (f (r,t,x,y,u,z))) :
    Returns P (Aeneas.Std.bind m f) :=
  then_known first fun ⟨r,t,x,y,u,z⟩ ⟨ys,next⟩ => tail r t x y u z ys next

/-! ## Scheduling

The side conditions name the bundle that a job takes over, exclude the
closing job of a body, and check the job below. A new body has a rule of
its own. -/

theorem push {x : Action} (h : Held a s ks xs) (take : ks = (buffer x).toList ++ js)
    (plain : encloses x = none) (rests : Rests a x xs) :
    Returns (fun u => Held a u js (x :: xs)) (katlang_kernel.parser.Stack.push s x) := by
  subst take
  exact fun _ call => ⟨ParserRoom.Targets.pushed h.frames call,h.owned.schedule plain rests⟩

theorem expr {x} (h : Held p.tree p.stack ks xs) (take : ks = (buffer (.Expr x)).toList ++ js)
    (plain : encloses (.Expr x) = none) (rests : Rests p.tree (.Expr x) xs) :
    Returns (fun q => Held q.tree q.stack js (.Expr x :: xs)) (Parser.expression p x) := by
  unfold Parser.expression
  exact then_known (push h take plain rests) fun _ next => done next

theorem plan {x} (h : Held p.tree p.stack ks xs) (take : ks = (buffer (.Body x)).toList ++ js)
    (rests : Rests p.tree (.Body x) xs) :
    Returns (fun q => Held q.tree q.stack js (.Body x :: xs)) (Parser.body p x) := by
  unfold Parser.body
  exact then_known (push h take rfl rests) fun _ next => done next

/-- The closing job of a new body goes below everything written in it. -/
theorem enclose {what pos} (h : Held p.tree p.stack ks xs) (new : Fresh p.tree xs i) :
    Returns (fun q => Held q.tree q.stack ks (.Expr (.Body what i pos) :: xs))
      (Parser.expression p (.Body what i pos)) := by
  unfold Parser.expression
  refine then_known (Q := fun u => Held p.tree u ks (.Expr (.Body what i pos) :: xs)) ?_
    fun _ next => done next
  exact fun _ call => ⟨ParserRoom.Targets.pushed h.frames call,h.owned.enclose new⟩

/-- The last call of a handler says exactly which jobs are left. -/
theorem last {m : Result Parser} {f : Parser → List Action}
    (call : Returns (fun q => Held q.tree q.stack hs (f q)) m) : Leaves hs m :=
  fun q run => ⟨_,call q run⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.SourceOwnedList
