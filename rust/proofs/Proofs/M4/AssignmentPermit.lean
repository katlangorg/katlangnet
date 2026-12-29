import Proofs.M4.AssignmentFlow

/-! A callback is free to append a general pattern to its destination.
Nested lists get a fresh destination and save the old one until close. -/

namespace RustM4.ParserRoom.Targets.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

instance {α : Type} : View (Parser × α) := ⟨fun _ p => p.1.tree,fun _ p => p.1.stack⟩

def Active (a : raw.Tree) (s : Stack) (i : Usize) :=
  ∃ xs, Machine.Pending s xs ∧ Guarded a xs ∧ Writable a xs i.val

variable {a b : raw.Tree} {s u : Stack} {i j : Usize} {α β : Type}

theorem Active.keep (h : Active a s i) (f : Keeps a b) : Active b s i := by
  obtain ⟨xs,prior,ok,free⟩ := h
  exact ⟨xs,prior,ok.keep f,free.keep f⟩

theorem Active.exit (h : Active a s i) (step : Stack.push s .Exit = .ok u) :
    Active a u i := by
  obtain ⟨xs,prior,ok,free⟩ := h
  exact ⟨_,pushed prior step,(Guarded.idle rfl rfl).mpr ok,free⟩

theorem Active.done {p : Parser} (h : Active p.tree p.stack i) : Protected p := by
  obtain ⟨xs,prior,ok,_⟩ := h
  exact ⟨xs,prior,ok⟩

theorem Active.nested {r : Parser} {start errors} (h : Active a s i)
    (fresh : raw.Tree.parameters a = .ok (j,b))
    (p : Parser) (tree : p.tree = b) (stack : p.stack = s)
    (step : patterns.Parser.schedule_pattern p (.Close i j start errors) = .ok r) :
    Active r.tree r.stack j := by
  obtain ⟨frame,addr,names⟩ := parameters fresh
  obtain ⟨xs,prior,ok,free⟩ := h
  rw [patterns.Parser.schedule_pattern] at step
  obtain ⟨v,push,step⟩ := returned step
  cases Result.ok_injective step
  rw [stack] at push
  have unused := ok.fresh _ addr.ge
  have next : Writable b xs j.val := ⟨names.bound,by simpa only [reserved,frame.written] using unused⟩
  refine ⟨_,pushed prior push,?_,?_⟩
  · rw [Guarded.pattern]
    rw [←tree] at frame
    exact ⟨ok.keep frame,free.keep frame⟩
  rw [←tree] at next
  exact next

abbrev Edits (a : raw.Tree) (s : Stack) (i : Usize) {α : Type} [View α] (m : Result α) :=
  Returns (fun p => Active a s i → Active (View.tree a p) (View.stack s p) i) m

theorem editNext [View α] [View β] {m : Result α} {k : α → Result β}
    (first : Edits a s i m) (tail : ∀ u, Edits (View.tree a u) (View.stack s u) i (k u))
    (endTree : ∀ (u : α) (v : β), View.tree (View.tree a u) v = View.tree a v)
    (endStack : ∀ (u : α) (v : β), View.stack (View.stack s u) v = View.stack s v) :
    Edits a s i (Aeneas.Std.bind m k) := by
  intro v get h
  obtain ⟨u,call,step⟩ := returned get
  have next := tail u v step (first u call h)
  rwa [endTree,endStack] at next

theorem ignoreEdit [View β] {m : Result α} {k : α → Result β}
    (tail : ∀ u, Edits a s i (k u)) : Edits a s i (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,_,step⟩ := returned get
  exact tail u v step

theorem finishEdit [View α] (p : α) (keep : View.tree a p = a) (same : View.stack s p = s) :
    Edits a s i (.ok p) := by
  intro y get h
  cases Result.ok_injective get
  rwa [keep,same]

theorem appendPattern (a s i x) : Edits a s i (raw.Tree.push_pattern a i x) := by
  rintro _ get ⟨xs,prior,ok,free⟩
  exact ⟨xs,prior,ok.push free get⟩

theorem rebindPattern (a s i pos x) : Edits a s i (raw.Tree.rebind a i pos x) :=
  fun _ get h => h.keep (rebind get)

theorem schedule (p : Parser) (task : patterns.Task) (addr : destination task = i) :
    Edits p.tree p.stack i (patterns.Parser.schedule_pattern p task) := by
  rintro _ get ⟨xs,prior,ok,free⟩
  rw [patterns.Parser.schedule_pattern] at get
  obtain ⟨_,push,get⟩ := returned get
  cases Result.ok_injective get
  exact ⟨_,pushed prior push,Guarded.pattern.mpr ⟨ok,by rw [addr];exact free⟩,free⟩

scoped macro "edit_step" : tactic => `(tactic|
  first
  | (apply Pass.finishEdit <;> rfl)
  | apply Pass.appendPattern
  | apply Pass.rebindPattern
  | (apply Pass.schedule; rfl)
  | (apply Pass.editNext <;> [skip; port_arg; (intros; rfl); (intros; rfl)])
  | (apply Pass.ignoreEdit; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

end RustM4.ParserRoom.Targets.Pass
