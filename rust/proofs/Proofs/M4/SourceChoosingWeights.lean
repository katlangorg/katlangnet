import Proofs.M4.SourceChoosingLists
import Proofs.M4.PatternDepth

/-! How long the walk of a list is while other lists still grow. A composition
fills a few open lists. Nothing refers to them before they are closed, so
every other list keeps its walk. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceScheduledSettlement

/-- Both patterns lead to the same list, hold the same word and have the same
source place. -/
def Twin (p q : graph.Pattern) : Prop :=
  Patterns.child p = Patterns.child q ∧ spelled p = spelled q ∧ p.written = q.written

/-- `k` still has every list of `g` outside `o`. -/
def Keeps (g k : graph.Graph) (o : Nat → Prop) : Prop :=
  ∀ i v, ¬o i → g.patterns.val[i]? = some v → k.patterns.val[i]? = some v

/-- The walk of `ps` has `n` patterns, whatever happens to the lists in `o`. -/
def Sure (g : graph.Graph) (o : Nat → Prop) (ps : List graph.Pattern) (n : Nat) : Prop :=
  ∀ k, Keeps g k o → ∃ xs, Patterns.Expansion k ps xs ∧ xs.length = n

variable {g h k : graph.Graph} {o u : Nat → Prop} {ps qs : List graph.Pattern} {m n M N : Nat}
  {p q : graph.Pattern} {c : graph.Patterns} {v : alloc.vec.Vec graph.Pattern}

theorem Keeps.refl (g : graph.Graph) (o : Nat → Prop) : Keeps g g o := fun _ _ _ read => read

theorem Keeps.trans (a : Keeps g h o) (b : Keeps h k o) : Keeps g k o :=
  fun i v out read => b i v out (a i v out read)

theorem Keeps.wider (a : Keeps g h o) (sub : ∀ i, o i → u i) : Keeps g h u :=
  fun i v out read => a i v (fun x => out (sub i x)) read

theorem Adds.keeps (a : Adds g h) (o : Nat → Prop) : Keeps g h o := fun _ _ _ read => a.kept read

/-- A walk only reads the lists that it meets. -/
theorem along (keep : ∀ (i : Nat) v, g.patterns.val[i]? = some v → k.patterns.val[i]? = some v)
    {xs : List graph.Pattern} (e : Patterns.Expansion g ps xs) : Patterns.Expansion k ps xs := by
  induction e with
  | empty => exact .empty
  | node here _ _ below rest =>
    refine .node ?_ below rest
    unfold Patterns.Contents at here ⊢
    split at here
    · exact here
    · obtain ⟨v,read,eq⟩ := here
      exact ⟨v,keep _ _ read,eq⟩

theorem Sure.nil : Sure g o [] 0 := fun _ _ => ⟨[],.empty,rfl⟩

private theorem joined_walk {k : graph.Graph} {ps qs xs ys : List graph.Pattern}
    (a : Patterns.Expansion k ps xs) (b : Patterns.Expansion k qs ys) :
    Patterns.Expansion k (ps ++ qs) (xs ++ ys) := by
  induction a with
  | empty => exact b
  | node here down _ _ rest =>
    have := Patterns.Expansion.node here down rest
    simpa using this

theorem Sure.append (a : Sure g o ps m) (b : Sure g o qs n) : Sure g o (ps ++ qs) (m + n) := by
  intro k keep
  obtain ⟨xs,one,eq⟩ := a k keep
  obtain ⟨ys,two,same⟩ := b k keep
  exact ⟨xs ++ ys,joined_walk one two,by simp [eq,same]⟩

/-- A pattern without a list below it. -/
theorem Sure.leaf (h : Patterns.child p = none) : Sure g o [p] 1 := by
  intro k _
  have here : Patterns.Contents k (Patterns.child p) [] := by rw [h]; rfl
  exact ⟨p :: ([] ++ []),.node here .empty .empty,rfl⟩

/-- A pattern over a closed list. -/
theorem Sure.group (h : Patterns.child p = some c) (out : ¬o c.val)
    (read : g.patterns.val[c.val]? = some v) (below : Sure g o v.val n) : Sure g o [p] (n + 1) := by
  intro k keep
  obtain ⟨xs,walk,eq⟩ := below k keep
  refine ⟨p :: (xs ++ []),.node ?_ walk .empty,by simp [eq]⟩
  rw [h]
  exact ⟨v,keep _ _ out read,rfl⟩

/-- A walk that is sure while more lists are open stays sure when some close. -/
theorem Sure.close (a : Sure g u ps n) (sub : ∀ i, o i → u i) : Sure g o ps n :=
  fun k keep => a k (keep.wider sub)

theorem Sure.step (a : Sure g o ps n) (keep : Keeps g h o) : Sure h o ps n :=
  fun k later => a k (keep.trans later)

theorem Sure.here (a : Sure g o ps n) : ∃ xs, Patterns.Expansion g ps xs ∧ xs.length = n :=
  a g (.refl g o)

theorem Sure.unique (a : Sure g o ps m) (b : Sure g u ps n) : m = n := by
  obtain ⟨xs,one,rfl⟩ := a.here
  obtain ⟨ys,two,rfl⟩ := b.here
  rw [Patterns.Expansion.unique one two]

private theorem walk_long {xs : List graph.Pattern} (e : Patterns.Expansion g ps xs) :
    ps.length ≤ xs.length := by
  induction e with
  | empty => exact le_rfl
  | node _ _ _ _ rest => simp only [List.length_cons,List.length_append]; omega

theorem Sure.long (a : Sure g o ps n) : ps.length ≤ n := by
  obtain ⟨xs,walk,rfl⟩ := a.here
  exact walk_long walk

private theorem twin_walk {k : graph.Graph} {ps qs : List graph.Pattern} (t : List.Forall₂ Twin ps qs) :
    ∀ xs, Patterns.Expansion k ps xs → ∃ ys, Patterns.Expansion k qs ys ∧ ys.length = xs.length := by
  induction t with
  | nil => intro xs e; cases e; exact ⟨[],.empty,rfl⟩
  | cons same _ ih =>
    intro xs e
    cases e with
    | node here down across =>
      obtain ⟨ys,walk,eq⟩ := ih _ across
      exact ⟨_,.node (same.1 ▸ here) down walk,by simp [eq]⟩

/-- The walk depends on the lists below the patterns only. -/
theorem Sure.twin (a : Sure g o ps n) (t : List.Forall₂ Twin ps qs) : Sure g o qs n := by
  intro k keep
  obtain ⟨xs,walk,eq⟩ := a k keep
  obtain ⟨ys,other,same⟩ := twin_walk t xs walk
  exact ⟨ys,other,same.trans eq⟩

/-- The lists of a finite shelf stay sure while only later lists are open. -/
theorem Shelf.sure (s : Shelf g M N) (keep : Keeps g h fun _ => False) (late : ∀ i, o i → g.patterns.val.length ≤ i)
    {i : Nat} (read : g.patterns.val[i]? = some v) : ∃ n, n ≤ M ∧ Sure h o v.val n := by
  obtain ⟨xs,walk,few⟩ := s.finite v (List.mem_of_getElem? read)
  refine ⟨xs.length,few,fun k later => ⟨xs,along ?_ walk,rfl⟩⟩
  intro i v read
  have low := (List.getElem?_eq_some_iff.mp read).1
  exact later i v (fun x => by have := late i x; omega) (keep i v (by simp) read)

theorem Twin.refl (p : graph.Pattern) : Twin p p := ⟨rfl,rfl,rfl⟩

theorem Listed.twin {ns : List Nat} (a : Listed ns ps) (t : List.Forall₂ Twin ps qs) : Listed ns qs := by
  induction t with
  | nil => exact a
  | cons same _ ih =>
    intro r mem
    rcases List.mem_cons.mp mem with rfl | old
    · have first := a _ List.mem_cons_self
      exact ⟨fun x eq => first.1 x (same.2.1.trans eq),same.2.2 ▸ first.2⟩
    · exact ih (fun s hit => a s (List.mem_cons_of_mem _ hit)) r old

theorem Listed.append {ns : List Nat} (a : Listed ns ps) (b : Listed ns qs) : Listed ns (ps ++ qs) := by
  intro r mem
  rcases List.mem_append.mp mem with x | x
  · exact a r x
  · exact b r x

end RustM4.Configured.SourceChoosing
