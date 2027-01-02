import Proofs.M4.SourceReplayingMarks

/-! The tables of completed lists, and the one shared list with given entries.
A list is stored under its key once. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g h : graph.Graph} {M N H K n m : Nat} {l p : graph.Patterns} {v w : alloc.vec.Vec graph.Pattern}
  {f : signature.lists.Form} {x : signature.lists.Lists} {S : catalog.Key → Prop}

/-- A table with at most `n` entries. `Q` relates each list to its entry. -/
structure Tabled {α : Type} (t : scope.Index α) (Q : Usize → α → Prop) (n : Nat) : Prop where
  table : Aligned t
  few : t.entries.val.length ≤ n
  all : ∀ a x, Entry t a 0#usize x → Q a x

section Table
variable {α : Type} {t : scope.Index α} {P Q : Usize → α → Prop}

theorem Tabled.mono (h : Tabled t P n) (sub : ∀ a x, P a x → Q a x) (less : n ≤ m) : Tabled t Q m :=
  ⟨h.table,h.few.trans less,fun a x e => sub a x (h.all a x e)⟩

theorem Tabled.found (h : Tabled t Q n) (a : Usize) :
    scope.Index.get t a 0#usize ⦃ o => ∀ x, o = some x → Q a x ⦄ := by
  obtain ⟨o,run,exact'⟩ := Ownership.indexed h.table a 0#usize
  exact returns run fun x eq => h.all a x ((exact' x).mp eq)

theorem Tabled.noted (h : Tabled t Q n) (a : Usize) {x : α} (good : Q a x) (room : n < Usize.max) :
    scope.Index.insert t a 0#usize x ⦃ _b u => Tabled u Q (n+1) ⦄ := by
  have few := h.few
  obtain ⟨fresh,u,run,ok,_,after⟩ := Ownership.insert h.table a 0#usize x (by omega)
  refine returns run ?_
  cases fresh
  · simp only [Bool.false_eq_true,ite_false] at after
    exact ⟨ok,by rw [after]; omega,fun b y e => h.all b y (by rw [after] at e; exact e)⟩
  · simp only [ite_true] at after
    refine ⟨ok,by rw [after.1]; simp; omega,fun b y e => ?_⟩
    rcases (after.2 b 0#usize y).mp e with old | ⟨rfl,_,rfl⟩
    · exact h.all b y old
    · exact good

end Table

/-- A stored list. Its groups add at most the words and the stored lists. Its
own entries count, and never more than `H` of them. -/
structure Joint (g : graph.Graph) (N H : Nat) (l : graph.Patterns) : Prop where
  here : l.val < g.patterns.val.length
  walk : ∀ v xs, g.patterns.val[l.val]? = some v → Patterns.Expansion g v.val xs →
    xs.length ≤ v.val.length + N + g.patterns.val.length ∧ xs.length ≤ H + N + g.patterns.val.length

theorem Joint.mono (j : Joint g N H l) (le : H ≤ K) : Joint g N K l :=
  ⟨j.here,fun v xs r e => ⟨(j.walk v xs r e).1,(j.walk v xs r e).2.trans (by omega)⟩⟩

theorem Joint.adds (j : Joint g N H l) (shelf : Shelf g M N) (a : Adds g h) : Joint h N H l := by
  refine ⟨lt_of_lt_of_le j.here a.count,fun v xs read e => ?_⟩
  obtain ⟨u,old⟩ : ∃ u, g.patterns.val[l.val]? = some u := ⟨_,List.getElem?_eq_getElem j.here⟩
  cases Option.some.inj ((a.kept old).symm.trans read)
  have := j.walk _ xs old (a.same shelf old e)
  have := a.count
  omega

/-- A list that opens the same groups is bounded alike. -/
theorem Joint.alike (j : Joint g N H l) (shelf : Shelf g M N) (read : g.patterns.val[l.val]? = some v)
    (other : g.patterns.val[p.val]? = some w) (same : Alike v.val w.val) : Joint g N H p := by
  refine ⟨(List.getElem?_eq_some_iff.mp other).1,fun u ys hit e => ?_⟩
  cases Option.some.inj (other.symm.trans hit)
  obtain ⟨xs,walk,_⟩ := shelf.finite v (List.mem_of_getElem? read)
  have := j.walk v xs read walk
  rw [← same.walk walk e,← same.size]
  exact this

/-- A list and its shared part are bounded, and the head of the list holds names only. -/
structure Headed (g : graph.Graph) (N H : Nat) (l : graph.Patterns) (f : signature.lists.Form) : Prop where
  joint : Joint g N H l
  shared : Joint g N H f.shared
  head : f.head.val ≤ H
  bare : ∀ v, g.patterns.val[l.val]? = some v → Bare (v.val.take f.head.val)

theorem Headed.mono (e : Headed g N H l f) (le : H ≤ K) : Headed g N K l f :=
  ⟨e.joint.mono le,e.shared.mono le,e.head.trans le,e.bare⟩

theorem Headed.adds (e : Headed g N H l f) (shelf : Shelf g M N) (a : Adds g h) : Headed h N H l f := by
  refine ⟨e.joint.adds shelf a,e.shared.adds shelf a,e.head,fun v read => ?_⟩
  obtain ⟨u,old⟩ : ∃ u, g.patterns.val[l.val]? = some u := ⟨_,List.getElem?_eq_getElem e.joint.here⟩
  cases Option.some.inj ((a.kept old).symm.trans read)
  exact e.bare _ old

/-- A list that is its own shared part. -/
theorem Joint.whole (j : Joint g N H l) {z : Usize} (zero : z.val = 0) : Headed g N H l ⟨z,l⟩ :=
  ⟨j,j,by rw [zero]; exact Nat.zero_le _,fun v _ => by
    rw [zero]; intro p no; exact absurd no List.not_mem_nil⟩

/-- The tables of an operation, with at most `n` entries each. -/
structure Listing (g : graph.Graph) (N H : Nat) (S : catalog.Key → Prop) (x : signature.lists.Lists) (n : Nat) : Prop where
  forms : Tabled x.forms (Headed g N H) n
  contents : Filled x.contents (fun k l => ∃ v, g.patterns.val[l.val]? = some v ∧ Coded v.val k.symbols.val) n
  merged : Filled x.merged (fun _ o => ∀ l, o = some l → Joint g N H l) n
  parts : Filled x.parts (fun _ o => ∀ l, o = some l → Joint g N H l) n
  views : Filled x.views (fun _ l => l.val < g.patterns.val.length) n ∧ ∀ k, S k → Has x.views k
  facts : Filled x.facts (fun _ a => Shelved g a ∧ Joint g N H a.patterns) n

theorem Listing.mono (e : Listing g N H S x n) (wide : H ≤ K) (more : n ≤ m) : Listing g N K S x m :=
  ⟨e.forms.mono (fun _ _ q => q.mono wide) more,e.contents.mono (fun _ _ q => q) more,
    e.merged.mono (fun _ _ q l eq => (q l eq).mono wide) more,e.parts.mono (fun _ _ q l eq => (q l eq).mono wide) more,
    ⟨e.views.1.mono (fun _ _ q => q) more,e.views.2⟩,e.facts.mono (fun _ _ q => ⟨q.1,q.2.mono wide⟩) more⟩

theorem Listing.adds (e : Listing g N H S x n) (shelf : Shelf g M N) (a : Adds g h) : Listing h N H S x n :=
  ⟨e.forms.mono (fun _ _ q => q.adds shelf a) le_rfl,
    e.contents.mono (fun _ _ ⟨v,read,code⟩ => ⟨v,a.kept read,code⟩) le_rfl,
    e.merged.mono (fun _ _ q l eq => (q l eq).adds shelf a) le_rfl,
    e.parts.mono (fun _ _ q l eq => (q l eq).adds shelf a) le_rfl,
    ⟨e.views.1.mono (fun _ _ q => lt_of_lt_of_le q a.count) le_rfl,e.views.2⟩,
    e.facts.mono (fun _ _ q => ⟨q.1.adds a,q.2.adds shelf a⟩) le_rfl⟩

private theorem flat_loop (l : graph.Patterns) : ∀ (ps : List graph.Pattern) (it : Cursor graph.Pattern)
    (k : catalog.Key) (done : List graph.Pattern), Rest it.iter ps → it.count.val + ps.length ≤ Usize.max →
      Coded done k.symbols.val → k.symbols.val.length + 4 * ps.length ≤ Usize.max →
      katlang_kernel.signature.lists.Lists.flat_loop it l k ⦃ u => Coded (done ++ ps) u.symbols.val ⦄ := by
  intro ps
  induction ps with
  | nil =>
    intro it k done rest _ code _
    rw [katlang_kernel.signature.lists.Lists.flat_loop.eq_def,last rest,bind_ok]
    exact returns rfl (by simpa using code)
  | cons p ps ih =>
    intro it k done rest size code room
    simp only [List.length_cons] at size room
    obtain ⟨j,next,after,count⟩ := advance rest (by simpa using size)
    rw [katlang_kernel.signature.lists.Lists.flat_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with mark_runs p l it.count k (by omega) as ⟨u,m,one,eq⟩
    have small := one.size
    have := ih j u (done ++ [p]) after (by omega) (by rw [eq]; exact code.append one)
      (by rw [eq,List.length_append]; omega)
    simpa using this

/-- The one shared list with exactly the entries of a stored list. -/
theorem flat_runs (e : Listing g N H S x n) (shelf : Shelf g M N) (wide : 4 * M ≤ Usize.max)
    (read : g.patterns.val[l.val]? = some v) (j : Joint g N H l) (room : n < Usize.max) :
    katlang_kernel.signature.lists.Lists.flat x g l ⦃ p y => Listing g N H S y (n+1) ∧
      ∃ w, g.patterns.val[p.val]? = some w ∧ Alike v.val w.val ⦄ := by
  have small : v.val.length ≤ M := by
    obtain ⟨xs,walk,few⟩ := shelf.finite v (List.mem_of_getElem? read)
    have : v.val.length ≤ xs.length := by
      clear few
      generalize v.val = ps at walk
      induction walk with
      | empty => simp
      | node _ _ _ _ ih => simp only [List.length_cons,List.length_append]; omega
    omega
  unfold katlang_kernel.signature.lists.Lists.flat
  refine via (fun k : catalog.Key => k.symbols.val = []) ?_ ?_
  · unfold catalog.Key.new; exact returns rfl rfl
  intro k blank
  step with items_low j.here as ⟨s,u,found,eq⟩
  cases Option.some.inj (read.symm.trans found)
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  refine WP.spec_bind (flat_loop l v.val _ k [] (by rw [← eq]; exact RustM2.rest_start s) (by simp) (by rw [blank]; rfl)
    (by rw [blank]; simp only [List.length_nil]; omega)) ?_
  intro key code
  simp only [List.nil_append] at code
  step with e.contents.found key as ⟨o,known,_⟩
  cases o with
  | some q =>
    obtain ⟨w,at',other⟩ := known q rfl
    exact returns rfl ⟨e.mono le_rfl (Nat.le_succ n),w,at',code.same other⟩
  | none =>
    step with e.contents.noted (x := l) key ⟨v,read,code⟩ room as ⟨t,filled,_,_⟩
    step with e.forms.noted l (j.whole (z := 0#usize) rfl) room as ⟨b,t1,forms⟩
    exact ⟨⟨forms,filled,(e.mono le_rfl (Nat.le_succ n)).merged,(e.mono le_rfl (Nat.le_succ n)).parts,
      (e.mono le_rfl (Nat.le_succ n)).views,(e.mono le_rfl (Nat.le_succ n)).facts⟩,v,read,.refl _⟩

/-- The shared list, unless the list is empty. -/
theorem remaining_runs (e : Listing g N H S x n) (shelf : Shelf g M N) (wide : 4 * M ≤ Usize.max)
    (j : Joint g N H l) (room : n < Usize.max) :
    katlang_kernel.signature.lists.Lists.remaining x g l ⦃ o y => Listing g N H S y (n+1) ∧ ∀ p, o = some p → Joint g N H p ⦄ := by
  unfold katlang_kernel.signature.lists.Lists.remaining
  obtain ⟨v,read⟩ : ∃ v, g.patterns.val[l.val]? = some v := ⟨_,List.getElem?_eq_getElem j.here⟩
  step with items_low j.here as ⟨s,u,_,_⟩
  step with emptiness as ⟨b⟩
  split
  · exact returns rfl ⟨e.mono le_rfl (Nat.le_succ n),fun p no => by cases no⟩
  · step with flat_runs e shelf wide read j room as ⟨p,y,after,w,at',same⟩
    exact ⟨after,fun q eq => by cases eq; exact j.alike shelf read at' same⟩

end RustM4.Configured.SourceReplaying
