import Proofs.M4.SourceScheduledChecksMeasure
import Proofs.M4.CompletedIndex
import Proofs.M4.ScopeNew

/-! Completion walks every parameter list of an enrolled body once. The
mark of a list pays for its expansion, so equal lists cost nothing twice.
Only the marks, the padding and the table of captured names change. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas.Std katlang_kernel RustM2 Ownership

/-- Names still to be recorded for the lists without a mark. -/
private def owed (w : Nat → Nat) (flags : List Bool) (n : Nat) : Nat :=
  ((List.range n).map fun k => if flags[k]? = some true then 0 else w k).sum

private theorem owed_succ (w flags n) : owed w flags (n+1) =
    owed w flags n + if flags[n]? = some true then 0 else w n := by
  simp [owed,List.range_succ]

private theorem owed_le (w flags n) : owed w flags n ≤ ((List.range n).map w).sum := by
  induction n with
  | zero => simp [owed]
  | succ n ih =>
    rw [owed_succ,List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    split <;> omega

private theorem owed_set (w flags n) {p : Nat} (free : flags[p]? = some false) :
    owed w (flags.set p true) n + (if p < n then w p else 0) = owed w flags n := by
  have low := (List.getElem?_eq_some_iff.mp free).choose
  induction n with
  | zero => simp [owed]
  | succ n ih =>
    rw [owed_succ,owed_succ]
    by_cases same : p = n
    · subst p
      simp only [lt_irrefl,↓reduceIte,Nat.add_zero] at ih
      simp [List.getElem?_set_self low,free,ih]
    rw [List.getElem?_set_ne same]
    split_ifs at ih ⊢ <;> omega

variable {g : graph.Graph} {s : scope.Scopes} {w : Nat → Nat}

private theorem marked {ids : List graph.Instance} {j : Usize}
    (tail : s.order.val.drop j.val = ids)
    (heads : ∀ i ∈ ids, ∃ x v ys, g.bodies.val[i.val]? = some x ∧
      g.patterns.val[x.parameters.val]? = some v ∧ Patterns.Expansion g v.val ys ∧
      ys.length ≤ w x.parameters.val)
    (aligned : Aligned s.captures) (wide : g.patterns.val.length ≤ s.indexed.val.length)
    (room : s.captures.entries.val.length + owed w s.indexed.val g.patterns.val.length ≤
      Usize.max) :
    ∃ c bits, remap s g j = .ok (done {s with captures := c, indexed := bits}) ∧ Aligned c := by
  induction ids generalizing s j with
  | nil =>
    exact ⟨s.captures,s.indexed,mapped (List.getElem?_eq_none (List.drop_eq_nil_iff.mp tail)),
      aligned⟩
  | cons i xs ih =>
    obtain ⟨x,v,ys,body,read,tree,small⟩ := heads i List.mem_cons_self
    have low := (List.getElem?_eq_some_iff.mp read).choose
    obtain ⟨bit,here⟩ : ∃ bit, s.indexed.val[x.parameters.val]? = some bit :=
      ⟨_,List.getElem?_eq_getElem (low.trans_le wide)⟩
    obtain ⟨next,later⟩ := Lifting.advance s.order tail
    have rest := fun i hit => heads i (List.mem_cons_of_mem _ hit)
    cases bit with
    | true =>
      obtain ⟨c,bits,run,ok⟩ := ih later rest aligned wide room
      refine ⟨c,bits,?_,ok⟩
      rw [mapping next body here,mark,ite_eq_left rfl,bind_ok,flag_same here]
      exact run
    | false =>
      have paid := owed_set w s.indexed.val g.patterns.val.length here
      rw [ite_eq_left low] at paid
      let u := flag s x.parameters
      have flags : u.indexed.val = s.indexed.val.set x.parameters.val true := by
        simp [u,flag,RustM3.write_val]
      obtain ⟨t,run,ok,size,_⟩ := register_signature (s := u) (id := x.parameters) (ps := ys)
        aligned ⟨v,read,tree⟩ (by
          change s.captures.entries.val.length + _ ≤ _
          omega)
      have size : t.entries.val.length ≤ s.captures.entries.val.length + ys.length := size
      obtain ⟨c,bits,last,good⟩ := ih (s := {u with captures := t}) later rest ok
        (by simpa [flags] using wide) (by
          change t.entries.val.length + owed w u.indexed.val _ ≤ _
          rw [flags]
          omega)
      refine ⟨c,bits,?_,good⟩
      rw [mapping next body here,mark,ite_eq_right Bool.false_ne_true,run,bind_ok]
      exact last

/-- Completion pads the tables and records further names, nothing else. -/
structure Covers (g : graph.Graph) (s t : scope.Scopes) : Prop where
  frame : t = {s with sites := t.sites, captures := t.captures, indexed := t.indexed}
  sites : t.sites.val =
    s.sites.val ++ List.replicate (g.nodes.val.length - s.sites.val.length) none
  captures : Aligned t.captures

private theorem complete_runs (aligned : Aligned s.captures)
    (levels : g.bodies.val.length = s.levels.val.length)
    (heads : ∀ i ∈ s.order.val, ∃ x v ys, g.bodies.val[i.val]? = some x ∧
      g.patterns.val[x.parameters.val]? = some v ∧ Patterns.Expansion g v.val ys ∧
      ys.length ≤ w x.parameters.val)
    (room : s.captures.entries.val.length +
      ((List.range g.patterns.val.length).map w).sum ≤ Usize.max) :
    ∃ t, scope.Scopes.complete s g = .ok t ∧ Covers g s t := by
  obtain ⟨ls,build,size⟩ := new_levels g s rfl
  obtain ⟨sites,init,whereAt⟩ := new_sites g s.sites
  obtain ⟨bits,base,flags⟩ := new_bits g s.indexed
  have same : ls = s.levels := by
    apply alloc.vec.Vec.ext
    simp [size,levels]
  subst same
  have extended : scope.Scopes.extend s g = .ok {s with sites := sites, indexed := bits} := by
    simp [scope.Scopes.extend,build,padded,init,base]
  obtain ⟨c,last,run,ok⟩ := marked (g := g) (w := w) (j := 0#usize)
    (s := {s with sites := sites, indexed := bits}) (by simp) heads aligned
    (by simp [flags]; omega) (by
      have := owed_le w bits.val g.patterns.val.length
      dsimp only
      omega)
  refine ⟨{s with sites := sites, captures := c, indexed := last},?_,rfl,whereAt,ok⟩
  unfold remap done at run
  simp [scope.Scopes.complete,extended,run]

variable {l : Loaded} {a b : Analysis} {d : materialization.Deferred}

private theorem Expansion.along {g h : graph.Graph} (same : h.patterns = g.patterns) {ps qs}
    (tree : Patterns.Expansion g ps qs) : Patterns.Expansion h ps qs := by
  induction tree with
  | empty => exact .empty
  | @node p ps children _ _ held _ _ one two =>
    refine .node ?_ one two
    unfold Patterns.Contents at held ⊢
    split at held
    · exact held
    rwa [same]

/-- The parameter lists of the enrolled bodies in the identified program. -/
theorem Stamped.lists (h : Stamped l a b d g) : ∃ w : Nat → Nat,
    (∀ i ∈ b.scopes.order.val, ∃ x v ys, g.bodies.val[i.val]? = some x ∧
      g.patterns.val[x.parameters.val]? = some v ∧ Patterns.Expansion g v.val ys ∧
      ys.length ≤ w x.parameters.val) ∧
    b.scopes.captures.entries.val.length +
      ((List.range g.patterns.val.length).map w).sum ≤ Usize.max := by
  have facts := h.facts
  have stamp := Access.Placement.identity_stamp h.stamped
  have slots := Schedule.identity_storage h.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  obtain ⟨_,_,patterns,_⟩ := slots
  obtain ⟨w,heads,room⟩ := facts.lists
  have count := facts.stable.fixed.length
  have again := stamp.stable.fixed.length
  refine ⟨w,?_,by rw [← patterns]; exact room⟩
  intro i hit
  have low := facts.ground.listed i hit
  have stored := List.getElem?_eq_getElem (count.symm ▸ low : i.val < b.program.bodies.val.length)
  have inside := List.getElem?_eq_getElem (by omega : i.val < g.bodies.val.length)
  obtain ⟨v,ys,read,tree,small⟩ := heads i hit _ stored
  have same := congrArg (fun xs : List graph.Algorithm => xs[i.val]?) stamp.fields
  simp only [List.getElem?_map,stored,inside,Option.map_some,Option.some.injEq] at same
  have eq := congrArg graph.Algorithm.parameters same
  change (g.bodies.val[i.val]).parameters = (b.program.bodies.val[i.val]).parameters at eq
  refine ⟨_,v,ys,inside,?_,Expansion.along patterns.symm tree,?_⟩
  · rw [eq,← patterns]
    exact read
  rw [eq]
  exact small

/-- Completion returns on the identified program. -/
theorem Stamped.covered (h : Stamped l a b d g) :
    ∃ s, scope.Scopes.complete b.scopes g = .ok s ∧ Covers g b.scopes s := by
  obtain ⟨w,heads,room⟩ := h.lists
  have count := h.facts.stable.fixed.length
  have again := (Access.Placement.identity_stamp h.stamped).stable.fixed.length
  exact complete_runs (w := w) h.facts.ground.captures (by rw [h.facts.ground.levels,again,count])
    heads room

theorem covering : Covering := by
  intro l a b d g h
  obtain ⟨s,run,_⟩ := h.toStamped.covered
  exact ⟨s,run⟩

theorem Covered.covers {s} (h : Covered l a b d g s) : Covers g b.scopes s := by
  obtain ⟨t,run,ok⟩ := h.toMeasured.toStamped.covered
  cases Result.ok_injective (run.symm.trans h.covered)
  exact ok

end RustM4.Configured.SourceScheduledChecks
