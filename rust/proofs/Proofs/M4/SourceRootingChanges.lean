import Proofs.M4.SourceRootingOrigins

/-! The parameters that change. Each member gets a table from names to new parameters. The whole group shares one
empty list, and nothing pays for it. -/

namespace RustM4.Configured.SourceRooting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceReplaying

variable {g : graph.Graph} {ns : List Nat} {m : budget.Meter} {size n M N : Nat} {ks : List signature.Key}
  {c : signature.origins.Component}

/-- New parameters for at most `n` names of one member. Each may stand in a stored list. -/
abbrev Changed (ns : List Nat) (n : Nat) (t : scope.Index graph.Pattern) : Prop := Tabled t (fun _ p => Leafy ns p) n

private theorem same_runs (p q : graph.Pattern) (l : graph.Patterns) (i : Usize) :
    katlang_kernel.signature.lists.same_declaration p q (l,i) ⦃ _ => True ⦄ := by
  unfold katlang_kernel.signature.lists.same_declaration
  refine WP.spec_bind (declaration_runs p l i) ?_
  rintro ⟨a,b,c⟩ _
  refine WP.spec_bind (declaration_runs q l i) ?_
  rintro ⟨x,y,z⟩ _
  simp only [uncurry_apply_pair]
  repeat' split
  all_goals exact returns rfl trivial

private theorem declare_runs (p : graph.Pattern) (l : graph.Patterns) (i : Usize) (k : catalog.Key)
    (few : k.symbols.val.length = 0) :
    katlang_kernel.signature.lists.declare p (l,i) k ⦃ u => u.symbols.val.length = 3 ⦄ := by
  have room := RustM2.room
  unfold katlang_kernel.signature.lists.declare
  refine WP.spec_bind (declaration_runs p l i) ?_
  rintro ⟨a,b,c⟩ _
  simp only [uncurry_apply_pair]
  obtain ⟨v1,run1,eq1⟩ := RustM2.push k.symbols a (by omega)
  rw [run1,bind_ok]
  obtain ⟨v2,run2,eq2⟩ := RustM2.push v1 b (by rw [eq1]; simp; omega)
  rw [run2,bind_ok]
  obtain ⟨v3,run3,eq3⟩ := RustM2.push v2 c (by rw [eq2,eq1]; simp; omega)
  rw [run3,bind_ok]
  exact returns rfl (by simp [eq3,eq2,eq1,few])

/-- One new parameter. Equal requests share it. -/
private theorem leaf_runs {known : catalog.Table graph.Pattern} (e : Filled known (fun _ p => Leafy ns p) n)
    (room : n < Usize.max) {settled origin : graph.Pattern} (good : Leafy ns origin) (l : graph.Patterns) (i : Usize)
    (token : graph.Patterns) :
    katlang_kernel.signature.origins.leaf settled origin (l,i) token known ⦃ o k => (∀ p, o = some p → Leafy ns p) ∧
      Filled k (fun _ p => Leafy ns p) (n+1) ⦄ := by
  have stay : Filled known (fun _ p => Leafy ns p) (n+1) := e.mono (fun _ _ q => q) (Nat.le_succ n)
  have far := RustM2.room
  have skip : (ok ((none : Option graph.Pattern),known)) ⦃ o k => (∀ p, o = some p → Leafy ns p) ∧
      Filled k (fun _ p => Leafy ns p) (n+1) ⦄ := returns rfl ⟨fun p no => (nomatch no),stay⟩
  unfold katlang_kernel.signature.origins.leaf
  refine WP.spec_bind (same_runs settled origin l i) ?_
  intro b _
  split
  · exact skip
  cases settled.kind
  case Bind old =>
    cases kind : origin.kind
    case Bind b1 =>
      simp only [catalog.Key.new,bind_ok]
      refine WP.spec_bind (declare_runs origin l i _ rfl) ?_
      intro key short
      refine WP.spec_bind (Pₘ := fun _ => True) (by unfold signature.origins.tag; split <;> exact returns rfl trivial) ?_
      intro i1 _
      obtain ⟨v,push,_⟩ := RustM2.push key.symbols i1 (by omega)
      rw [push,bind_ok]
      refine WP.spec_bind (e.found _) ?_
      rintro o ⟨known',_⟩
      cases o with
      | some p => exact returns rfl ⟨known',stay⟩
      | none =>
        simp only
        refine WP.spec_bind (Pₘ := fun _ => True)
          (by unfold signature.shapes.same_mode; repeat' split
              all_goals exact returns rfl trivial) ?_
        intro b2 _
        refine via (fun _ => True) ?_ ?_
        · split
          · exact returns rfl trivial
          · refine via (fun _ => True) (by split <;> exact returns rfl trivial) ?_
            intro o3 _
            simp only [catalog.Table.len,bind_ok]
            refine via (fun _ => True) (by split <;> exact returns rfl trivial) ?_
            intro b4 _
            refine via (fun _ => True) (by split <;> exact returns rfl trivial) ?_
            intro o4 _
            exact returns rfl trivial
        rintro ⟨r,o1,mode,o2⟩ _
        simp only [uncurry_apply_pair]
        have made : ∀ k : graph.Capture, k.name = b1.name → Leafy ns {origin with kind := .Bind k} := fun k word =>
          good.same kind rfl word rfl
        refine WP.spec_bind (e.noted _ (x := {origin with kind := .Bind ⟨r,o1,b1.name,mode,o2,b1.hole,token⟩}) (made _ rfl) room) ?_
        rintro u ⟨full,_⟩
        exact returns rfl ⟨fun p eq => by cases eq; exact made _ rfl,full⟩
    all_goals exact skip
  all_goals exact skip

private theorem changes_loop (names : ∀ v ∈ g.patterns.val, Listed ns v.val) (token : graph.Patterns) :
    ∀ (xs : List signature.origins.Vertex) (it : core.slice.iter.Iter signature.origins.Vertex)
      (known : catalog.Table graph.Pattern) (out : alloc.vec.Vec (scope.Index graph.Pattern)) (n : Nat), Rest it xs →
      (∀ x ∈ xs, Node g ks ns size x) → Filled known (fun _ p => Leafy ns p) n → (∀ i ∈ out.val, Changed ns n i) →
      n + xs.length ≤ Usize.max →
      katlang_kernel.signature.origins.Component.changes_loop1 it g token known out ⦃ r => r.val.length = out.val.length ∧
        ∀ i ∈ r.val, Changed ns (n + xs.length) i ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it known out n rest _ _ all _
    rw [katlang_kernel.signature.origins.Component.changes_loop1.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨rfl,by simpa using all⟩
  | cons x xs ih =>
    intro it known out n rest good full all room
    simp only [List.length_cons] at room ⊢
    obtain ⟨j,next,rest'⟩ := more rest
    have node := good x List.mem_cons_self
    have later : ∀ z ∈ xs, Node g ks ns size z := fun z mem => good z (List.mem_cons_of_mem _ mem)
    have wide : ∀ i ∈ out.val, Changed ns (n+1) i := fun i mem => (all i mem).mono (fun _ _ q => q) (Nat.le_succ n)
    have again : ∀ (k : catalog.Table graph.Pattern) (w : alloc.vec.Vec (scope.Index graph.Pattern)),
        Filled k (fun _ p => Leafy ns p) (n+1) → w.val.length = out.val.length → (∀ i ∈ w.val, Changed ns (n+1) i) →
        katlang_kernel.signature.origins.Component.changes_loop1 j g token k w ⦃ r => r.val.length = out.val.length ∧
          ∀ i ∈ r.val, Changed ns (n + (xs.length + 1)) i ⦄ := by
      intro k w fill size each
      refine WP.spec_mono (ih j k w (n+1) rest' later fill each (by omega)) ?_
      rintro r ⟨a,b⟩
      exact ⟨a.trans size,fun i mem => by have := b i mem; rwa [show n + 1 + xs.length = n + (xs.length + 1) by omega] at this⟩
    rw [katlang_kernel.signature.origins.Component.changes_loop1.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    cases origin : x.resolved with
    | none => exact again known out (full.mono (fun _ _ q => q) (Nat.le_succ n)) rfl wide
    | some o =>
      have fine := node.resolved o origin
      refine WP.spec_bind (address_runs names node.place) ?_
      intro p _
      refine WP.spec_bind (leaf_runs full (by omega) fine x.at.1 x.at.2 token) ?_
      rintro ⟨o1,known1⟩ ⟨leafy,full1⟩
      simp only [uncurry_apply_pair] at leafy full1 ⊢
      cases o1 with
      | none => exact again known1 out full1 rfl wide
      | some p1 =>
        simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
        cases read : out.val[x.member.val]? with
        | none =>
          simp only [RustM3.Slots.untouched]
          exact again known1 out full1 rfl wide
        | some change =>
          have old := all change (List.mem_of_getElem? read)
          refine WP.spec_bind (old.noted x.name (leafy p1 rfl) (by omega)) ?_
          rintro ⟨b,change1⟩ tabled
          simp only [uncurry_apply_pair] at tabled ⊢
          refine again known1 _ full1 (edited_size _ _ _) fun i mem => ?_
          exact written_all (P := Changed ns (n+1)) (v := out) (i := x.member) wide tabled i mem

private theorem tables_loop : ∀ (ks : List signature.Key) (it : core.slice.iter.Iter signature.Key)
    (out : alloc.vec.Vec (scope.Index graph.Pattern)), Rest it ks → out.val.length + ks.length ≤ Usize.max →
      (∀ i ∈ out.val, Changed ns 0 i) → signature.origins.Component.changes_loop0 it out
        ⦃ r => r.val.length = out.val.length + ks.length ∧ ∀ i ∈ r.val, Changed ns 0 i ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it out rest _ all
    rw [signature.origins.Component.changes_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨by simp,all⟩
  | cons k ks ih =>
    intro it out rest room all
    simp only [List.length_cons] at room ⊢
    obtain ⟨j,next,rest'⟩ := more rest
    obtain ⟨i,run,table,empty,none'⟩ := Ownership.empty graph.Pattern
    rw [signature.origins.Component.changes_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    rw [run,bind_ok]
    obtain ⟨w,push,eq⟩ := RustM2.push out i (by omega)
    rw [push,bind_ok]
    refine WP.spec_mono (ih j w rest' (by rw [eq]; simp; omega) fun z mem => ?_) ?_
    · rw [eq,List.mem_append,List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact all z mem
      · exact ⟨table,by simp [empty],fun a x hit => (nomatch (none' a _ x).mpr hit)⟩
    · rintro r ⟨a,b⟩
      exact ⟨by rw [a,eq]; simp; omega,b⟩

/-- **The changed parameters of a group.** One empty list is made for the whole group, and each member gets a table of
parameters that may stand in a stored list. -/
theorem source_origins_changed (home : Worded g M N ns) (w : Woven g m ns ks c) (room : g.patterns.val.length < Usize.max)
    (top : c.nodes.val.length < Usize.max) (keys : Slice signature.Key) :
    katlang_kernel.signature.origins.Component.changes c g keys ⦃ out h => Adds g h ∧ Worded h M N ns ∧
      h.patterns.val.length = g.patterns.val.length + 1 ∧ out.val.length = keys.val.length ∧
      ∀ i ∈ out.val, Changed ns c.nodes.val.length i ⦄ := by
  have v : (alloc.vec.Vec.deref c.nodes).val = c.nodes.val := Slice.from_val _ _
  unfold katlang_kernel.signature.origins.Component.changes
  refine WP.spec_bind (signature_runs g (alloc.vec.Vec.new graph.Pattern) room) ?_
  rintro ⟨token,h⟩ laid
  simp only [uncurry_apply_pair] at laid ⊢
  obtain ⟨w1,stored,twins⟩ := laid.added
  have blank : w1.val = [] := by
    have := twins.length_eq
    exact List.length_eq_zero_iff.mp (by simpa using this.symm)
  obtain ⟨adds,home1⟩ := home.more laid.program stored (xs := []) (by rw [blank]; exact .empty) (Nat.zero_le _)
    (by rw [blank]; intro p no; exact absurd no List.not_mem_nil)
  have next := w.later adds (.refl m)
  refine WP.spec_bind (Filled.fresh graph.Pattern (fun _ p => Leafy ns p)) ?_
  intro known full
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok]
  refine WP.spec_bind (tables_loop (ns := ns) keys.val _ _ (rest_start keys) (by simp) (by simp)) ?_
  rintro out ⟨count,all⟩
  refine WP.spec_bind (changes_loop home1.names token c.nodes.val _ known out 0 (by rw [←v]; exact rest_start _) next.nodes
    full all (by omega)) ?_
  rintro r ⟨count1,all1⟩
  exact returns rfl ⟨adds,home1,by rw [stored]; simp,by rw [count1,count]; simp,by simpa using all1⟩

end RustM4.Configured.SourceRooting
