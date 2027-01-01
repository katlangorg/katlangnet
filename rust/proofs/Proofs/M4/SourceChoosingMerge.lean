import Proofs.M4.SourceChoosingFills

/-! The merge of one stored list into an open one. It opens each group once,
gives it a new list, and closes that list before the parent goes on. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

/-- A merge between two of its steps. The old lists are untouched, and both
tables know which names and groups are left. -/
structure Mixing (g : graph.Graph) (ns : List Nat) (owner : Option graph.Instance) (out : graph.Patterns)
    (c : signature.shapes.Composition) (a : graph.Graph) (ws rs : List Nat)
    (fs : List signature.shapes.Step) : Prop where
  owner : c.owner = owner
  output : c.output = out
  program : a = {g with patterns := a.patterns}
  count : g.patterns.val.length ≤ a.patterns.val.length
  old : Keeps g a fun _ => False
  names : Pool (· ∈ ns) c.seen ws ns.length
  groups : Pool (· < g.patterns.val.length) c.groups rs g.patterns.val.length
  work : Stack c.work fs

variable {g a b : graph.Graph} {ns ws rs : List Nat} {owner : Option graph.Instance} {out parent : graph.Patterns}
  {c : signature.shapes.Composition} {fs : List signature.shapes.Step} {s : scope.Scopes} {f : «structure».Facts}
  {t : overlay.Map} {R : graph.Node → Prop} {M N : Nat} {o : Nat → Prop} {p : graph.Pattern}
  {v L : alloc.vec.Vec graph.Pattern}

theorem push_runs {α : Type} {q : walk.Pending α} {xs : List α} (h : Stack q xs) (x : α)
    (room : xs.length < Usize.max) : walk.Pending.push q x ⦃ r => Stack r (x::xs) ⦄ := by
  obtain ⟨r,run,ok⟩ := h.push x room
  exact returns run ok

theorem plain_runs (x : graph.Capture) (l : graph.Patterns) (i : Usize) :
    signature.shapes.plain x l i ⦃ y => y.name = x.name ⦄ := by
  unfold signature.shapes.plain
  dsimp only
  split <;> exact returns rfl rfl

theorem reuses_runs (w : World g s f t R) (known : ∀ i, c.owner = some i → i.val < g.bodies.val.length)
    (x : graph.Name) : signature.shapes.Composition.reuses c s x ⦃ _b => True ⦄ := by
  unfold signature.shapes.Composition.reuses
  cases eq : c.owner with
  | none => exact returns rfl trivial
  | some i =>
    dsimp only
    step with forwardable_runs w (known i eq) x as ⟨r⟩

private theorem group_item (c : signature.shapes.Composition) (a : graph.Graph) (s : scope.Scopes)
    (p : graph.Pattern) (parent : graph.Patterns) (h : Patterns.capture p = none) :
    signature.shapes.Composition.item c a s p parent = (match Patterns.child p with
      | none => ok (c,a)
      | some children => do
        let (b,i) ← scope.Index.insert c.groups children 0#usize ()
        if b
        then
          let (new,arena1) ← graph.Graph.signature a (alloc.vec.Vec.new graph.Pattern)
          let p1 ← walk.Pending.push c.work (signature.shapes.Step.Close p new parent)
          let p2 ← walk.Pending.push p1 (signature.shapes.Step.Item children 0#usize new)
          ok ({c with groups := i, work := p2},arena1)
        else ok ({c with groups := i},a)) := by
  unfold signature.shapes.Composition.item
  cases kind : p.kind
  case Bind b => simp [Patterns.capture,kind] at h
  all_goals simp only [child_run,bind_ok]; cases Patterns.child p <;> rfl

/-- One item either finishes at once or opens a group that was still left. -/
theorem item_runs (w : World g s f t R) (shelf : Shelf g M N) (names : ∀ v ∈ g.patterns.val, Listed ns v.val)
    (few : ns.length < Usize.max) (known : ∀ i, owner = some i → i.val < g.bodies.val.length)
    (state : Mixing g ns owner out c a ws rs fs) {list : Nat} (readL : g.patterns.val[list]? = some L)
    (mem : p ∈ L.val) (new : g.patterns.val.length ≤ parent.val) (readV : a.patterns.val[parent.val]? = some v)
    (room : v.val.length < Usize.max) (lists : a.patterns.val.length < Usize.max)
    (stack : fs.length + 2 * rs.length ≤ Usize.max) :
    signature.shapes.Composition.item c a s p parent ⦃ c' b =>
      (∃ ws' zs, Mixing g ns owner out c' b ws' rs fs ∧ Fills g ns o parent.val a ws rs b ws' rs zs) ∨
      (∃ d V e new, Patterns.child p = some d ∧ g.patterns.val[d.val]? = some V ∧ d.val ∈ rs ∧
        e.val = [] ∧ Laid a e new b ∧ Mixing g ns owner out c' b ws (rs.erase d.val)
          (.Item d 0#usize new :: .Close p new parent :: fs)) ⦄ := by
  have here := List.mem_of_getElem? readL
  cases bind : Patterns.capture p with
  | some x =>
    obtain ⟨b,kind,called⟩ : ∃ b, p.kind = .Bind b ∧ b.name = x := by
      unfold Patterns.capture at bind
      split at bind
      · rename_i b eq; exact ⟨b,eq,by simpa using bind⟩
      · cases bind
    have bound := (names L here p mem).1 b.name (by simp [spelled,kind])
    have place := (names L here p mem).2
    unfold signature.shapes.Composition.item
    rw [kind]
    dsimp only
    step with reuses_runs w (by rw [state.owner]; exact known) as ⟨held⟩
    split
    · exact returns rfl (Or.inl ⟨ws,[],state,.refl ..⟩)
    · step with state.names.insert few (x := b.name) bound.1 as ⟨fresh,u,pool⟩
      cases fresh
      · simp only [Bool.false_eq_true,ite_false] at pool ⊢
        exact returns rfl (Or.inl ⟨ws,[],⟨state.owner,state.output,state.program,state.count,state.old,pool,
          state.groups,state.work⟩,.refl ..⟩)
      · simp only [ite_true] at pool ⊢
        refine via (fun _ => True) (by cases b.mode <;> exact returns rfl trivial) ?_
        rintro ⟨m,flag⟩ _
        simp only [uncurry_apply_pair]
        refine via (fun y : graph.Capture => y.name = b.name) ?_ ?_
        · split
          · exact WP.spec_mono (plain_runs _ _ _) fun _ h => h
          · exact returns rfl rfl
        · intro y named
          step with put_runs readV _ room as ⟨z,put⟩
          refine Or.inl ⟨ws.erase b.name.val,_,⟨state.owner,state.output,
            by rw [put.program,state.program],by rw [put.count]; exact state.count,fun i x no read => ?_,pool.2,
            state.groups,state.work⟩,.leaf put readV rfl ?_ pool.1⟩
          · have low := (List.getElem?_eq_some_iff.mp read).1
            exact put.kept i x (by omega) (state.old i x no read)
          · intro q alone
            cases List.mem_singleton.mp alone
            exact ⟨fun r eq => by cases eq; rw [named]; exact bound,place⟩
  | none =>
    rw [group_item c a s p parent bind]
    cases down : Patterns.child p with
    | none => exact returns rfl (Or.inl ⟨ws,[],state,.refl ..⟩)
    | some d =>
      dsimp only
      obtain ⟨xs,walk,_⟩ := shelf.finite L here
      obtain ⟨V,readD⟩ := child_stored walk p mem down
      have low := (List.getElem?_eq_some_iff.mp readD).1
      step with state.groups.insert (by have := state.count; omega) (x := d) low as ⟨fresh,u,pool⟩
      cases fresh
      · simp only [Bool.false_eq_true,ite_false] at pool ⊢
        exact returns rfl (Or.inl ⟨ws,[],⟨state.owner,state.output,state.program,state.count,state.old,state.names,
          pool,state.work⟩,.refl ..⟩)
      · simp only [ite_true] at pool ⊢
        have some := List.length_pos_of_mem pool.1
        step with signature_runs a _ lists as ⟨id,b,laid⟩
        step with push_runs state.work _ (by omega) as ⟨q1,one⟩
        step with push_runs one _ (by simp only [List.length_cons]; omega) as ⟨q2,two⟩
        obtain ⟨w0,stored,_⟩ := laid.added
        refine Or.inr ⟨d,V,_,id,rfl,readD,pool.1,rfl,laid,⟨state.owner,state.output,
          by rw [laid.program,state.program],by rw [stored]; simp; have := state.count; omega,fun i x no read => ?_,
          state.names,pool.2,two⟩⟩
        have old := state.old i x no read
        rw [stored,List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1,old]

end RustM4.Configured.SourceChoosing
