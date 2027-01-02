import Proofs.M4.QueueKeys
import Proofs.M4.SourceScheduledSettlementEntry
import Proofs.M4.SourceScheduledSettlementInputs

/-! The detection takes the name of an input from a stored read. Neither the
votes of a level nor their later order can name anything else. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root SourceScheduledSettlement
open katlang_kernel.«structure» katlang_kernel.«structure».inputs

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {v u : Votes} {w : Nat}

/-- Every input that a vote keeps has one of the first `w` names. -/
def Called (w : Nat) (v : Votes) : Prop :=
  ∀ x ∈ v.values.val, ∀ i, x.first = some i → i.name.val < w

private theorem edited {key : Usize} {x : Vote} {back} (run : Votes.edit v key = .ok (x,back)) :
    x ∈ v.values.val ∧ ∀ y, back y = {v with values := RustM3.write v.values key y} := by
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Vote)
      v.values.slice key = .ok (v.values.val[key.val]?,v.values.slice.set_opt key) :=
    RustM3.update _ _
  cases read : v.values.val[key.val]? with
  | none => simp [Votes.edit,lift,alloc.vec.Vec.deref_mut,write,read] at run
  | some y =>
    obtain ⟨⟨_,_⟩,again,known,rfl⟩ :=
      finishes (vote_edit (List.getElem?_eq_some_iff.mp read).choose)
    cases Option.some.inj (known.symm.trans read)
    cases Result.ok_injective (again.symm.trans run)
    exact ⟨List.mem_of_getElem? read,fun _ => rfl⟩

private theorem Called.edit {key : Usize} {x : Vote} {back} (h : Called w v)
    (run : Votes.edit v key = .ok (x,back)) (y : Vote)
    (fine : ∀ i, y.first = some i → i.name.val < w) : Called w (back y) := by
  rw [(edited run).2]
  intro z hit
  change z ∈ (RustM3.write v.values key y).val at hit
  rw [RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with hit | rfl
  · exact h z hit
  · exact fine

private theorem Called.same {key : Usize} {x : Vote} {back} (h : Called w v)
    (run : Votes.edit v key = .ok (x,back)) (y : Vote) (same : y.first = x.first) :
    Called w (back y) :=
  h.edit run y (by rw [same]; exact h x (edited run).1)

private theorem weighed {x y : Vote} {a b : Usize} (run : Vote.weight x a b = .ok y) :
    y.first = x.first := by
  rw [Vote.weight] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨p,_,run⟩ := returned run
  cases o <;> cases p <;> simp only at run <;> first
    | (cases Result.ok_injective run; rfl)
    | simp at run

private theorem climbed (g : graph.Graph) (s : scope.Scopes) (key : Usize) :
    ∀ n v, Called w v → Returns (Called w) (Votes.record_loop n v g s key) := by
  apply Votes.record_loop.fixpoint_induct g s key
    (motive := fun loop => ∀ n v, Called w v → Returns (Called w) (loop n v))
  · frame_admissible
  intro loop ih n v h u run
  dsimp only at run
  obtain ⟨site,_,run⟩ := returned run
  cases site with
  | none => cases Result.ok_injective run; exact h
  | some edge =>
    dsimp only at run
    cases up : edge.parent with
    | none => rw [up] at run; cases Result.ok_injective run; exact h
    | some parent =>
      rw [up] at run
      obtain ⟨e,_,run⟩ := returned run
      cases term : e.term <;> simp only [term] at run <;>
        try (cases Result.ok_injective run; exact h)
      obtain ⟨⟨x,back⟩,write,run⟩ := returned run
      obtain ⟨_,weight,run⟩ := returned run
      exact ih _ _ (h.same write _ (weighed weight)) _ run

private theorem recorded {x : Input} {e : Option Bool} (h : Called w v) (named : x.name.val < w)
    (run : «structure».inputs.Votes.record v g s x e = .ok u) : Called w u := by
  rw [«structure».inputs.Votes.record] at run
  obtain ⟨⟨key,v1⟩,place,run⟩ := returned run
  have first : Called w v1 := by
    rw [Votes.id] at place
    obtain ⟨o,_,place⟩ := returned place
    cases o with
    | some _ => cases Result.ok_injective place; exact h
    | none =>
      obtain ⟨⟨_,_⟩,_,place⟩ := returned place
      obtain ⟨y,fresh,place⟩ := returned place
      obtain ⟨_,push,place⟩ := returned place
      cases Result.ok_injective place
      cases Result.ok_injective fresh
      intro z hit
      change z ∈ _ at hit
      rw [appended push] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact h z hit
      cases List.mem_singleton.mp hit
      intro i none
      cases none
  obtain ⟨⟨v2,b⟩,pick,last⟩ := returned run
  clear run
  have same : v2 = v1 := by
    cases e with
    | none => cases Result.ok_injective pick; rfl
    | some b1 =>
      obtain ⟨_,_,pick⟩ := returned pick
      cases Result.ok_injective pick
      rfl
  subst same
  simp only [uncurry_apply_pair] at last
  split at last
  · cases Result.ok_injective last; exact first
  split at last
  · obtain ⟨⟨_,back⟩,write,last⟩ := returned last
    cases Result.ok_injective last
    exact first.same write _ rfl
  obtain ⟨_,_,last⟩ := returned last
  obtain ⟨v3,add,last⟩ := returned last
  refine climbed g s key _ v3 ?_ _ last
  split at add
  · obtain ⟨o,_,add⟩ := returned add
    obtain ⟨r,_,add⟩ := returned add
    obtain ⟨⟨_,back⟩,write,add⟩ := returned add
    cases Result.ok_injective add
    have held : Called w {v2 with order := o, original := r} := first
    exact held.edit write _ fun i same => by cases same; exact named
  cases Result.ok_injective add
  exact first

private theorem begun (run : Votes.new = .ok v) : Called w v := by
  rw [Votes.new] at run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  intro x hit
  simp at hit

private theorem voted (f : «structure».Facts) (s : scope.Scopes) (reads : Reads g)
    (i : graph.Instance) (runtime : Option Bool) :
    ∀ it v, Called g.names.words.val.length v →
      Returns (Called g.names.words.val.length) (Facts.votes_loop it f g s i v runtime) := by
  apply Facts.votes_loop.fixpoint_induct f g s i runtime
    (motive := fun loop => ∀ it v, Called g.names.words.val.length v →
      Returns (Called g.names.words.val.length) (loop it v))
  · frame_admissible
  intro loop ih it v h u run
  dsimp only at run
  obtain ⟨⟨o,next⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨e,node,run⟩ := returned run
    cases term : e.term <;> simp only [term] at run <;> try exact ih _ _ h _ run
    obtain ⟨site,_,run⟩ := returned run
    cases site with
    | none => exact ih _ _ h _ run
    | some o =>
      dsimp only at run
      split at run
      · exact ih _ _ h _ run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,add,run⟩ := returned run
      have stored := reads e (List.mem_of_getElem? ((Admit.expr_iff ..).mp node)) _ term
      exact ih _ _ (recorded h stored add) _ run

/-- The votes of a level keep stored names. -/
theorem named_votes {i : graph.Instance} (reads : Reads g) (run : Facts.votes f g s i = .ok v) :
    Called g.names.words.val.length v := by
  rw [Facts.votes] at run
  obtain ⟨_,new,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact voted f s reads i _ _ _ (begun new) _ run

private theorem counted {i : graph.Instance} {n : graph.Node} {x : Input} (reads : Reads g)
    (run : Facts.counted f g s i n = .ok (some x)) : x.name.val < g.names.words.val.length := by
  rw [Facts.counted] at run
  obtain ⟨e,node,run⟩ := returned run
  cases term : e.term <;> simp only [term] at run <;> try (cases Result.ok_injective run)
  have stored := reads e (List.mem_of_getElem? ((Admit.expr_iff ..).mp node)) _ term
  obtain ⟨site,_,run⟩ := returned run
  cases site with
  | none => cases Result.ok_injective run
  | some o =>
    dsimp only at run
    split at run
    · cases Result.ok_injective run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    case isFalse => cases Result.ok_injective run
    obtain ⟨guard,_,run⟩ := returned run
    cases guard with
    | none => cases Result.ok_injective run; exact stored
    | some _ =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run; exact stored
      split at run
      · cases Result.ok_injective run; exact stored
      obtain ⟨_,_,run⟩ := returned run
      split at run <;> cases Result.ok_injective run
      exact stored

private theorem tallied (f : «structure».Facts) (s : scope.Scopes) (reads : Reads g)
    (i : graph.Instance) : ∀ it v, Called g.names.words.val.length v →
      Returns (Called g.names.words.val.length) (Facts.tally_loop it f g s i v) := by
  apply Facts.tally_loop.fixpoint_induct f g s i
    (motive := fun loop => ∀ it v, Called g.names.words.val.length v →
      Returns (Called g.names.words.val.length) (loop it v))
  · frame_admissible
  intro loop ih it v h u run
  dsimp only at run
  obtain ⟨⟨o,next⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨o,look,run⟩ := returned run
    cases o with
    | none => exact ih _ _ h _ run
    | some x =>
      obtain ⟨_,add,run⟩ := returned run
      exact ih _ _ (recorded h (counted reads look) add) _ run

/-- A later count of the same level keeps stored names as well. -/
theorem named_tally {i : graph.Instance} {ns : Slice graph.Node} (reads : Reads g)
    (run : Facts.tally f g s i ns = .ok v) : Called g.names.words.val.length v := by
  rw [Facts.tally] at run
  obtain ⟨_,new,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact tallied f s reads i _ _ (begun new) _ run

private theorem chosen_loop (i : scope.Index Usize) (v v1 v2)
    (held : ∀ x ∈ v.val, ∀ i, x.first = some i → i.name.val < w) :
    ∀ it ys, (∀ y ∈ ys.val, y.name.val < w) →
      Returns (fun zs => ∀ y ∈ zs.val, y.name.val < w) (Votes.chosen_loop it i v v1 v2 ys) := by
  apply Votes.chosen_loop.fixpoint_induct i v v1 v2
    (motive := fun loop => ∀ it ys, (∀ y ∈ ys.val, y.name.val < w) →
      Returns (fun zs => ∀ y ∈ zs.val, y.name.val < w) (loop it ys))
  · frame_admissible
  intro loop ih it ys h zs run
  dsimp only at run
  obtain ⟨⟨o,next⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some key =>
    obtain ⟨x,read,run⟩ := returned run
    have known : x ∈ v.val := by
      rw [Votes.vote] at read
      obtain ⟨o,get,read⟩ := returned read
      cases Result.ok_injective get
      split at read
      · simp at read
      · rename_i hit
        cases Result.ok_injective read
        exact List.mem_of_getElem? (show v.val[key.val]? = some x by simpa using hit)
    cases first : x.first with
    | none => rw [first] at run; exact ih _ _ h _ run
    | some y =>
      rw [first] at run
      obtain ⟨_,push,run⟩ := returned run
      refine ih _ _ ?_ _ run
      intro z hit
      rw [appended push] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact h z hit
      cases List.mem_singleton.mp hit
      exact held x known _ first

/-- The chosen inputs have the names of their votes. -/
theorem named_chosen {ys : alloc.vec.Vec Input} (h : Called w v) (run : Votes.chosen v = .ok ys) :
    ∀ y ∈ ys.val, y.name.val < w := by
  rw [Votes.chosen] at run
  obtain ⟨_,_,run⟩ := returned run
  exact chosen_loop _ _ _ _ h _ _ (by simp) _ run

private theorem moved {key i : Usize} (h : Called w v) (run : Votes.move_to v key i = .ok u) :
    Called w u := by
  rw [Votes.move_to] at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some _ =>
    obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    cases Result.ok_injective run
    have held : ∀ o, Called w {v with order := o} := fun _ => h
    exact (held _).same write _ rfl

private theorem turned (key : Usize) :
    ∀ v d, Called w v → Returns (Called w) (Votes.turn_loop v key d) := by
  apply Votes.turn_loop.fixpoint_induct key
    (motive := fun loop => ∀ v d, Called w v → Returns (Called w) (loop v d))
  · frame_admissible
  intro loop ih v d h u run
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact h
  have swap : ∀ {a b i j : Usize} {d : Direction}, (do
      let self1 ← Votes.move_to v a i
      let self2 ← Votes.move_to self1 b j
      let (v1,edit_back) ← Votes.edit self2 b
      let v2 ← Vote.step v1 d
      loop (edit_back v2) d) = .ok u → Called w u := by
    intro a b i j d run
    obtain ⟨_,one,run⟩ := returned run
    obtain ⟨_,two,run⟩ := returned run
    obtain ⟨⟨x,_⟩,write,run⟩ := returned run
    obtain ⟨y,step,run⟩ := returned run
    have same : y.first = x.first := by
      unfold Vote.step at step
      cases d <;> obtain ⟨_,_,step⟩ := returned step <;> cases Result.ok_injective step <;> rfl
    exact ih _ _ ((moved (moved h one) two).same write _ same) _ run
  cases d with
  | Left =>
    dsimp only at run
    split at run
    · cases Result.ok_injective run; exact h
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some _ =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run; exact h
      exact swap run
  | Right =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some _ =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run; exact h
      exact swap run

private theorem rights : ∀ v i, Called w v →
    Returns (fun p => Called w p.1) (Votes.reorder_loop0 v i) := by
  apply Votes.reorder_loop0.fixpoint_induct
    (motive := fun loop => ∀ v i, Called w v → Returns (fun p => Called w p.1) (loop v i))
  · frame_admissible
  intro loop ih v i h p run
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih _ _ h _ run
    | some key =>
      obtain ⟨_,turn,run⟩ := returned run
      exact ih _ _ (turned key v _ h _ turn) _ run
  cases Result.ok_injective run
  exact h

private theorem lefts : ∀ v i, Called w v →
    Returns (fun p => ∀ x ∈ p.2.1.val, ∀ i, x.first = some i → i.name.val < w)
      (Votes.reorder_loop1 v i) := by
  apply Votes.reorder_loop1.fixpoint_induct
    (motive := fun loop => ∀ v i, Called w v →
      Returns (fun p => ∀ x ∈ p.2.1.val, ∀ i, x.first = some i → i.name.val < w) (loop v i))
  · frame_admissible
  intro loop ih v i h p run
  dsimp only at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some key =>
    obtain ⟨_,turn,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    exact ih _ _ (turned key v _ h _ turn) _ run

/-- A new order of the votes keeps their names. -/
theorem named_order (h : Called w v) (run : Votes.reorder v = .ok u) : Called w u := by
  rw [Votes.reorder] at run
  obtain ⟨⟨_,_⟩,one,run⟩ := returned run
  obtain ⟨⟨_,_,_,_⟩,two,run⟩ := returned run
  cases Result.ok_injective run
  exact lefts _ _ (rights _ _ h _ one) _ two

end RustM4.Configured.SourceLocating
