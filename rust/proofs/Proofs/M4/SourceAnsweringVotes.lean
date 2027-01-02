import Proofs.M4.SourceAnsweringBase
import Proofs.M4.SourceScheduledSettlementEntry
import Proofs.M4.SourceScheduledSettlementInputs

/-! A body takes an input only from a read of its own level outside an `open`,
and only while this read finds nothing, or finds the input itself. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root SourceScheduledSettlement
open katlang_kernel.«structure» katlang_kernel.«structure».inputs

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {v u : Votes}
  {P : Input → Prop}

/-- Every input that a vote keeps has the property. -/
private def Called (P : Input → Prop) (v : Votes) : Prop :=
  ∀ x ∈ v.values.val, ∀ i, x.first = some i → P i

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

private theorem Called.edit {key : Usize} {x : Vote} {back} (h : Called P v)
    (run : Votes.edit v key = .ok (x,back)) (y : Vote)
    (fine : ∀ i, y.first = some i → P i) : Called P (back y) := by
  rw [(edited run).2]
  intro z hit
  change z ∈ (RustM3.write v.values key y).val at hit
  rw [RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with hit | rfl
  · exact h z hit
  · exact fine

private theorem Called.same {key : Usize} {x : Vote} {back} (h : Called P v)
    (run : Votes.edit v key = .ok (x,back)) (y : Vote) (same : y.first = x.first) :
    Called P (back y) :=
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
    ∀ n v, Called P v → Returns (Called P) (Votes.record_loop n v g s key) := by
  apply Votes.record_loop.fixpoint_induct g s key
    (motive := fun loop => ∀ n v, Called P v → Returns (Called P) (loop n v))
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

private theorem recorded {x : Input} {e : Option Bool} (h : Called P v)
    (named : e = some true → P x)
    (run : «structure».inputs.Votes.record v g s x e = .ok u) : Called P u := by
  rw [«structure».inputs.Votes.record] at run
  obtain ⟨⟨key,v1⟩,place,run⟩ := returned run
  have first : Called P v1 := by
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
  have same : v2 = v1 ∧ (b = false → e = none ∨ e = some true) := by
    cases e with
    | none => cases Result.ok_injective pick; exact ⟨rfl,fun _ => .inl rfl⟩
    | some b1 =>
      cases b1 <;> simp at pick <;> obtain ⟨rfl,rfl⟩ := pick
      · exact ⟨rfl,nofun⟩
      · exact ⟨rfl,fun _ => .inr rfl⟩
  obtain ⟨rfl,kind⟩ := same
  simp only [uncurry_apply_pair] at last
  split at last
  · cases Result.ok_injective last; exact first
  next on =>
  split at last
  · obtain ⟨⟨_,back⟩,write,last⟩ := returned last
    cases Result.ok_injective last
    exact first.same write _ rfl
  next given =>
  have yes : e = some true := (kind (by simpa using on)).resolve_left (by rintro rfl; simp at given)
  obtain ⟨_,_,last⟩ := returned last
  obtain ⟨v3,add,last⟩ := returned last
  refine climbed g s key _ v3 ?_ _ last
  split at add
  · obtain ⟨o,_,add⟩ := returned add
    obtain ⟨r,_,add⟩ := returned add
    obtain ⟨⟨_,back⟩,write,add⟩ := returned add
    cases Result.ok_injective add
    have held : Called P {v2 with order := o, original := r} := first
    exact held.edit write _ fun i same => by cases same; exact named yes
  cases Result.ok_injective add
  exact first

private theorem begun (run : Votes.new = .ok v) : Called P v := by
  rw [Votes.new] at run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  intro x hit
  simp at hit

/-- A read that asks for an input has found nothing yet, or this input. -/
private theorem asked {i : graph.Instance} {n : graph.Node} {guard}
    (run : inputs.participates f g i n guard = .ok (some true)) :
    ∃ r, f.references.val[n.val]? = some r ∧
      (r.resolution = .Pending ∨ r.resolution = .Missing ∨ r.resolution = .Parameter i) := by
  unfold inputs.participates at run
  obtain ⟨r,ref,run⟩ := returned run
  refine ⟨r,reference_iff.mp ref,?_⟩
  cases way : r.resolution with
  | Pending => exact .inl rfl
  | Missing => exact .inr (.inl rfl)
  | Parameter p =>
    by_cases own : p = i
    · exact .inr (.inr (by rw [own]))
    · simp [way,own] at run
  | _ => simp [way] at run

/-- The read from which an input comes. -/
def Asked (g : graph.Graph) (s : scope.Scopes) (f : Facts) (i : graph.Instance) (x : Input) :
    Prop :=
  ∃ l e site r, s.levels.val[i.val]? = some l ∧ x.first ∈ l.occurrences.val ∧
    g.nodes.val[x.first.val]? = some e ∧ e.term = .Read x.name ∧
    s.sites.val[x.first.val]? = some (some site) ∧ site.in_open = false ∧
    f.references.val[x.first.val]? = some r ∧
    (r.resolution = .Pending ∨ r.resolution = .Missing ∨ r.resolution = .Parameter i)

private theorem voted (f : «structure».Facts) (s : scope.Scopes) (i : graph.Instance)
    (runtime : Option Bool) {l} (level : s.levels.val[i.val]? = some l) :
    ∀ it v, (∀ n ∈ it.slice.val, n ∈ l.occurrences.val) → Called (Asked g s f i) v →
      Returns (Called (Asked g s f i)) (Facts.votes_loop it f g s i v runtime) := by
  apply Facts.votes_loop.fixpoint_induct f g s i runtime
    (motive := fun loop => ∀ it v, (∀ n ∈ it.slice.val, n ∈ l.occurrences.val) →
      Called (Asked g s f i) v → Returns (Called (Asked g s f i)) (loop it v))
  · frame_admissible
  intro loop ih it v inside h u run
  dsimp only at run
  obtain ⟨⟨o,next⟩,step,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨mem,same⟩ := next_mem step
    have here := inside n mem
    have later : ∀ n ∈ next.slice.val, n ∈ l.occurrences.val := by rw [same]; exact inside
    obtain ⟨e,node,run⟩ := returned run
    cases term : e.term <;> simp only [term] at run <;> try exact ih _ _ later h _ run
    obtain ⟨site,seen,run⟩ := returned run
    cases site with
    | none => exact ih _ _ later h _ run
    | some o =>
      dsimp only at run
      split at run
      · exact ih _ _ later h _ run
      next outside =>
      obtain ⟨guard,_,run⟩ := returned run
      obtain ⟨ok1,asks,run⟩ := returned run
      obtain ⟨⟨it2,b⟩,pick,run⟩ := returned run
      obtain ⟨ok2,second,run⟩ := returned run
      obtain ⟨ok3,third,run⟩ := returned run
      obtain ⟨_,add,run⟩ := returned run
      have stays : it2 = next := by cases runtime <;> cases Result.ok_injective pick <;> rfl
      subst it2
      refine ih _ _ later (recorded h (fun yes => ?_) add) _ run
      subst yes
      have two : ok2 = some true := by
        split at third
        · obtain ⟨b2,_,third⟩ := returned third
          cases b2 <;> simp at third
          exact third
        · simpa using third
      have one : ok1 = some true := by
        subst two
        cases b <;> simp at second
        exact second
      subst one
      obtain ⟨r,ref,kind⟩ := asked asks
      exact ⟨l,e,o,r,level,here,(Admit.expr_iff ..).mp node,term,site_iff.mp seen,
        by simpa using outside,ref,kind⟩

private theorem chosen_loop (i : scope.Index Usize) (v v1 v2)
    (held : ∀ x ∈ v.val, ∀ i, x.first = some i → P i) :
    ∀ it ys, (∀ y ∈ ys.val, P y) →
      Returns (fun zs => ∀ y ∈ zs.val, P y) (Votes.chosen_loop it i v v1 v2 ys) := by
  apply Votes.chosen_loop.fixpoint_induct i v v1 v2
    (motive := fun loop => ∀ it ys, (∀ y ∈ ys.val, P y) →
      Returns (fun zs => ∀ y ∈ zs.val, P y) (loop it ys))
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

/-- Every chosen input comes from such a read. -/
theorem chosen_asked {i : graph.Instance} {ys : alloc.vec.Vec Input}
    (run : Facts.votes f g s i = .ok v) (pick : Votes.chosen v = .ok ys) :
    ∀ y ∈ ys.val, Asked g s f i y := by
  rw [Facts.votes] at run
  obtain ⟨_,new,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨l,level,run⟩ := returned run
  obtain ⟨it,iter,run⟩ := returned run
  have all : it.slice.val = l.occurrences.val := by
    cases Result.ok_injective iter
    simp
  have h := voted f s i _ (level_iff.mp level) _ _ (by rw [all]; exact fun _ h => h)
    (begun new) _ run
  rw [Votes.chosen] at pick
  obtain ⟨_,_,pick⟩ := returned pick
  exact chosen_loop _ _ _ _ h _ _ (by simp) _ pick

end RustM4.Configured.SourceAnswering
