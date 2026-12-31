import Proofs.M4.SourceReachedSettlementStill
import Proofs.M4.SourceScheduledSettlementStart

/-! The solver starts with no excluded name in its facts, and every summary
starts without names. The first extension writes summaries, references and the
tables of the census only. -/

namespace RustM4.Configured.SourceReachedSettlement.Still

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root Lookup.Census
open katlang_kernel.«structure»

variable {z : scope.Scopes} {a : scope.Index Unit} {g : graph.Graph} {s : scope.Scopes}
  {x y : «structure».Facts}

set_option maxHeartbeats 800000 in
private theorem new_blank {i : graph.Instance} {x : Summary} (run : Summary.new g s i = .ok x) :
    x.inputs.val = [] ∧ x.undecided.val = [] := by
  unfold Summary.new at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨one,two⟩ := marker_kept run
      exact ⟨by rw [one]; rfl,by rw [two]; rfl⟩
    · cases Result.ok_injective run
      exact ⟨rfl,rfl⟩
  · cases Result.ok_injective run
    exact ⟨rfl,rfl⟩

private theorem opened_rows : ∀ v : alloc.vec.Vec Summary,
    (∀ x ∈ v.val, x.inputs.val = [] ∧ x.undecided.val = []) →
    Returns (fun p => ∀ x ∈ p.1.val, x.inputs.val = [] ∧ x.undecided.val = [])
      (Facts.extend_loop0 v g s) := by
  apply Facts.extend_loop0.fixpoint_induct g s
    (motive := fun loop => ∀ v, (∀ x ∈ v.val, x.inputs.val = [] ∧ x.undecided.val = []) →
      Returns (fun p => ∀ x ∈ p.1.val, x.inputs.val = [] ∧ x.undecided.val = []) (loop v))
  · frame_admissible
  intro loop ih v h p run
  dsimp only at run
  split at run
  · obtain ⟨x,made,run⟩ := returned run
    obtain ⟨w,push,run⟩ := returned run
    refine ih w ?_ _ run
    rw [Access.Root.appended push]
    intro y hit
    rcases List.mem_append.mp hit with hit | hit
    · exact h y hit
    · cases List.mem_singleton.mp hit
      exact new_blank made
  · cases Result.ok_injective run
    exact h

private theorem publish_loop (id : graph.Instance) :
    ∀ it x, Same z a x → Returns (Same z a) (Facts.publish_loop it x g s id) := by
  apply Facts.publish_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x, Same z a x → Returns (Same z a) (loop it x))
  · frame_admissible
  intro loop ih it x h y run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some m =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨answer,_,run⟩ := returned run
    cases answer with
    | none => exact ih _ _ h _ run
    | some first =>
      dsimp only at run
      split at run
      · obtain ⟨v,_,run⟩ := returned run
        exact ih _ {x with offers := v} h _ run
      exact ih _ _ h _ run

private theorem Same.publish {id} (h : Same z a x) (run : Facts.publish x g s id = .ok y) :
    Same z a y := by
  rw [Facts.publish] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact publish_loop id _ _ h _ run

private theorem recovery (id : graph.Instance) (ps : alloc.vec.Vec graph.Member) :
    ∀ x b i, Same z a x → Returns (fun y => Same z a y.1) (Facts.duplicates_loop0 x g s id ps b i) := by
  apply Facts.duplicates_loop0.fixpoint_induct g s id ps
    (motive := fun loop => ∀ x b i, Same z a x → Returns (fun y => Same z a y.1) (loop x b i))
  · frame_admissible
  intro loop ih x b i h y run
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih _ _ _ h _ run
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨first,_,run⟩ := returned run
      cases first with
      | none => exact ih _ _ _ h _ run
      | some a =>
        dsimp only at run
        split at run
        · obtain ⟨⟨_,k⟩,_,run⟩ := returned run
          exact ih {x with recovered := k} _ _ h _ run
        exact ih _ _ _ h _ run
  cases Result.ok_injective run
  exact h

private theorem publicEntries (id : graph.Instance) :
    ∀ it x, Same z a x → Returns (Same z a) (Facts.duplicates_loop1 it x g id) := by
  apply Facts.duplicates_loop1.fixpoint_induct g id
    (motive := fun loop => ∀ it x, Same z a x → Returns (Same z a) (loop it x))
  · frame_admissible
  intro loop ih it x h y run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some m =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨⟨_,k⟩,_,run⟩ := returned run
      exact ih _ {x with offered := k} h _ run
    exact ih _ _ h _ run

private theorem Same.duplicates {id} (h : Same z a x)
    (call : Facts.duplicates x g s id = .ok y) : Same z a y := by
  rw [Facts.duplicates] at call
  obtain ⟨b,_,call⟩ := returned call
  obtain ⟨⟨v,j,flag⟩,check,call⟩ := returned call
  have first := recovery id b.properties _ _ _ h _ check
  cases flag with
  | false => cases Result.ok_injective call; exact first
  | true =>
    obtain ⟨it,_,call⟩ := returned call
    exact publicEntries j it v first _ call

private theorem armEntries (id : graph.Instance) :
    ∀ it x, Same z a x → Returns (Same z a) (Facts.census_loop it x g id) := by
  apply Facts.census_loop.fixpoint_induct g id
    (motive := fun loop => ∀ it x, Same z a x → Returns (Same z a) (loop it x))
  · frame_admissible
  intro loop ih it x h y run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some m =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,k⟩,_,run⟩ := returned run
    exact ih _ {x with branch_names := k} h _ run

private theorem collected (id : graph.Instance) :
    ∀ it x, Same z a x → Returns (Same z a) (Facts.collect_candidates_loop it x g s id) := by
  apply Facts.collect_candidates_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x, Same z a x → Returns (Same z a) (loop it x))
  · frame_admissible
  intro loop ih it x h y run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨e,_,run⟩ := returned run
    cases term : e.term <;> simp only [term] at run <;> try exact ih _ _ h _ run
    obtain ⟨site,_,run⟩ := returned run
    cases site with
    | none => exact ih _ _ h _ run
    | some o =>
      dsimp only at run
      split at run
      · exact ih _ _ h _ run
      obtain ⟨⟨_,k⟩,_,run⟩ := returned run
      exact ih _ {x with candidates := k} h _ run

private theorem Same.collect {id} (h : Same z a x)
    (call : Facts.collect_candidates x g s id = .ok y) : Same z a y := by
  rw [Facts.collect_candidates] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact collected id _ _ h _ call

private theorem Same.census {id} (h : Same z a x) (call : Facts.census x g s id = .ok y) :
    Same z a y := by
  rw [Facts.census] at call
  obtain ⟨u,dups,call⟩ := returned call
  have first := h.duplicates dups
  obtain ⟨l,_,call⟩ := returned call
  generalize l.ingress = tag at call
  rcases tag with _|k
  case some =>
    cases k
    case Arm family _ =>
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨v,step,call⟩ := returned call
      have second := armEntries family _ _ first _ step
      obtain ⟨_,_,call⟩ := returned call
      split at call
      · exact second.collect call
      cases Result.ok_injective call
      exact second
    all_goals
      obtain ⟨_,_,call⟩ := returned call
      split at call
      · exact first.collect call
      cases Result.ok_injective call
      exact first
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact first.collect call
  cases Result.ok_injective call
  exact first

private theorem enrolled (v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13
    known) : ∀ it x, Same z a x → Returns (Same z a)
      (Facts.extend_loop2 it x v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13
        known) := by
  apply Facts.extend_loop2.fixpoint_induct v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11
      i3 i4 i5 i6 v12 v13 known
    (motive := fun loop => ∀ it x, Same z a x → Returns (Same z a) (loop it x))
  · frame_admissible
  intro loop ih it x h y run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨w,init,run⟩ := returned run
    have first : Same z a w := by
      split at init
      · obtain ⟨_,made,init⟩ := returned init
        obtain ⟨⟨_,_⟩,write,init⟩ := returned init
        cases Result.ok_injective init
        obtain ⟨one,two⟩ := new_blank made
        exact h.write write _ ⟨by simp [one],by simp [two]⟩
      cases Result.ok_injective init
      exact h
    obtain ⟨_,step,run⟩ := returned run
    obtain ⟨_,offers,run⟩ := returned run
    exact ih _ _ ((first.census step).publish offers) _ run

/-- The first extension excludes no name and keeps no name of a body. -/
theorem extended {p : prelude.Prelude} (start : Facts.empty p = .ok x)
    (call : Facts.extend x g s = .ok y) : y.absent.entries.val = [] ∧ Brief z y := by
  have blank : x.absent.entries.val = [] ∧ x.summaries.val = [] := by
    obtain ⟨u,one,_,size,_⟩ := Ownership.empty Unit
    obtain ⟨v,two,_⟩ := Ownership.empty graph.Member
    unfold Facts.empty at start
    simp only [one,two,bind_ok] at start
    obtain ⟨offers,_,start⟩ := returned start
    cases Result.ok_injective start
    exact ⟨by simpa using size,rfl⟩
  rw [Facts.extend] at call
  obtain ⟨⟨v,_,_,_,_,_,_,_,_,_⟩,rows,call⟩ := returned call
  have none := opened_rows x.summaries (by simp [blank.2]) _ rows
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨w,both,call⟩ := returned call
  have brief : ∀ {u : «structure».Facts}, u.absent = x.absent → u.summaries = v →
      Same z x.absent u := fun {u} one two => ⟨one,fun i y hit => by
    rw [two] at hit
    obtain ⟨a,b⟩ := none y (List.mem_of_getElem? hit)
    exact ⟨by simp [a],by simp [b]⟩⟩
  have held : Same z x.absent w := by
    split at both
    · obtain ⟨_,top,math⟩ := returned both
      have first := fun h => Same.publish (z := z) (a := x.absent) h top
      exact (first (brief rfl rfl)).publish math
    cases Result.ok_injective both
    exact brief rfl rfl
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨one,two⟩ := enrolled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held _ call
  exact ⟨by rw [one]; exact blank.1,two⟩

end RustM4.Configured.SourceReachedSettlement.Still
