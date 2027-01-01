import Proofs.M4.SourceLocatingOrder
import Proofs.M4.SourceScheduledSettlementStart

/-! The first extension writes summaries without an input or an occurrence, and
references without a resolution. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root Lookup.Census
open katlang_kernel.«structure»

variable {g : graph.Graph} {s : scope.Scopes} {x y : «structure».Facts}

/-- A summary that holds no handle yet. -/
private def Bare (x : Summary) : Prop := x.detected.val = [] ∧ x.inputs.val = []

/-- A reference that holds no handle yet. -/
private def Unread (r : Reference) : Prop := r.resolution = .Unused ∧ r.open = .Pending

/-- Nothing is recorded yet. -/
private def Blank (f : «structure».Facts) : Prop :=
  (∀ x ∈ f.summaries.val, Bare x) ∧ ∀ r ∈ f.references.val, Unread r

private theorem Blank.write {i : graph.Instance} {f : «structure».Facts} {x back} (h : Blank f)
    (run : Facts.edit f i = .ok (x,back)) (v : Summary) (none : Bare v) : Blank (back v) := by
  rw [(SourceScheduledRewriting.edited_at run).2]
  refine ⟨fun y hit => ?_,h.2⟩
  change y ∈ (RustM3.write f.summaries i v).val at hit
  rw [RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with hit | rfl
  · exact h.1 y hit
  · exact none

set_option maxHeartbeats 800000 in
private theorem new_blank {i : graph.Instance} {x : Summary} (run : Summary.new g s i = .ok x) :
    Bare x := by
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
    · cases Result.ok_injective run
      exact ⟨rfl,rfl⟩
    · cases Result.ok_injective run
      exact ⟨rfl,rfl⟩
  · cases Result.ok_injective run
    exact ⟨rfl,rfl⟩

private theorem opened_rows : ∀ v : alloc.vec.Vec Summary,
    (∀ x ∈ v.val, Bare x) →
    Returns (fun p => (∀ x ∈ p.1.val, Bare x) ∧ p.2 =
        (g.levels,g.next_identity,g.names,
      g.nodes,g.rows,g.links,g.patterns,g.bodies,g.members)) (Facts.extend_loop0 v g s) := by
  apply Facts.extend_loop0.fixpoint_induct g s
    (motive := fun loop => ∀ v, (∀ x ∈ v.val, Bare x) →
      Returns (fun p => (∀ x ∈ p.1.val, Bare x) ∧ p.2 =
          (g.levels,g.next_identity,g.names,
        g.nodes,g.rows,g.links,g.patterns,g.bodies,g.members)) (loop v))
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
    exact ⟨h,rfl⟩

private theorem publish_loop (id : graph.Instance) :
    ∀ it x, Blank x → Returns Blank (Facts.publish_loop it x g s id) := by
  apply Facts.publish_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x, Blank x → Returns Blank (loop it x))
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

private theorem Blank.publish {id} (h : Blank x) (run : Facts.publish x g s id = .ok y) :
    Blank y := by
  rw [Facts.publish] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact publish_loop id _ _ h _ run

private theorem recovery (id : graph.Instance) (ps : alloc.vec.Vec graph.Member) :
    ∀ x b i, Blank x → Returns (fun y => Blank y.1) (Facts.duplicates_loop0 x g s id ps b i) := by
  apply Facts.duplicates_loop0.fixpoint_induct g s id ps
    (motive := fun loop => ∀ x b i, Blank x → Returns (fun y => Blank y.1) (loop x b i))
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
    ∀ it x, Blank x → Returns Blank (Facts.duplicates_loop1 it x g id) := by
  apply Facts.duplicates_loop1.fixpoint_induct g id
    (motive := fun loop => ∀ it x, Blank x → Returns Blank (loop it x))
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

private theorem Blank.duplicates {id} (h : Blank x)
    (call : Facts.duplicates x g s id = .ok y) : Blank y := by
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
    ∀ it x, Blank x → Returns Blank (Facts.census_loop it x g id) := by
  apply Facts.census_loop.fixpoint_induct g id
    (motive := fun loop => ∀ it x, Blank x → Returns Blank (loop it x))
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
    ∀ it x, Blank x → Returns Blank (Facts.collect_candidates_loop it x g s id) := by
  apply Facts.collect_candidates_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x, Blank x → Returns Blank (loop it x))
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

private theorem Blank.collect {id} (h : Blank x)
    (call : Facts.collect_candidates x g s id = .ok y) : Blank y := by
  rw [Facts.collect_candidates] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact collected id _ _ h _ call

private theorem Blank.census {id} (h : Blank x) (call : Facts.census x g s id = .ok y) :
    Blank y := by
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
    known) : ∀ it x, Blank x → Returns (Blank)
      (Facts.extend_loop2 it x v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13
        known) := by
  apply Facts.extend_loop2.fixpoint_induct v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11
      i3 i4 i5 i6 v12 v13 known
    (motive := fun loop => ∀ it x, Blank x →
      Returns (Blank) (loop it x))
  · frame_admissible
  intro loop ih it x h y run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some id =>
    obtain ⟨w,init,run⟩ := returned run
    have first : Blank w := by
      split at init
      · obtain ⟨_,made,init⟩ := returned init
        obtain ⟨⟨_,_⟩,write,init⟩ := returned init
        cases Result.ok_injective init
        exact h.write write _ (new_blank made)
      cases Result.ok_injective init
      exact h
    obtain ⟨_,step,run⟩ := returned run
    obtain ⟨_,offers,run⟩ := returned run
    exact ih _ _ ((first.census step).publish offers) _ run

private theorem unread_rows (v1 : alloc.vec.Vec graph.Expression) :
    ∀ v : alloc.vec.Vec Reference, (∀ r ∈ v.val, Unread r) →
      Returns (fun w => ∀ r ∈ w.val, Unread r) (Facts.extend_loop1 v v1) := by
  apply Facts.extend_loop1.fixpoint_induct v1
    (motive := fun loop => ∀ v, (∀ r ∈ v.val, Unread r) →
      Returns (fun w => ∀ r ∈ w.val, Unread r) (loop v))
  · frame_admissible
  intro loop ih v h w run
  dsimp only at run
  split at run
  · obtain ⟨_,new,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    refine ih _ ?_ _ run
    rw [Access.Root.appended push]
    intro r hit
    rcases List.mem_append.mp hit with hit | hit
    · exact h r hit
    · cases List.mem_singleton.mp hit
      cases Result.ok_injective new
      exact ⟨rfl,rfl⟩
  · cases Result.ok_injective run
    exact h

/-- The first extension records nothing. -/
private theorem blanks {p : prelude.Prelude} (start : Facts.empty p = .ok x)
    (call : Facts.extend x g s = .ok y) : Blank y := by
  have blank : x.summaries.val = [] ∧ x.references.val = [] := by
    obtain ⟨u,one,_⟩ := Ownership.empty Unit
    obtain ⟨v,two,_⟩ := Ownership.empty graph.Member
    unfold Facts.empty at start
    simp only [one,two,bind_ok] at start
    obtain ⟨offers,_,start⟩ := returned start
    cases Result.ok_injective start
    exact ⟨rfl,rfl⟩
  rw [Facts.extend] at call
  obtain ⟨⟨v,rest⟩,rows,call⟩ := returned call
  obtain ⟨none,same⟩ := opened_rows x.summaries (by simp [blank.1]) _ rows
  cases same
  obtain ⟨v8,lines,call⟩ := returned call
  have unread := unread_rows _ x.references (by simp [blank.2]) _ lines
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨w,both,call⟩ := returned call
  have brief : ∀ {u : «structure».Facts}, u.summaries = v → u.references = v8 → Blank u :=
    fun {u} two three => ⟨fun y hit => none y (two ▸ hit),fun r hit => unread r (three ▸ hit)⟩
  have held : Blank w := by
    split at both
    · obtain ⟨_,top,math⟩ := returned both
      have first := fun h => Blank.publish h top
      exact (first (brief rfl rfl)).publish math
    cases Result.ok_injective both
    exact brief rfl rfl
  obtain ⟨_,_,call⟩ := returned call
  exact enrolled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held _ call

/-- The facts of the first extension keep every stored handle. -/
theorem first_lodged {p : prelude.Prelude} (start : Facts.empty p = .ok x)
    (call : Facts.extend x g s = .ok y) (size : y.summaries.val.length = g.bodies.val.length)
    (none : y.offers.answers.entries.val = []) : Lodged g y := by
  obtain ⟨bare,unread⟩ := blanks start call
  refine ⟨size,fun v hit => ?_,fun r hit => ?_,fun r hit => ?_,fun r hit => ?_⟩
  · obtain ⟨one,two⟩ := bare v hit
    exact ⟨by simp [one],by simp [two]⟩
  · rw [(unread r hit).1]
    trivial
  · intro n same
    rw [(unread r hit).2] at same
    cases same
  · rw [none] at hit
    cases hit

end RustM4.Configured.SourceLocating
