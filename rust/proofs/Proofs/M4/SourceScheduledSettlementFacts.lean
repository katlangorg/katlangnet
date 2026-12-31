import Proofs.M4.ExtentKeys
import Proofs.M4.SourceScheduledSettlementEntry
import Proofs.M4.SourceScheduledSettlementSteps

/-! The first extension writes one summary for every body and one blank
reference for every expression. Publication and the census then add names
and indexes only. So the first facts keep every handle inside its table,
and the table of providers and the table of answers are still empty. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root Lookup.Census
open katlang_kernel.«structure»

variable {g : graph.Graph} {s : scope.Scopes} {d : Nat} {x y z : Facts}

/-- Publication and the census keep the two tables of handles. -/
structure Laid (g : graph.Graph) (x y : Facts) : Prop where
  summaries : y.summaries = x.summaries
  references : y.references = x.references
  tables : y.offers.provided = x.offers.provided ∧ y.offers.answers = x.offers.answers
  room : y.offers.declaring.val.length = x.offers.declaring.val.length
  declaring : (∀ v ∈ x.offers.declaring.val, ∀ i ∈ v.val, i.val < g.bodies.val.length) →
    ∀ v ∈ y.offers.declaring.val, ∀ i ∈ v.val, i.val < g.bodies.val.length
  published : (∀ m ∈ x.offered.entries.val, m.val < g.members.val.length) →
    ∀ m ∈ y.offered.entries.val, m.val < g.members.val.length

theorem Laid.refl (x : Facts) : Laid g x x := ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,id,id⟩

theorem Laid.trans (h : Laid g x y) (r : Laid g y z) : Laid g x z :=
  ⟨r.summaries.trans h.summaries,r.references.trans h.references,
    ⟨r.tables.1.trans h.tables.1,r.tables.2.trans h.tables.2⟩,r.room.trans h.room,
    fun p => r.declaring (h.declaring p),fun p => r.published (h.published p)⟩

private theorem declared {o u : opens.Offers} {k : graph.Name} {i : graph.Instance}
    (low : i.val < g.bodies.val.length) (run : opens.Offers.declare o k i = .ok u) :
    u.declaring.val.length = o.declaring.val.length ∧
      ((∀ v ∈ o.declaring.val, ∀ i ∈ v.val, i.val < g.bodies.val.length) →
        ∀ v ∈ u.declaring.val, ∀ i ∈ v.val, i.val < g.bodies.val.length) := by
  have get : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec graph.Instance)) o.declaring.slice k =
        .ok (o.declaring.val[k.val]?,o.declaring.slice.set_opt k) := RustM3.update _ _
  rw [opens.Offers.declare] at run
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get] at run
  cases read : o.declaring.val[k.val]? with
  | none =>
    rw [read] at run
    simp at run
  | some list =>
    rw [read] at run
    obtain ⟨more,push,run⟩ := returned run
    obtain rfl : u = {o with declaring := RustM3.write o.declaring k more} := by
      cases Result.ok_injective run
      rfl
    refine ⟨by simp [RustM3.write_val],fun all v hit => ?_⟩
    simp only [RustM3.write_val] at hit
    rcases List.mem_or_eq_of_mem_set hit with old | rfl
    · exact all v old
    intro j mem
    rw [appended push] at mem
    rcases List.mem_append.mp mem with old | new
    · exact all list (List.mem_of_getElem? read) j old
    cases List.mem_singleton.mp new
    exact low

private theorem publish_loop {id : graph.Instance} (low : id.val < g.bodies.val.length) :
    ∀ it x, Returns (fun y => Laid g x y) (Facts.publish_loop it x g s id) := by
  apply Facts.publish_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x, Returns (fun y => Laid g x y) (loop it x))
  · frame_admissible
  · intro loop ih it x y run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .refl x
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨answer,_,run⟩ := returned run
      cases answer with
      | none => exact ih _ _ _ run
      | some first =>
        dsimp only at run
        split at run
        · obtain ⟨v,put,run⟩ := returned run
          obtain ⟨room,all⟩ := declared low put
          exact Laid.trans (y := {x with offers := v})
            ⟨rfl,rfl,declared_offers put,room,all,_root_.id⟩ (ih _ _ _ run)
        exact ih _ _ _ run

theorem published_laid {id} (run : Facts.publish x g s id = .ok y) : Laid g x y := by
  rw [Facts.publish] at run
  obtain ⟨a,read,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact publish_loop (List.getElem?_eq_some_iff.mp ((Admit.body_iff ..).mp read)).choose _ _ _ run

private theorem inserted {α : Type} {t u : scope.Index α} {i j : Usize} {v : α} {b : Bool}
    (run : scope.Index.insert t i j v = .ok (b,u)) :
    ∀ e ∈ u.entries.val, e ∈ t.entries.val ∨ e = v := by
  rw [scope.Index.insert] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨⟨_,fresh⟩,_⟩,_,run⟩ := returned run
  cases fresh with
  | false =>
    cases Result.ok_injective run
    exact fun e hit => .inl hit
  | true =>
    obtain ⟨w,push,run⟩ := returned run
    cases Result.ok_injective run
    intro e hit
    change e ∈ w.val at hit
    rw [appended push] at hit
    simpa using hit

private theorem recovery (id : graph.Instance) (ps : alloc.vec.Vec graph.Member) :
    ∀ x b i, Returns (fun y => Laid g x y.1) (Facts.duplicates_loop0 x g s id ps b i) := by
  apply Facts.duplicates_loop0.fixpoint_induct g s id ps
    (motive := fun loop => ∀ x b i, Returns (fun y => Laid g x y.1) (loop x b i))
  · frame_admissible
  · intro loop ih x b i y run
    dsimp only at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨o,_,run⟩ := returned run
      cases o with
      | none => exact ih _ _ _ _ run
      | some m =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨first,_,run⟩ := returned run
        cases first with
        | none => exact ih _ _ _ _ run
        | some a =>
          dsimp only at run
          split at run
          · obtain ⟨⟨_,k⟩,_,run⟩ := returned run
            exact Laid.trans (y := {x with recovered := k})
              ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,_root_.id,_root_.id⟩ (ih _ _ _ _ run)
          exact ih _ _ _ _ run
    cases Result.ok_injective run
    exact .refl x

private theorem publicEntries (id : graph.Instance) :
    ∀ it x, Returns (fun y => Laid g x y) (Facts.duplicates_loop1 it x g id) := by
  apply Facts.duplicates_loop1.fixpoint_induct g id
    (motive := fun loop => ∀ it x, Returns (fun y => Laid g x y) (loop it x))
  · frame_admissible
  · intro loop ih it x y run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .refl x
    | some m =>
      obtain ⟨_,read,run⟩ := returned run
      split at run
      · obtain ⟨⟨_,k⟩,write,run⟩ := returned run
        refine Laid.trans (y := {x with offered := k})
          ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,_root_.id,fun all e hit => ?_⟩ (ih _ _ _ run)
        rcases inserted write e hit with old | rfl
        · exact all e old
        exact (List.getElem?_eq_some_iff.mp ((Admit.property_iff ..).mp read)).choose
      exact ih _ _ _ run

private theorem duplicates_laid {id} (call : Facts.duplicates x g s id = .ok y) : Laid g x y := by
  rw [Facts.duplicates] at call
  obtain ⟨a,_,call⟩ := returned call
  obtain ⟨⟨v,j,flag⟩,check,call⟩ := returned call
  have first := recovery id a.properties _ _ _ _ check
  cases flag with
  | false => cases Result.ok_injective call; exact first
  | true =>
    obtain ⟨it,_,call⟩ := returned call
    exact first.trans (publicEntries j it v _ call)

private theorem armEntries (id : graph.Instance) :
    ∀ it x, Returns (fun y => Laid g x y) (Facts.census_loop it x g id) := by
  apply Facts.census_loop.fixpoint_induct g id
    (motive := fun loop => ∀ it x, Returns (fun y => Laid g x y) (loop it x))
  · frame_admissible
  · intro loop ih it x y run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .refl x
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,k⟩,_,run⟩ := returned run
      exact Laid.trans (y := {x with branch_names := k})
        ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,_root_.id,_root_.id⟩ (ih _ _ _ run)

private theorem collected (id : graph.Instance) :
    ∀ it x, Returns (fun y => Laid g x y) (Facts.collect_candidates_loop it x g s id) := by
  apply Facts.collect_candidates_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x, Returns (fun y => Laid g x y) (loop it x))
  · frame_admissible
  · intro loop ih it x y run
    dsimp only at run
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact .refl x
    | some n =>
      obtain ⟨e,_,run⟩ := returned run
      generalize e.term = term at run
      cases term <;> try exact ih _ _ _ run
      obtain ⟨site,_,run⟩ := returned run
      cases site with
      | none => exact ih _ _ _ run
      | some here =>
        dsimp only at run
        split at run
        · exact ih _ _ _ run
        obtain ⟨⟨_,k⟩,_,run⟩ := returned run
        exact Laid.trans (y := {x with candidates := k})
          ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,_root_.id,_root_.id⟩ (ih _ _ _ run)

private theorem consider {id} (call : Facts.collect_candidates x g s id = .ok y) :
    Laid g x y := by
  rw [Facts.collect_candidates] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact collected id _ _ _ call

theorem census_laid {id} (call : Facts.census x g s id = .ok y) : Laid g x y := by
  rw [Facts.census] at call
  obtain ⟨u,dups,call⟩ := returned call
  have first := duplicates_laid dups
  obtain ⟨l,_,call⟩ := returned call
  generalize l.ingress = tag at call
  rcases tag with _|k
  case some =>
    cases k
    case Arm family _ =>
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨v,step,call⟩ := returned call
      have second := first.trans (armEntries family _ _ _ step)
      obtain ⟨_,_,call⟩ := returned call
      split at call
      · exact second.trans (consider call)
      cases Result.ok_injective call
      exact second
    all_goals
      obtain ⟨_,_,call⟩ := returned call
      split at call
      · exact first.trans (consider call)
      cases Result.ok_injective call
      exact first
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact first.trans (consider call)
  cases Result.ok_injective call
  exact first

end RustM4.Configured.SourceScheduledSettlement
