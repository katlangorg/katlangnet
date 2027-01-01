import Proofs.M4.SourceAnsweringSound
import Proofs.M4.SourceScheduledSettlementFacts
import Proofs.M4.SourceReachedSettlementBlank
import Proofs.M4.DeclaredTable

/-! The first facts satisfy the invariant of the solver. Every table that the
solver fills is still empty. A body that waits for a reference declares no
member, and its row has no grace marker. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure»
open SourceScheduledSettlement (Laid published_laid census_laid)

variable {g : graph.Graph} {s : scope.Scopes} {f x : Facts} {b : graph.Instance}
  {n : graph.Node} {p : prelude.Prelude} {entry : Option graph.Instance}

/-- A summary before the first round. -/
private structure New (g : graph.Graph) (s : scope.Scopes) (b : graph.Instance) (a : Summary) :
    Prop where
  providers : a.providers.val = []
  row : lone_row g s b = .ok a.row
  input : a.has_input = false
  direct : a.direct = .Pending ∨ a.direct = .Known b
  bare : a.direct = .Pending → a.transparent = true ∧ a.row.isSome = true ∧
    unbraced g b = .ok true

set_option maxHeartbeats 800000 in
private theorem new_summary {a : Summary} (run : Summary.new g s b = .ok a) : New g s b a := by
  unfold Summary.new at run
  obtain ⟨row,found,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨clear,open_,run⟩ := returned run
  obtain ⟨surface,wait,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have direct : (surface = .Pending ∨ surface = .Known b) ∧
      (surface = .Pending → clear = true ∧ row.isSome = true ∧ unbraced g b = .ok true) := by
    split at wait
    next yes =>
      cases Result.ok_injective wait
      refine ⟨.inl rfl,fun _ => ⟨yes,?_⟩⟩
      split at open_
      next some_ => exact ⟨some_,yes ▸ open_⟩
      · cases Result.ok_injective open_
        cases yes
    · cases Result.ok_injective wait
      exact ⟨.inr rfl,nofun⟩
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run
    · unfold Summary.keep_marker at run
      cases Result.ok_injective run
      exact ⟨rfl,found,rfl,.inr rfl,nofun⟩
    · cases Result.ok_injective run
      exact ⟨rfl,found,rfl,direct.1,direct.2⟩
  · cases Result.ok_injective run
    exact ⟨rfl,found,rfl,direct.1,direct.2⟩

private theorem new_summaries (g : graph.Graph) (s : scope.Scopes) :
    ∀ v : alloc.vec.Vec Summary,
      (∀ (b : graph.Instance) a, v.val[b.val]? = some a → New g s b a) →
      Returns (fun p => (∀ (b : graph.Instance) a, p.1.val[b.val]? = some a → New g s b a) ∧
        p.2 = (g.levels,g.next_identity,g.names,g.nodes,g.rows,g.links,g.patterns,g.bodies,
          g.members)) (Facts.extend_loop0 v g s) := by
  apply Facts.extend_loop0.fixpoint_induct g s
    (motive := fun loop => ∀ v : alloc.vec.Vec Summary,
      (∀ (b : graph.Instance) a, v.val[b.val]? = some a → New g s b a) →
      Returns (fun p => (∀ (b : graph.Instance) a, p.1.val[b.val]? = some a → New g s b a) ∧
        p.2 = (g.levels,g.next_identity,g.names,g.nodes,g.rows,g.links,g.patterns,g.bodies,
          g.members)) (loop v))
  · frame_admissible
  intro loop ih v h p run
  dsimp only at run
  split at run
  · obtain ⟨x,made,run⟩ := returned run
    obtain ⟨w,push,run⟩ := returned run
    refine ih w ?_ _ run
    intro b a read
    rw [appended push,List.getElem?_append] at read
    split at read
    · exact h b a read
    next late =>
      have here := (List.getElem?_eq_some_iff.mp read).1
      simp only [List.length_singleton] at here
      have eq : b = alloc.vec.Vec.len v := UScalar.eq_of_val_eq (by
        simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length]
        omega)
      subst eq
      have : x = a := by simpa using read
      exact this ▸ new_summary made
  · cases Result.ok_injective run
    exact ⟨h,rfl⟩

private theorem new_references (nodes : alloc.vec.Vec graph.Expression) :
    ∀ v : alloc.vec.Vec Reference, (∀ r ∈ v.val, r.open = .Pending) →
      Returns (fun w => ∀ r ∈ w.val, r.open = .Pending) (Facts.extend_loop1 v nodes) := by
  apply Facts.extend_loop1.fixpoint_induct nodes
    (motive := fun loop => ∀ v : alloc.vec.Vec Reference, (∀ r ∈ v.val, r.open = .Pending) →
      Returns (fun w => ∀ r ∈ w.val, r.open = .Pending) (loop v))
  · frame_admissible
  intro loop ih v h p run
  dsimp only at run
  split at run
  · obtain ⟨x,made,run⟩ := returned run
    obtain ⟨w,push,run⟩ := returned run
    refine ih w ?_ _ run
    rw [appended push]
    intro r hit
    rcases List.mem_append.mp hit with hit | hit
    · exact h r hit
    · cases List.mem_singleton.mp hit
      unfold Reference.initial at made
      cases Result.ok_injective made
      rfl
  · cases Result.ok_injective run
    exact h

private theorem enrolled (v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13) :
    ∀ it x, Returns (Laid ⟨v,i,n,v1,v2,v3,v4,v5,v6⟩ x)
      (Facts.extend_loop2 it x v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11 i3 i4 i5 i6 v12 v13
        0#usize) := by
  apply Facts.extend_loop2.fixpoint_induct v i n v1 v2 v3 v4 v5 v6 v7 v8 i1 i2 v9 v10 v11
      i3 i4 i5 i6 v12 v13 0#usize
    (motive := fun loop => ∀ it x, Returns (Laid ⟨v,i,n,v1,v2,v3,v4,v5,v6⟩ x) (loop it x))
  · frame_admissible
  intro loop ih it x y run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .refl x
  | some id =>
    have first : ¬id < 0#usize := by simp [UScalar.lt_equiv]
    obtain ⟨_,init,run⟩ := returned run
    rw [ite_eq_right first] at init
    cases Result.ok_injective init
    obtain ⟨_,step,run⟩ := returned run
    obtain ⟨_,offers,run⟩ := returned run
    exact (census_laid step).trans ((published_laid offers).trans (ih _ _ _ run))

/-- The row of a reference has no grace marker. -/
private theorem lone_plain {e : graph.Expression} (run : lone_row g s b = .ok (some n))
    (read : g.nodes.val[n.val]? = some e) : ∀ o l r, e.term ≠ .Grace o l r := by
  unfold lone_row at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
  dsimp only at run
  split at run
  · cases Result.ok_injective run
  split at run
  · cases Result.ok_injective run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run
  | some row =>
    obtain ⟨w,_,run⟩ := returned run
    obtain ⟨e',look,run⟩ := returned run
    obtain ⟨yes,refer,run⟩ := returned run
    split at run
    case isFalse => cases Result.ok_injective run
    next flag =>
      cases Result.ok_injective run
      cases Option.some.inj (((Admit.expr_iff g n e').mp look).symm.trans read)
      intro o l r eq
      rw [eq,flag] at refer
      unfold referring at refer
      cases Result.ok_injective refer

private theorem vacant {α : Type} {t : scope.Index α} {i j : Usize} {v : α}
    (empty : t.entries.val = []) : ¬Entry t i j v := by
  rintro ⟨_,_,_,_,_,hit⟩
  simp [empty] at hit

/-- The invariant holds before the first round. -/
theorem first_sound (source : Completion.ScopeOrigins g p entry s) (tables : Aligned s.properties)
    (indexed : Lookup.Indexed g s)
    (slots : Lookup.Census.DistinctSlots g (Lookup.Census.owners p s))
    (start : Facts.empty p = .ok f) (call : Facts.extend f g s = .ok x) :
    Sound g s (world g s x) x := by
  have keys := Lookup.Census.extended start call
  have init := Lookup.Census.Keys.fresh start
  have blank := Lookup.Census.initial_offers start call
  have none_ : x.absent.entries.val = [] :=
    (SourceReachedSettlement.Still.extended (z := s) start call).1
  have names := fun n inside =>
    Lookup.Census.declared_names (n := n) source tables slots start call inside
  have empty : f.summaries.val = [] := List.length_eq_zero_iff.mp init.size
  have free : f.references.val = [] ∧ f.offers.declaring.val = [] := by
    unfold Facts.empty at start
    obtain ⟨_,_,start⟩ := returned start
    obtain ⟨_,_,start⟩ := returned start
    obtain ⟨offers,build,start⟩ := returned start
    unfold opens.Offers.new at build
    obtain ⟨_,_,build⟩ := returned build
    obtain ⟨_,_,build⟩ := returned build
    cases Result.ok_injective build
    cases Result.ok_injective start
    exact ⟨rfl,rfl⟩
  have zero : alloc.vec.Vec.len f.summaries = 0#usize := UScalar.eq_of_val_eq (by simp [empty])
  rw [Facts.extend] at call
  obtain ⟨⟨v,rest⟩,place,call⟩ := returned call
  obtain ⟨sums,same⟩ := new_summaries g s _ (by simp [empty]) _ place
  cases same
  obtain ⟨refs,blanks,call⟩ := returned call
  have opens_ := new_references g.nodes _ (by simp [free.1]) _ blanks
  obtain ⟨offers,grow,call⟩ := returned call
  obtain ⟨u,extend,space⟩ := Configured.Idle.offer_table g free.2
  cases Result.ok_injective (extend.symm.trans grow)
  simp only [zero,ite_true] at call
  obtain ⟨z,both,call⟩ := returned call
  obtain ⟨_,top,math⟩ := returned both
  obtain ⟨_,_,call⟩ := returned call
  have laid := ((published_laid top).trans (published_laid math)).trans
    (enrolled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call)
  have sums : ∀ (b : graph.Instance) a, x.summaries.val[b.val]? = some a → New g s b a := by
    rw [laid.summaries]
    exact sums
  have size : x.offers.declaring.val.length = g.names.words.val.length := by
    rw [laid.room]
    exact space.size
  have bare : ∀ {b : graph.Instance} {a}, x.summaries.val[b.val]? = some a →
      Lookup.keys a = [] := fun read => by simp [Lookup.keys,(sums _ _ read).providers]
  exact {
    ready := ⟨tables,indexed,keys.offered,fun n v read => by
      have inside := (List.getElem?_eq_some_iff.mp read).1
      rw [size] at inside
      obtain ⟨v',again,once,all⟩ := names n inside
      cases Option.some.inj (read.symm.trans again)
      exact ⟨once,all⟩⟩
    same := rfl
    provided := keys.provided
    absent := keys.absent
    answers := keys.answers
    lists := fun i a read => by
      rw [bare read]
      exact ⟨.nil,fun k => ⟨fun hit => (vacant blank.2.1 hit).elim,nofun⟩⟩
    sure := fun i n r hit => (vacant blank.2.2 hit).elim
    bare := fun b a read wait => by
      have new := sums b a read
      obtain ⟨clear,some_,lone⟩ := new.bare wait
      refine ⟨clear,new.input,?_,some_⟩
      have nobody : ∀ n m, ¬Entry s.properties b n m := by
        intro n m hit
        obtain ⟨_,_,y,body,mem⟩ := Lookup.indexed_slots source hit
        unfold unbraced at lone
        obtain ⟨y',again,lone⟩ := returned lone
        cases Option.some.inj (((Admit.body_iff g b y').mp again).symm.trans body)
        split at lone
        · cases Result.ok_injective lone
        dsimp only at lone
        split at lone
        case isFalse => cases Result.ok_injective lone
        obtain ⟨e,is,lone⟩ := returned lone
        split at lone
        case isFalse => cases Result.ok_injective lone
        next yes =>
          rw [yes,alloc.vec.Vec.is_empty] at is
          have none_ : y.properties.val = [] := by simpa using Result.ok_injective is
          rw [none_] at mem
          cases mem
      rintro pub n m (⟨_,q,_,hit,_⟩ | ⟨_,hit⟩)
      · exact nobody n q hit
      · exact nobody n m hit
    own := fun b a read _ => (sums b a read).direct
    plain := fun b a n e read row at_ => lone_plain (row ▸ (sums b a read).row) at_
    opened := fun i _ t _ r read live => by
      rw [laid.references] at read
      exact (live (opens_ r (List.mem_of_getElem? read))).elim
    reached := fun i a read k mem => by
      rw [bare read] at mem
      cases mem
    covered := fun i n hit => (vacant none_ hit).elim }

end RustM4.Configured.SourceAnswering
