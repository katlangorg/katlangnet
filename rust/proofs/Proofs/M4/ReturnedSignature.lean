import Proofs.M4.ReadAgenda
import Proofs.M4.SignatureRows
import Proofs.M4.RootReturns

/-! No caller-supplied parameter tree or index capacity is needed for
a saved table. A successful insertion at a missing name entails room.
Reading the cursor backwards then reconstructs the pattern expansion
whose distinct binders populated the actual bucket vector. -/

namespace RustM4.Rows

open Aeneas.Std katlang_kernel Access.Root

private theorem spare {k h : scope.Index Usize} {n i : Usize} {fresh}
    (valid : Ownership.Aligned k) (missing : ¬∃ j, Ownership.Entry k n 0#usize j)
    (call : scope.Index.insert k n 0#usize i = .ok (fresh,h)) :
    k.entries.val.length < Usize.max := by
  obtain ⟨key,pack,s,c⟩ := Ownership.pair n 0#usize
  obtain ⟨o,read,spec⟩ := RustM3.Names.find valid.keys key
  cases o with
  | some id =>
    change k.keys.keys.val[id.val]? = some key at spec
    have lt := (List.getElem?_eq_some_iff.mp spec).choose
    rw [valid.size] at lt
    exact (missing ⟨_,_,_,spec,s,c,List.getElem?_eq_getElem lt⟩).elim
  | none =>
    rw [scope.Index.insert,pack,bind_ok,catalog.Catalog.intern,read,bind_ok] at call
    obtain ⟨_,intern,_⟩ := returned call
    obtain ⟨v,push,_⟩ := returned intern
    have room := v.property
    rw [appended push,List.length_append,List.length_singleton,valid.size] at room
    exact room

private theorem finished (g : graph.Graph) :
    ∀ k v (c : walk.PatternWalk) fs (xs : List graph.Pattern),
      Stack c.work fs → Initialized k v (Patterns.binders xs) →
      Returns (fun out => ∃ ps, Patterns.Agenda g fs ps ∧
        Initialized out.1 out.2 (Patterns.binders (xs ++ ps)))
        (exposure.rows.signature_loop g k v c) := by
  apply exposure.rows.signature_loop.fixpoint_induct g
    (motive := fun loop => ∀ k v (c : walk.PatternWalk) fs (xs : List graph.Pattern),
      Stack c.work fs → Initialized k v (Patterns.binders xs) →
      Returns (fun out => ∃ ps, Patterns.Agenda g fs ps ∧
        Initialized out.1 out.2 (Patterns.binders (xs ++ ps))) (loop k v c))
  · frame_admissible
  · intro loop ih k v c fs xs st ready out call
    dsimp only at call
    obtain ⟨⟨o,d⟩,run,call⟩ := returned call
    have step := Patterns.read_next st run
    cases o with
    | none =>
      cases Result.ok_injective call
      exact ⟨[],step,by simpa using ready⟩
    | some p =>
      obtain ⟨more,next,back⟩ := step
      have follow {k' v'} (init : Initialized k' v' (Patterns.binders (xs ++ [p])))
          (after : loop k' v' d = .ok out) :
          ∃ ps, Patterns.Agenda g fs ps ∧
            Initialized out.1 out.2 (Patterns.binders (xs ++ ps)) := by
        obtain ⟨ps,walk,ok⟩ := ih k' v' d more (xs ++ [p]) next init out after
        exact ⟨p::ps,back ps walk,by simpa using ok⟩
      simp only [uncurry_apply_pair] at call
      cases kind : p.kind with
      | Bind b =>
        simp only [kind] at call
        obtain ⟨⟨fresh,k'⟩,insert,call⟩ := returned call
        by_cases known : b.name ∈ Patterns.binders xs
        · have reuse := Ownership.reuse ready.address.table (alloc.vec.Vec.len v)
            ((ready.slot b.name).mpr known)
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (reuse.symm.trans insert))
          exact follow (by simpa [memorize,Patterns.capture,kind,known] using ready) call
        have missing := mt (ready.slot b.name).mp known
        obtain ⟨f,h,put,aligned,new,more⟩ := Ownership.insert ready.address.table
          b.name 0#usize (alloc.vec.Vec.len v) (spare ready.address.table missing insert)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (put.symm.trans insert))
        have yes := new.mpr missing
        subst f
        obtain ⟨size,lookup⟩ := more
        simp only [uncurry_apply_pair,↓reduceIte] at call
        obtain ⟨_,push,call⟩ := returned call
        have init := ready.extend known aligned size lookup (appended push)
        exact follow (by simpa [memorize,Patterns.capture,kind,known] using init) call
      | Sequence _ | List _ | Unpack _ | Number _ | Text _ | Boolean _ =>
        simp only [kind] at call
        exact follow (by simpa [memorize,Patterns.capture,kind] using ready) call

theorem signature_read {g : graph.Graph} {id : graph.Patterns} {k v}
    (call : exposure.rows.signature g id = .ok (k,v)) :
    ∃ items ps, g.patterns.val[id.val]? = some items ∧ Patterns.Expansion g items.val ps ∧
      Initialized k v (Patterns.binders ps) ∧ (Patterns.binders ps).length ≤ Usize.max := by
  obtain ⟨keys,create,init⟩ := initialized
  obtain ⟨s,get,st⟩ := Stack.fresh Patterns.Frame
  obtain ⟨u,put,stack⟩ := Stack.push st (id,0#usize) (by have := RustM2.room; simp; omega)
  simp only [exposure.rows.signature,create,walk.PatternWalk.start,get,put,bind_ok] at call
  obtain ⟨ps,walk,ok⟩ := finished g keys _ ⟨u⟩ _ [] stack init _ call
  cases walk with
  | next read rem tree tail =>
    cases tail
    simp at rem
    subst_vars
    simp only [List.append_nil,List.nil_append] at ok
    exact ⟨_,_,read,tree,ok,by rw [←ok.length]; exact k.entries.property⟩

end RustM4.Rows
