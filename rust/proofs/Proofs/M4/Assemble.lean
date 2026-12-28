import Proofs.M4.Reads

namespace RustM4.Equations

open Aeneas.Std katlang_kernel Ownership RustM2

variable {s : signature.System} {k : signature.Key} {e : signature.Equation}
variable {t : scope.Index Unit} {seen : List Trigger} {n : graph.Node}

theorem emit (stored : s.equations.val[k.val]? = some e)
    (index : Aligned t) (table : Table t seen) (bound : t.entries.val.length < Usize.max)
    (room : e.reads.val.length < Usize.max) (safe : Keyed s n) :
    Appended s k e t seen n (enter seen (request s.signatures.val s.uses.val n)) ∧
    (enter seen (request s.signatures.val s.uses.val n)).length ≤ 1 := by
  constructor
  · obtain ⟨u,read,fitsName,valid⟩ := safe
    have access : signature.System.usage s n = .ok u := by simp [signature.System.usage,fetch,read]
    cases c : u.callee with
    | none =>
      simpa [request,read,c,enter] using skipped stored index table
        (show signature.equations.System.record s k n t = .ok (s,t) from
          by simp [signature.equations.System.record,access,c])
    | some id =>
      obtain ⟨sig,atId⟩ : ∃ sig, s.signatures.val[id.val]? = some sig :=
        ⟨_,List.getElem?_eq_getElem (fitsName id c)⟩
      have contract : signature.System.signature s id = .ok sig := by
        simp [signature.System.signature,fetch,atId]
      cases sig with
      | Known target =>
        cases h : u.role with
        | Callable =>
          simp [request,read,c,enter,atId,h]
          apply skipped stored index table
          simp [signature.equations.System.record,access,c,contract,h]
        | Value =>
          simpa [request,read,c,atId,h] using
            add stored index table bound room (guard := none) access c contract h
              (by intro j v; cases v)
        | Guarded q =>
          simpa [request,read,c,atId,h] using
            add stored index table bound room (guard := some q) access c contract h
              (by intro j v; cases v; exact valid q h)
      | _ =>
        simp [request,read,c,atId,enter]
        apply skipped stored index table
        simp [signature.equations.System.record,access,c,contract]
  unfold enter
  split
  · simp
  split <;> simp


theorem collect {order : List graph.Node} {it} (tail : Rest it order)
    (stored : s.equations.val[k.val]? = some e)
    (index : Aligned t) (table : Table t seen)
    (bound : t.entries.val.length + order.length ≤ Usize.max)
    (room : e.reads.val.length + order.length ≤ Usize.max)
    (safe : ∀ i ∈ order, Keyed s i) :
    ∃ u, signature.equations.Selection.references_loop1 it s k t = .ok u ∧
      Written s u k e (assemble s.signatures.val s.uses.val order seen) := by
  induction order generalizing s e t it seen with
  | nil =>
    exact ⟨s,by rw [signature.equations.Selection.references_loop1,exhausted tail,bind_ok]; rfl,same stored⟩
  | cons i ns ih =>
    obtain ⟨next,get,more⟩ := RustM2.more tail
    simp only [List.length_cons] at room bound
    obtain ⟨⟨a,b,record,ok,seen',len,uses,sigs,tableEq,v,read,written,unchanged⟩,size⟩ :=
      emit stored index table (by omega) (by omega) (safe i (by simp))
    have valid : ∀ j ∈ ns, Keyed a j := by
      intro j h
      simpa only [Keyed,uses,sigs] using safe j (List.mem_cons_of_mem _ h)
    have spare : v.val.length + ns.length ≤ Usize.max := by
      rw [written,List.length_append]
      omega
    obtain ⟨u,run,used,signs,sameRows,w,here,body,rest⟩ := ih more read ok seen' (by omega) spare valid
    refine ⟨u,?_,used.trans uses,signs.trans sigs,sameRows.trans tableEq,w,here,?_,fun j h => (rest j h).trans (unchanged j h)⟩
    · rw [signature.equations.Selection.references_loop1,get,bind_ok]
      simpa [record] using run
    simp [body,written,assemble,uses,sigs]

end RustM4.Equations
