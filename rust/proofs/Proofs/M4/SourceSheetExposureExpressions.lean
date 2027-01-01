import Proofs.M4.SourceSheetExposureFlow

/-! The collection stack for an expression is distinct from the solver
queue. A fresh argument bundle pushes the written nodes. An existing
bundle or a direct reference merely adds an edge. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open exposure.collect
open exposure (Slot)

private abbrev Work := walk.Pending (graph.Node × Slot)

private inductive Job (a : Analysis) : graph.Node × Slot → Nat → Prop where
  | expr {n k d j} : Piece a n d j → Job a (n,k) d
  | target {n k} : Direct a n → Job a (n,k) 1

variable {a : Analysis} {f z : exposure.Flow} {i : graph.Instance} {reader : Slot}
  {n : graph.Node} {p q : Work} {w d j : Nat}

private theorem queued {ns it k} (items : Items a ns d j) (tail : Rest it ns)
    (prior : Agenda (Job a) p w) (run : Flow.bundle_loop it p k = .ok q) :
    Agenda (Job a) q (d+w) := by
  induction ns generalizing it d j p w with
  | nil =>
    cases items
    rw [Flow.bundle_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    simpa using prior
  | cons n ns ih =>
    cases items with
    | cons one rest =>
      obtain ⟨_,get,later⟩ := more tail
      rw [Flow.bundle_loop,get,bind_ok] at run
      obtain ⟨_,push,run⟩ := returned run
      exact (ih rest later (prior.push (.expr one) push) run).more (by omega)

private theorem arguments_step {ns r} (h : Quiet a f) (prior : Agenda (Job a) p w)
    (at_ : Bundle a.program r ns) (items : Items a ns d j)
    (run : Flow.bundle f a.program i reader r p = .ok (z,q)) :
    Quiet a z ∧ z.clock = f.clock ∧ Agenda (Job a) q (d+w) := by
  obtain ⟨xs,get,eq⟩ := bundle at_
  rw [Flow.bundle,get,bind_ok] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact ⟨h,rfl,prior.more (by omega)⟩
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none =>
    obtain ⟨⟨k,g⟩,make,run⟩ := returned run
    obtain ⟨⟨_,idx⟩,_,run⟩ := returned run
    obtain ⟨u,edge,run⟩ := returned run
    obtain ⟨valid,clock⟩ := h.slot make
    have same : Quiet a {g with bundles := idx} := ⟨valid.levels,valid.work,valid.body⟩
    obtain ⟨ok,time⟩ := same.edge edge
    simp only [bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at run
    obtain ⟨_,loop,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨ok,time.trans clock,queued items (by simp [Rest,eq]) prior loop⟩
  | some known =>
    obtain ⟨⟨b,idx⟩,_,run⟩ := returned run
    have same : Quiet a {f with joined := idx} := ⟨h.levels,h.work,h.body⟩
    cases b with
    | false => cases Result.ok_injective run; exact ⟨same,rfl,prior.more (by omega)⟩
    | true =>
      obtain ⟨_,edge,run⟩ := returned run
      cases Result.ok_injective run
      obtain ⟨ok,time⟩ := same.edge edge
      exact ⟨ok,time,prior.more (by omega)⟩

private theorem spread_step {s} (prior : Agenda (Job a) p w) (piece : Piece a n d j)
    (run : Flow.descend f a.program i reader (.Spread n s) p = .ok (z,q)) :
    z = f ∧ Agenda (Job a) q (d+w) := by
  rw [Flow.descend] at run
  obtain ⟨_,loop,run⟩ := returned run
  cases Result.ok_injective run
  rw [Flow.descend_loop9,walk.child,walk.unary,ite_eq_left rfl,bind_ok] at loop
  obtain ⟨_,push,loop⟩ := returned loop
  have ne : core.num.Usize.saturating_add 0#usize 1#usize ≠ 0#usize := by
    intro eq
    have same := congrArg UScalar.val eq
    rw [RustM3.add_val _ _ (by scalar_tac)] at same
    simp at same
  rw [lift,bind_ok,Flow.descend_loop9,walk.child,walk.unary,ite_eq_right ne,bind_ok] at loop
  cases Result.ok_injective loop
  exact ⟨rfl,prior.push (.expr piece) push⟩

private theorem loop (h : Quiet a f) (prior : Agenda (Job a) p w)
    (run : Flow.expression_loop p f a.program a.scopes a.facts a.map i = .ok z) :
    Quiet a z ∧ Pays f.clock z.clock w 0 := by
  induction w using Nat.strong_induction_on generalizing p f with
  | ind w ih =>
    rw [Flow.expression_loop] at run
    obtain ⟨⟨o,tail⟩,pop,run⟩ := returned run
    rcases o with _|⟨node,k⟩
    · cases Result.ok_injective run
      exact ⟨h,(Pays.zero _).more (by omega) le_rfl⟩
    obtain ⟨b,r,one,rest,le⟩ := prior.pop pop
    obtain ⟨⟨flag,t⟩,tick,run⟩ := returned run
    have next := h.clock t
    have cont : ∀ {q : Work} {u : exposure.Flow} {j : Nat}, Quiet a u → u.clock = t →
        Agenda (Job a) q j → 1+j ≤ w →
        Flow.expression_loop q u a.program a.scopes a.facts a.map i = .ok z →
        Quiet a z ∧ Pays f.clock z.clock w 0 := by
      intro q u j ok eq work budget call
      obtain ⟨valid,paid⟩ := ih j (by omega) ok work call
      rw [eq] at paid
      exact ⟨valid,((debit tick).trans paid).more budget le_rfl⟩
    cases flag with
    | false =>
      cases Result.ok_injective run
      have pos : 0 < b := by
        cases one with
        | target => omega
        | expr piece => cases piece <;> omega
      exact ⟨next,(debit tick).more (by omega) le_rfl⟩
    | true =>
      simp only [uncurry_apply_pair,↓reduceIte] at run
      cases one with
      | target direct =>
        obtain ⟨_,_,_,get,form,selected⟩ := direct
        simp only [get,bind_ok,form,selected] at run
        obtain ⟨u,read,run⟩ := returned run
        obtain ⟨ok,eq⟩ := next.read read
        exact cont ok eq rest le run
      | expr piece =>
        cases piece with
        | @atom _ x _ get atom =>
          simp only [get,bind_ok] at run
          generalize form : x.term = term at atom
          cases atom
          · simp only [form,Flow.descend] at run
            rw [Flow.descend_loop3,walk.child,bind_ok,bind_ok,bind_ok] at run
            exact cont next rfl rest le run
          · simp only [form,Flow.descend] at run
            rw [Flow.descend_loop2,walk.child,bind_ok,bind_ok,bind_ok] at run
            exact cont next rfl rest le run
        | call get form direct at_ items =>
          simp only [get,form,bind_ok] at run
          obtain ⟨⟨u,q⟩,descend,run⟩ := returned run
          rw [Flow.descend] at descend
          obtain ⟨p',push,descend⟩ := returned descend
          obtain ⟨ok,eq,work⟩ := arguments_step next (rest.push (.target direct) push) at_ items descend
          exact cont ok eq work (by omega) run
        | spread get form below =>
          simp only [get,form,bind_ok] at run
          obtain ⟨⟨u,q⟩,descend,run⟩ := returned run
          obtain ⟨rfl,work⟩ := spread_step rest below descend
          exact cont next rfl work (by omega) run

theorem expression (h : Quiet a f) (piece : Piece a n d j)
    (run : Flow.expression f a.program a.scopes a.facts a.map (i,reader) n = .ok z) :
    Quiet a z ∧ Pays f.clock z.clock d 0 := by
  rw [Flow.expression] at run
  obtain ⟨_,new,run⟩ := returned run
  obtain ⟨_,push,run⟩ := returned run
  exact loop h ((Agenda.fresh new).push (.expr piece) push) run

theorem local_expression {m r} (h : Quiet a f) (decl : Declaration a m i r)
    (item : Inside a i n r)
    (run : Flow.expression f a.program a.scopes a.facts a.map (i,i) n = .ok z) :
    Quiet a z ∧ Pays f.clock z.clock 1 r := by
  cases item with
  | atom get atom => exact expression h (.atom get atom) run
  | localUse get form found =>
    obtain ⟨p,new,st⟩ := Stack.fresh (graph.Node × Slot)
    obtain ⟨q,push,one⟩ := st.push (n,i) (by simp; scalar_tac)
    obtain ⟨u,pop,nil⟩ := one.pop
    simp only [Flow.expression,uncurry_apply_pair,new,bind_ok,push] at run
    rw [Flow.expression_loop,pop,bind_ok] at run
    obtain ⟨⟨b,t⟩,tick,run⟩ := returned run
    cases b with
    | false =>
      cases Result.ok_injective run
      exact ⟨h.clock t,(debit tick).more le_rfl (by omega)⟩
    | true =>
      simp only [uncurry_apply_pair,↓reduceIte,get,bind_ok,form] at run
      obtain ⟨v,use,run⟩ := returned run
      rw [Flow.expression_loop,nil.nil,bind_ok] at run
      cases Result.ok_injective run
      obtain ⟨ok,paid⟩ := parameter (h.clock t) decl found use
      exact ⟨ok,(debit tick).trans paid⟩

end RustM4.Sheet.SourceSheetExposure
