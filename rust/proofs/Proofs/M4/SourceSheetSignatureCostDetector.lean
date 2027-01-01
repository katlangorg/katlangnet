import Proofs.M4.SourceSheetSignatureCostCopies

/-! One detector step. Calls can change both their function and their bundle.
Only a settled parameter reference needs a stronger conclusion than
preservation of the roles available before the visit. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open Configured.SourceLocating (Steady before)

variable {o : Opening} {a : Settled o} {g h : graph.Graph} {m u : overlay.Map}
  {P : graph.Node → Prop} {n z : graph.Node}

structure Change (a : Settled o) (m : overlay.Map) (g : graph.Graph) (n z : graph.Node)
    (u : overlay.Map) (h : graph.Graph) : Prop where
  graph : Along (size o) g h
  steady : Steady m u
  keep : ∀ r, Term o.l.program n r → Term h z r
  formal : Formal a n → ∀ r, Term h z r

private theorem fixed (prior : Copies a P m g) (skip : ¬ Formal a n) :
    Change a m g n n m g :=
  ⟨.refl _ _,.refl _,fun _ t => t.later prior.graph,fun f => (skip f).elim⟩

private theorem other {e} (get : o.l.program.nodes.val[n.val]? = some e)
    (form : ∀ k, e.term ≠ .Read k) : ¬ Formal a n := by
  rintro ⟨k,_,⟨_,read,eq⟩,_⟩
  cases Option.some.inj (read.symm.trans get)
  exact form k eq

private theorem reference {e k} (prior : Copies a P m g)
    (get : o.l.program.nodes.val[n.val]? = some e) (form : e.term = .Read k)
    (run : overlay.Map.detector m g a.f a.u n = .ok (z,u,h)) : Change a m g n z u h := by
  by_cases param : Formal a n
  · obtain ⟨_,_,_,point⟩ := param
    have read : Reads g n k := ⟨_,before prior.graph.nodes get,form⟩
    rw [detector_formal (a := a) read point] at run
    obtain ⟨grow,step,_,hit,eq⟩ := fromTerm run (size o)
    exact ⟨grow,step,fun _ _ => .param hit eq,fun _ _ => .param hit eq⟩
  simp only [overlay.Map.detector,overlay.Map.children,graph.Graph.expr,
    «structure».Facts.reference,fetch,deref_val,before prior.graph.nodes get,form,bind_ok] at run
  cases hit : a.f.references.val[n.val]? with
  | none => simp [hit] at run
  | some v =>
    cases eq : v.resolution with
    | Parameter i => exact (param ⟨k,i,⟨e,get,form⟩,v,hit,eq⟩).elim
    | _ =>
      simp only [hit,eq,bind_ok] at run
      cases Result.ok_injective run
      exact fixed prior param

theorem detector {k} (prior : Copies a P m g) (tame : Tame o.l.program k n)
    (run : overlay.Map.detector m g a.f a.u n = .ok (z,u,h)) : Change a m g n z u h := by
  cases tame with
  | @leaf _ e get flat =>
    generalize form : e.term = x at flat
    cases flat with
    | read => exact reference prior get form run
    | empty | boolean =>
      simp only [overlay.Map.detector,overlay.Map.children,
        prior.graph.expr ((Admit.expr_iff ..).mpr get),form,bind_ok] at run
      cases Result.ok_injective run
      exact fixed prior (other get (by rw [form]; intro; nofun))
  | call get form _ _ _ =>
    simp only [overlay.Map.detector,overlay.Map.children,
      prior.graph.expr ((Admit.expr_iff ..).mpr get),form,bind_ok] at run
    obtain ⟨_,fn,run⟩ := returned run
    obtain ⟨⟨_,_⟩,args,run⟩ := returned run
    obtain ⟨one,slots⟩ := bundled prior args
    obtain ⟨two,step,_,at_,eq⟩ := fromTerm run (size o)
    refine ⟨one.trans two,step,?_,fun f => (other get (by rw [form]; intro; nofun) f).elim⟩
    intro r t
    cases t with
    | empty hit tag | bool hit tag | param hit tag | read hit tag | spread hit tag _ =>
      cases Option.some.inj (((Admit.expr_iff ..).mp hit).symm.trans get)
      cases tag.symm.trans form
    | call hit tag term row each =>
      cases Option.some.inj (((Admit.expr_iff ..).mp hit).symm.trans get)
      cases tag.symm.trans form
      obtain ⟨_,read,all⟩ := slots _ row each
      exact .call at_ eq ((prior.output term fn).later (one.trans two)) (two.items read)
        (fun i mem r => (all i mem r).later two)
  | spread get form _ =>
    simp only [overlay.Map.detector,overlay.Map.children,
      prior.graph.expr ((Admit.expr_iff ..).mpr get),form,bind_ok] at run
    obtain ⟨_,inner,run⟩ := returned run
    obtain ⟨grow,step,_,at_,eq⟩ := fromTerm run (size o)
    refine ⟨grow,step,?_,fun f => (other get (by rw [form]; intro; nofun) f).elim⟩
    intro r t
    cases t with
    | empty hit tag | bool hit tag | param hit tag | read hit tag | call hit tag _ _ _ =>
      cases Option.some.inj (((Admit.expr_iff ..).mp hit).symm.trans get)
      cases tag.symm.trans form
    | spread hit tag term =>
      cases Option.some.inj (((Admit.expr_iff ..).mp hit).symm.trans get)
      cases tag.symm.trans form
      exact .spread at_ eq ((prior.output term inner).later grow)

end RustM4.Sheet.SourceSheetSignatureCost
