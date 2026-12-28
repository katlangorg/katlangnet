import Proofs.M4.PreludeAddresses
import Proofs.M4.Acquired
import Proofs.M4.SourceCount
import Proofs.M4.RootPasses
import Proofs.M4.Route

/-! The document and the exposure consumed at publication come from
one call. The program just before admission is kept distinct from
the one with the block wrapper added by admission. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM3 RustM3.Projection Ownership

private theorem root_stored {t cap profile d id}
    (law : Spec Grammar.language t cap profile d) (atRoot : d.root = some id) :
    ∃ b, d.tree.bodies.val[id.val]? = some b := by
  obtain ⟨_,out,_,_,reads,_⟩ := law
  unfold Storage.Corresponds at reads
  rw [atRoot] at reads
  cases hx : out.root <;> rw [hx] at reads
  case none => exact False.elim reads
  case some s =>
    change Storage.Reads d.tree (.body id) (.scope s) at reads
    cases reads with
    | body get _ _ _ => exact ⟨_,get⟩

private theorem has_pass {l : Loaded} {a : Analysis} {v}
    (done : katlang_kernel.complete l = .ok a) (verdict : a.admission = some v) :
    ∃ b, passes l = .ok b ∧ katlang_kernel.publish b = .ok a ∧ Eligible b ∧
      ∃ id, b.root = some id ∧ a.root = some id := by
  unfold katlang_kernel.complete at done
  obtain ⟨b,run,pub⟩ := returned done
  obtain ⟨_,_,_,_,_,empty⟩ := Route.retains run
  obtain ⟨_,_,_,_,_,checked⟩ := Route.submitted pub empty
  obtain ⟨_,id,_,_,_,x,y,_⟩ := checked v verdict
  refine ⟨b,run,pub,?_,id,x,y⟩
  obtain ⟨flag,read,ok⟩ := Route.decision b
  apply ok.mp
  cases flag
  · rw [katlang_kernel.publish,read,bind_ok,ite_eq_right Bool.false_ne_true] at pub
    cases Result.ok_injective pub
    have impossible : (none : Option admission.Verdict) = some v := empty.symm.trans verdict
    cases impossible
  · rfl

/-- A published verdict, refusal included, uses the scope order established
by the actual source builder. The returned document alone supplies
its root position and the bound on that position. -/
theorem source_entry {t cap profile ops policy inputs a v}
    (run : with_modules t cap profile ops policy inputs = .ok a)
    (verdict : a.admission = some v) :
    Spec Grammar.language t cap profile a.document ∧
    ∃ id l b m exit, a.document.root = some id ∧
      katlang_kernel.acquire t a.document profile ops policy inputs = .ok l ∧
      passes l = .ok b ∧ Eligible b ∧ katlang_kernel.publish b = .ok a ∧
      b.root = some id ∧ a.root = some id ∧ RootIndex a.scopes id ∧
      exposure.derive b.program a.scopes a.facts a.map (some id) true m =
        .ok (a.exposure,exit) ∧
      admission.check_root b.program id = .ok (v,a.program) := by
  obtain ⟨d,get,law⟩ := source_parser t cap profile
  have fits : ¬ Loading.Over t inputs := by
    intro over
    have early := (Route.refused_root run over).stopped
    rw [verdict] at early
    contradiction
  cases Result.ok_injective (get.symm.trans (Route.entry run fits).1)
  obtain ⟨g,init,_,_,empty,_⟩ := Lowering.start
  have step := run
  rw [Route.normal fits,get,bind_ok] at step
  obtain ⟨_,acquired,_⟩ := returned step
  rw [katlang_kernel.acquire,init,bind_ok] at acquired
  obtain ⟨⟨r,h⟩,lowered,_⟩ := returned acquired
  obtain ⟨rfl,size⟩ := Lowering.SlotCount.appended lowered
  obtain ⟨p,_,l,install,load,_,root,_,pre,done⟩ :=
    Lowering.consumer get init empty lowered run fits
  obtain ⟨b,pass,pub,ok,id,entry,out⟩ := has_pass done verdict
  have actual := (Applied.join pass ok).root.symm.trans entry
  have doc := root.symm.trans actual
  obtain ⟨_,read⟩ := root_stored law doc
  have lt := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp read).choose size
  obtain ⟨base,math⟩ := Lowering.PreludeSlots.addresses install
  have user : id ≠ l.prelude.owner := by rw [pre]; exact fun eq => by rw [eq,base] at lt; omega
  have fresh : id ≠ l.prelude.math := by rw [pre]; exact fun eq => by rw [eq] at lt; omega
  obtain ⟨_,head,m,exit,derive⟩ := root_entry pass ok actual user fresh
  obtain ⟨r,w,_,check,same,_⟩ := Route.on_root pub ok entry
  have eq : r = v := Option.some.inj (by rw [same] at verdict; exact verdict)
  subst r
  refine ⟨law,id,l,b,m,exit,doc,load,pass,ok,pub,entry,out,?_,?_,?_⟩
  · rw [same]; exact head
  · rw [same]; exact derive
  · rw [same]; exact check

end RustM4.Access
