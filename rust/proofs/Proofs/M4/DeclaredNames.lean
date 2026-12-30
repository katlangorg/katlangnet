import Proofs.M4.DeclaredOwners
import Proofs.M4.DeclaredWalk
import Proofs.M4.IdleOffers

/-! Each interned name has a vector, even if it is never offered.
The schedule gives the order and multiplicity of the declaring
bodies before the solver starts. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root RustM2
open katlang_kernel.«structure»

variable {g : graph.Graph} {s : scope.Scopes} {f t : Facts} {id : graph.Instance}
  {n : graph.Name} {m : graph.Member}

def ClearOffers (f : Facts) : Prop :=
  Aligned f.offered ∧ ∀ i n, Exact f.offered i n none

private theorem seed {p} (fresh : Facts.empty p = .ok f) :
    f.prelude = p ∧ f.offers.declaring.val = [] ∧ ClearOffers f ∧ Blank f := by
  obtain ⟨_,u,_,unit,_⟩ := Ownership.empty Unit
  obtain ⟨_,m,valid,_,free⟩ := Ownership.empty graph.Member
  obtain ⟨_,r,_,res,_⟩ := Ownership.empty Resolution
  simp only [Facts.empty,opens.Offers.new,u,m,r,bind_ok] at fresh
  cases Result.ok_injective fresh
  exact ⟨rfl,rfl,⟨valid,free⟩,by simp [Unopened],unit,res⟩

theorem declaration_order {p} (start : Facts.empty p = .ok f)
    (call : Facts.extend f g s = .ok t) (inside : n.val < g.names.words.val.length) :
    ∃ x v, t.offers.declaring.val[n.val]? = some v ∧ ClearOffers x ∧
      Schedule g s n x (owners p s) t v.val := by
  obtain ⟨same,empty,clear,blank⟩ := seed start
  have zero : alloc.vec.Vec.len f.summaries = 0#usize :=
    UScalar.eq_of_val_eq (by simp [(Keys.fresh start).size])
  rw [Facts.extend] at call
  obtain ⟨⟨v,arena⟩,place,call⟩ := returned call
  obtain ⟨none,parts⟩ := unopened_graph g s _ blank.1 (v,arena) place
  change arena = Parts g at parts
  subst arena
  unfold Parts at call
  obtain ⟨refs,_,call⟩ := returned call
  obtain ⟨o,grow,call⟩ := returned call
  obtain ⟨providers,answers⟩ := extended_offers grow
  obtain ⟨u,extend,space⟩ := Configured.Idle.offer_table g empty
  have offers := Result.ok_injective (extend.symm.trans grow)
  subst o
  let x := {f with summaries := v, references := refs, settled := false, offers := u}
  have before : Blank x := by
    refine ⟨none,?_,?_⟩
    · change u.provided.entries.val = []
      rw [providers,blank.2.1]
    change u.answers.entries.val = []
    rw [answers,blank.2.2]
  have low : n.val < u.declaring.val.length := by rwa [space.size]
  have slot : x.offers.declaring.val[n.val]? = some u.declaring.val[n.val] :=
    List.getElem?_eq_getElem low
  have vacant := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
    (space.width _ (List.getElem_mem low)))
  simp only [zero,ite_true] at call
  obtain ⟨y,both,call⟩ := returned call
  obtain ⟨z,top,math⟩ := returned both
  obtain ⟨a,_,xs,left,atTop,first,one⟩ := issued (g := g) (f := x) slot top
  obtain ⟨b,_,ys,right,atMath,second,two⟩ := issued (g := g) atTop math
  simp only [core.slice.Slice.iter,bind_ok] at call
  obtain ⟨w,zs,get,eq,rest⟩ := scheduled (g := g) (s := s) (ids := s.order.val)
    (by simp [Rest]) ((before.publish top).publish math) atMath call
  refine ⟨x,w,get,clear,?_⟩
  rw [eq,second,first,vacant,List.nil_append,List.append_assoc,←same]
  exact .next left (.inl rfl) top one (.next right (.inl rfl) math two rest)

end RustM4.Lookup.Census
