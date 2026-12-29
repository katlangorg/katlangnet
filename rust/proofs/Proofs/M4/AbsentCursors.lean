import Proofs.M4.AbsentTail
import Proofs.M4.UnstartedWalk

/-! Handle all four sibling scans using the same two-slot rule.
The ordered child specification includes both the receiver and
the lexical fallback of a dot. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open RustM3.Layout

theorem element {α : Type} {v : Vec α} {i : Usize} (lt : i.val < v.val.length) :
    ∃ a, v.val[i.val]? = some a := ⟨_,List.getElem?_eq_getElem lt⟩

theorem Next.children (safe : Readable g) (ok : Next g s (.Children n i) xs) :
    Returns g s (.Children n i) xs := by
  obtain ⟨e,read⟩ := element (v := g.nodes) (i := n) ok.index
  obtain ⟨edges,order,small⟩ := safe.terms e (List.mem_of_getElem? read)
  obtain ⟨o,call,next⟩ := Ownership.child_order order i
  cases o with
  | none =>
    exact ⟨none,s,xs,by simp [Walk.step,graph.Graph.expr,fetch,read,call],
      by simp,ok.rest⟩
  | some p =>
    obtain ⟨v,pos⟩ := p
    have lookup : edges[i.val]? = some (Ownership.address (v,pos)) := next.symm
    have less : effort g (.Children n (inc i)) + 1 < effort g (.Children n i) := by
      simpa [effort,read,order] using
        moves (List.getElem?_eq_some_iff.mp lookup).choose small
    obtain ⟨_,_,again,put,back⟩ := ok.again (z := .Children n (inc i)) (child := .Expression v)
      rfl ok.index trivial rfl rfl less
    unfold inc at again
    refine ⟨none,_,_,?_,by simp,back⟩
    simp [Walk.step,graph.Graph.expr,fetch,read,call,lift,again,put]

theorem Next.bundle {r} (ok : Next g s (.Bundle r i) xs) :
    Returns g s (.Bundle r i) xs := by
  obtain ⟨v,read⟩ := element (v := g.rows) (i := r) ok.index
  cases get : v.val[i.val]? with
  | none =>
    exact ⟨none,s,xs,by simp [Walk.step,graph.Graph.bundle_items,fetch,read,get],
      by simp,ok.rest⟩
  | some n =>
    have less : effort g (.Bundle r (inc i)) + 1 < effort g (.Bundle r i) := by
      simpa [effort,read] using lower get
    obtain ⟨_,_,again,put,back⟩ := ok.again (z := .Bundle r (inc i)) (child := .Expression n)
      rfl ok.index trivial rfl rfl less
    unfold inc at again
    refine ⟨none,_,_,?_,by simp,back⟩
    simp [Walk.step,graph.Graph.bundle_items,fetch,read,get,lift,again,put]

theorem Next.properties (safe : Readable g) (ok : Next g s (.Properties b i) xs) :
    Returns g s (.Properties b i) xs := by
  obtain ⟨a,read⟩ := element (v := g.bodies) (i := b) ok.index
  cases get : a.properties.val[i.val]? with
  | none =>
    exact ⟨none,s,xs,by simp [Walk.step,graph.Graph.body,fetch,read,get],by simp,ok.rest⟩
  | some m =>
    have less : effort g (.Properties b (inc i)) + 1 < effort g (.Properties b i) := by
      simpa [effort,read] using lower get
    have live := safe.properties a (List.mem_of_getElem? read) m (List.mem_of_getElem? get)
    have entry := Admit.member (List.getElem?_eq_getElem live)
    obtain ⟨_,_,again,put,back⟩ := ok.again (z := .Properties b (inc i))
      (child := .Body g.members.val[m.val].body) rfl ok.index trivial rfl rfl less
    unfold inc at again
    refine ⟨none,_,_,?_,by simp,back⟩
    simp [Walk.step,graph.Graph.body,fetch,read,get,lift,again,entry,put]

theorem Next.arms (ok : Next g s (.Arms b i) xs) :
    Returns g s (.Arms b i) xs := by
  obtain ⟨a,read⟩ := element (v := g.bodies) (i := b) ok.index
  cases get : a.arms.val[i.val]? with
  | none =>
    exact ⟨none,s,xs,by simp [Walk.step,graph.Graph.body,fetch,read,get],by simp,ok.rest⟩
  | some arm =>
    have less : effort g (.Arms b (inc i)) + 1 < effort g (.Arms b i) := by
      simpa [effort,read] using lower get
    obtain ⟨_,_,again,put,back⟩ := ok.again (z := .Arms b (inc i)) (child := .Body arm.body)
      rfl ok.index trivial rfl rfl less
    unfold inc at again
    refine ⟨none,_,_,?_,by simp,back⟩
    simp [Walk.step,graph.Graph.body,fetch,read,get,lift,again,put]

end RustM4.Configured.Absent
