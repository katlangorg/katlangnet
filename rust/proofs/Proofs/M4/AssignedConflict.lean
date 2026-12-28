import Proofs.M4.AssignedEntry

/-! The repeated-identity flag only chooses a faster implementation. The same field and order judgment characterizes both branches. -/

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

open ParentGraph Admit.Walk
variable {d : Network} {xs : List Part} {root : Part} {order : admission.order.Order}
  {i : graph.Instance} {a : graph.Algorithm} {tag : Usize}

theorem items {ys : List Part} (table : Table g d) (here : root ∈ d.nodes)
    (tour : Tour d [] [root] xs) (done : ∀ p ∈ xs, AvailablePart g s p)
    (marked : Marked s l) (inside : ys ⊆ xs) :
    ∃ os, List.Forall₂ (Item g l) (ys.filterMap (written g)) os ∧
      List.Forall₂ (Stored g s) ((ys.filterMap (written g)).map Prod.fst) os ∧
      os.map Occurrence.identity = stamps g ys := by
  induction ys with
  | nil => exact ⟨[],.nil,.nil,rfl⟩
  | cons p ys ih =>
    obtain ⟨os,data,kept,keys⟩ := ih (fun {_} h => inside (List.mem_cons_of_mem _ h))
    cases get : written g p with
    | none => exact ⟨os,by simpa [get] using data,by simpa [get] using kept,
        by simpa [stamps,get] using keys⟩
    | some pair =>
      obtain ⟨i,key⟩ := pair
      obtain ⟨o,item,haveIt,same⟩ := oneItem table here tour done marked (inside (by simp)) get
      exact ⟨o::os,by simpa [get] using List.Forall₂.cons item data,
        by simpa [get] using List.Forall₂.cons haveIt kept,
        by simp [keys,same,stamps,get]⟩

theorem firstConflict (table : Table g d) (bounds : Room g acc) (here : root ∈ d.nodes)
    (sequence : Sequence g d root order) :
    ∃ c, admission.declarations.conflict g acc order = .ok c ∧
      FirstConflict g acc d root c := by
  obtain ⟨xs,tour,_,result⟩ := sequence.visit
  obtain ⟨start,t,new,run,ok,done⟩ := fill table bounds here sequence tour
  obtain ⟨l,marked⟩ := assigned ok.catalog
  obtain ⟨os,data,packed,keys⟩ := items table here tour done marked (List.Subset.refl _)
  refine ⟨selected (differences [] os),?_,xs,os,tour,⟨l,faithful ok done marked,data⟩,rfl⟩
  cases flag : order.repeated with
  | true =>
    rw [←result.before] at packed
    exact fromStored flag new run ok.catalog.addresses packed
  | false =>
    apply no_repeat flag
    rw [keys]
    exact result.collision.mp flag

end RustM4.Written.Keys
