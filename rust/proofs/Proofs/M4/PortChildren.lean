import Proofs.M4.PortWork

/-! The default traversal charges for each child before extending the work list.
The only change to the flow is the clock. This includes a refused charge,
which returns the list as it stood before that child. -/

namespace RustM4.Access.Ports

open Aeneas.Std katlang_kernel Root exposure.collect.Flow

variable (g : graph.Graph) (reader : Slot)

abbrev Carried (x : Flow) (k : Slot) (w : Work) (r : Result (Flow × Work)) :=
  Returns (fun p => (∃ t, p.1 = {x with clock := t} ∧ Charge x.clock t) ∧
    (Ready x w → Inside x k → Ready x p.2)) r

scoped macro "child_step" : tactic => `(tactic|
  (intro loop ih i x w p run
   dsimp only at run
   obtain ⟨o,_,run⟩ := returned run
   rcases o with _|⟨node,_⟩
   · cases Result.ok_injective run
     exact ⟨⟨x.clock,rfl,.same _⟩,fun ready _ => ready⟩
   obtain ⟨⟨paid,m⟩,spent,run⟩ := returned run
   have bill := Charge.spend spent
   simp only [uncurry_apply_pair] at run
   cases paid
   · simp only [Bool.false_eq_true,↓reduceIte] at run
     cases Result.ok_injective run
     exact ⟨⟨m,rfl,bill⟩,fun ready _ => ready⟩
   rw [ite_eq_left rfl] at run
   obtain ⟨v,push,run⟩ := returned run
   obtain ⟨j,_,run⟩ := returned run
   obtain ⟨⟨t,out,later⟩,keep⟩ := ih j {x with clock := m} v p run
   exact ⟨⟨t,out,bill.trans later⟩,fun ready valid => keep (Ready.push ready valid push) valid⟩))

theorem children0 (n : graph.Number) :
    ∀ i x w, Carried x reader w (descend_loop0 i x g reader n w) := by
  apply descend_loop0.fixpoint_induct g reader n
    (motive := fun loop => ∀ i x w, Carried x reader w (loop i x w))
  · frame_admissible
  · child_step

theorem children1 (n : graph.Name) (b : Bool) :
    ∀ i x w, Carried x reader w (descend_loop1 i x g reader n b w) := by
  apply descend_loop1.fixpoint_induct g reader n b
    (motive := fun loop => ∀ i x w, Carried x reader w (loop i x w))
  · frame_admissible
  · child_step

theorem children2 (b : Bool) :
    ∀ i x w, Carried x reader w (descend_loop2 i x g reader b w) := by
  apply descend_loop2.fixpoint_induct g reader b
    (motive := fun loop => ∀ i x w, Carried x reader w (loop i x w))
  · frame_admissible
  · child_step

theorem children3 :
    ∀ i x w, Carried x reader w (descend_loop3 i x g reader w) := by
  apply descend_loop3.fixpoint_induct g reader
    (motive := fun loop => ∀ i x w, Carried x reader w (loop i x w))
  · frame_admissible
  · child_step

theorem children4 (n : graph.Name) :
    ∀ i x w, Carried x reader w (descend_loop4 i x g reader n w) := by
  apply descend_loop4.fixpoint_induct g reader n
    (motive := fun loop => ∀ i x w, Carried x reader w (loop i x w))
  · frame_admissible
  · child_step

theorem children5 (n : graph.Name) :
    ∀ i x w, Carried x reader w (descend_loop5 i x g reader n w) := by
  apply descend_loop5.fixpoint_induct g reader n
    (motive := fun loop => ∀ i x w, Carried x reader w (loop i x w))
  · frame_admissible
  · child_step

theorem children6 :
    ∀ i x w, Carried x reader w (descend_loop6 i x g reader w) := by
  apply descend_loop6.fixpoint_induct g reader
    (motive := fun loop => ∀ i x w, Carried x reader w (loop i x w))
  · frame_admissible
  · child_step

theorem children7 (n : graph.Node) (i1 : Usize) (i2 : Usize) :
    ∀ i x w, Carried x reader w (descend_loop7 i x g reader n i1 i2 w) := by
  apply descend_loop7.fixpoint_induct g reader n i1 i2
    (motive := fun loop => ∀ i x w, Carried x reader w (loop i x w))
  · frame_admissible
  · child_step

theorem children8 (n : graph.Node) (n1 : graph.Name) (o : Option graph.Site) (o1 : Option graph.Rows) (n2 : graph.Node) :
    ∀ i x w, Carried x reader w (descend_loop8 i x g reader n n1 o o1 n2 w) := by
  apply descend_loop8.fixpoint_induct g reader n n1 o o1 n2
    (motive := fun loop => ∀ i x w, Carried x reader w (loop i x w))
  · frame_admissible
  · child_step

theorem children9 (n : graph.Node) (o : Option graph.Site) :
    ∀ i x w, Carried x reader w (descend_loop9 i x g reader n o w) := by
  apply descend_loop9.fixpoint_induct g reader n o
    (motive := fun loop => ∀ i x w, Carried x reader w (loop i x w))
  · frame_admissible
  · child_step

theorem children10 (k : lexer.Kind) (n : graph.Node) :
    ∀ i x w, Carried x reader w (descend_loop10 i x g reader k n w) := by
  apply descend_loop10.fixpoint_induct g reader k n
    (motive := fun loop => ∀ i x w, Carried x reader w (loop i x w))
  · frame_admissible
  · child_step

theorem children11 (k : lexer.Kind) (n : graph.Node) (n1 : graph.Node) :
    ∀ i x w, Carried x reader w (descend_loop11 i x g reader k n n1 w) := by
  apply descend_loop11.fixpoint_induct g reader k n n1
    (motive := fun loop => ∀ i x w, Carried x reader w (loop i x w))
  · frame_admissible
  · child_step

theorem children12 (n : graph.Node) (c : graph.Chain) :
    ∀ i x w, Carried x reader w (descend_loop12 i x g reader n c w) := by
  apply descend_loop12.fixpoint_induct g reader n c
    (motive := fun loop => ∀ i x w, Carried x reader w (loop i x w))
  · frame_admissible
  · child_step

end RustM4.Access.Ports
