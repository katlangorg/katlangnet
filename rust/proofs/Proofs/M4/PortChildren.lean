import Proofs.M4.PortWork

/-! Each arm of the extracted default traversal passes its own
arguments to walk.child. Once a child is returned it inherits the
reader of the parent. This argument needs no property of walk.child. -/

namespace RustM4.Access.Ports

open Aeneas.Std katlang_kernel Root exposure.collect.Flow

variable (x : Flow) (g : graph.Graph) (reader : Slot)

scoped macro "child_step" : tactic => `(tactic|
  (intro loop ih i w u run ready valid
   dsimp only at run
   obtain ⟨o,_,run⟩ := returned run
   rcases o with _|⟨node,_⟩
   · cases Result.ok_injective run
     exact ready
   obtain ⟨v,push,run⟩ := returned run
   obtain ⟨j,_,run⟩ := returned run
   exact ih j v u run (Ready.push ready valid push) valid))

theorem children0 (n : graph.Number) :
    ∀ i w, CarriesWork x reader w (descend_loop0 i g reader n w) := by
  apply descend_loop0.fixpoint_induct g reader n
    (motive := fun loop => ∀ i w, CarriesWork x reader w (loop i w))
  · frame_admissible
  · child_step

theorem children1 (n : graph.Name) (b : Bool) :
    ∀ i w, CarriesWork x reader w (descend_loop1 i g reader n b w) := by
  apply descend_loop1.fixpoint_induct g reader n b
    (motive := fun loop => ∀ i w, CarriesWork x reader w (loop i w))
  · frame_admissible
  · child_step

theorem children2 (b : Bool) :
    ∀ i w, CarriesWork x reader w (descend_loop2 i g reader b w) := by
  apply descend_loop2.fixpoint_induct g reader b
    (motive := fun loop => ∀ i w, CarriesWork x reader w (loop i w))
  · frame_admissible
  · child_step

theorem children3 :
    ∀ i w, CarriesWork x reader w (descend_loop3 i g reader w) := by
  apply descend_loop3.fixpoint_induct g reader
    (motive := fun loop => ∀ i w, CarriesWork x reader w (loop i w))
  · frame_admissible
  · child_step

theorem children4 (n : graph.Name) :
    ∀ i w, CarriesWork x reader w (descend_loop4 i g reader n w) := by
  apply descend_loop4.fixpoint_induct g reader n
    (motive := fun loop => ∀ i w, CarriesWork x reader w (loop i w))
  · frame_admissible
  · child_step

theorem children5 (n : graph.Name) :
    ∀ i w, CarriesWork x reader w (descend_loop5 i g reader n w) := by
  apply descend_loop5.fixpoint_induct g reader n
    (motive := fun loop => ∀ i w, CarriesWork x reader w (loop i w))
  · frame_admissible
  · child_step

theorem children6 :
    ∀ i w, CarriesWork x reader w (descend_loop6 i g reader w) := by
  apply descend_loop6.fixpoint_induct g reader
    (motive := fun loop => ∀ i w, CarriesWork x reader w (loop i w))
  · frame_admissible
  · child_step

theorem children7 (n : graph.Node) (i1 : Usize) (i2 : Usize) :
    ∀ i w, CarriesWork x reader w (descend_loop7 i g reader n i1 i2 w) := by
  apply descend_loop7.fixpoint_induct g reader n i1 i2
    (motive := fun loop => ∀ i w, CarriesWork x reader w (loop i w))
  · frame_admissible
  · child_step

theorem children8 (n : graph.Node) (n1 : graph.Name) (o : Option graph.Site) (o1 : Option graph.Rows) (n2 : graph.Node) :
    ∀ i w, CarriesWork x reader w (descend_loop8 i g reader n n1 o o1 n2 w) := by
  apply descend_loop8.fixpoint_induct g reader n n1 o o1 n2
    (motive := fun loop => ∀ i w, CarriesWork x reader w (loop i w))
  · frame_admissible
  · child_step

theorem children9 (n : graph.Node) (o : Option graph.Site) :
    ∀ i w, CarriesWork x reader w (descend_loop9 i g reader n o w) := by
  apply descend_loop9.fixpoint_induct g reader n o
    (motive := fun loop => ∀ i w, CarriesWork x reader w (loop i w))
  · frame_admissible
  · child_step

theorem children10 (k : lexer.Kind) (n : graph.Node) :
    ∀ i w, CarriesWork x reader w (descend_loop10 i g reader k n w) := by
  apply descend_loop10.fixpoint_induct g reader k n
    (motive := fun loop => ∀ i w, CarriesWork x reader w (loop i w))
  · frame_admissible
  · child_step

theorem children11 (k : lexer.Kind) (n : graph.Node) (n1 : graph.Node) :
    ∀ i w, CarriesWork x reader w (descend_loop11 i g reader k n n1 w) := by
  apply descend_loop11.fixpoint_induct g reader k n n1
    (motive := fun loop => ∀ i w, CarriesWork x reader w (loop i w))
  · frame_admissible
  · child_step

theorem children12 (n : graph.Node) (c : graph.Chain) :
    ∀ i w, CarriesWork x reader w (descend_loop12 i g reader n c w) := by
  apply descend_loop12.fixpoint_induct g reader n c
    (motive := fun loop => ∀ i w, CarriesWork x reader w (loop i w))
  · frame_admissible
  · child_step

end RustM4.Access.Ports
