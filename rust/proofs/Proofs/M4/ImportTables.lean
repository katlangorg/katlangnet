import Proofs.M4.ExtentComplete
import Proofs.M4.OperandReached
import Proofs.M4.PatternSlotReached
import Proofs.M4.ShellRecords
import Proofs.M4.Lowering

/-! A parsed module can start at any five arena offsets. The initial
parser budget supplies the spelling and numeral facts. For a nonempty
prefix we additionally need the actual bounds on every raw address,
including abandoned expressions and nested pattern lists. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel Lowering ParserRoom

variable {u : graph.Unit} {g a : graph.Graph} {t : RustM3.Units}
  {d : raw.Document} {cap : Usize} {profile : reader.Profile}

private theorem form {f : raw.Form} (old : Lowering.Fits (baseOf 0#usize a) t d f)
    (operands : Operands.Children d.tree f)
    (rows : Configured.Absent.Indexed d.tree f) (blocks : Shells.Form d.tree f)
    (nodes : g.nodes.val.length + d.tree.nodes.val.length ≤ Usize.max)
    (bundles : g.rows.val.length + d.tree.bundles.val.length ≤ Usize.max)
    (links : g.links.val.length + d.tree.links.val.length ≤ Usize.max)
    (bodies : g.bodies.val.length + d.tree.bodies.val.length ≤ Usize.max) :
    Lowering.Fits (baseOf u g) t d f := by
  cases f with
  | Block i =>
    have inside := (blocks i rfl).1
    simp only [Lowering.Fits,Room,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length]
    omega
  | Dot x s args y =>
    obtain ⟨_,spelling,_,_⟩ := old
    obtain ⟨left,right⟩ := operands
    unfold Operands.Inside at left right
    simp only [Lowering.Fits,Room,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length]
    refine ⟨by omega,spelling,by omega,?_⟩
    rintro i rfl
    change i.val < d.tree.bundles.val.length at rows
    omega
  | Number | Text | Boolean | Empty | Resolve | Load | Placeholder => exact old
  | _ =>
    simp only [Lowering.Fits,Room,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length,
      Operands.Children,Operands.Inside,Configured.Absent.Indexed] at operands rows ⊢
    omega

theorem tables (read : parser.parse t cap profile = .ok d)
    (old : FitsTables 0#usize a t d) (room : Space g (allocationCount d))
    (chain : g.links.val.length + d.tree.links.val.length ≤ Usize.max) :
    FitsTables u g t d ∧ FitsBodies (baseOf u g) g.next_identity.val d.tree := by
  unfold allocationCount at room
  obtain ⟨_,_,_,_,_,_,_⟩ := room
  have operands := Operands.parsed read
  have valid := Extent.indices read
  have shells := (Shells.links read).1
  refine ⟨⟨by omega,by omega,chain,by omega,by omega,?_,?_,?_,?_⟩,⟨?_,by omega,?_⟩⟩
  · intro e mem
    exact form (old.forms e mem) (operands.nodes e mem) (valid.terms e mem)
      (shells.blocks e mem) (by omega) (by omega) chain (by omega)
  · intro v mem n use
    have := operands.rows v mem n use
    unfold Operands.Inside at this
    simp only [Room,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length]
    omega
  · intro v mem l use
    have := operands.links v mem l use
    unfold Operands.Inside at this
    simp only [Room,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length]
    omega
  · intro v mem p use
    have nested := (PatternSlots.parsed read).nested v mem p use
    have prior := old.heads v mem p use
    cases p <;> first | exact prior | (simp only [PatternSlots.Nested,Heads.Present,
      baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length] at nested ⊢; omega)
  · simp only [baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length]
    omega
  · intro s mem
    obtain ⟨_,_⟩ := valid.rows s mem
    simp only [Room,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length]
    constructor <;> omega

end RustM4.SourceImage.Imported
