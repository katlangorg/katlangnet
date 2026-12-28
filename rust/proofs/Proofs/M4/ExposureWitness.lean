import Proofs.M4.Joint
import Proofs.M4.Inaccessible

/-! A direct capture and the same member read from outside. These
witnesses use the imported judgment and its actual fuel. The generic
round bridge below also exercises a member with a nonempty owner list. -/

namespace RustM4.Access.Judgment.Witness

open Aeneas.Std katlang_kernel KatLang KatLang.NavigationSourceDomain

def body := alg [] [] [] [.param "p"]

def plain : Expr := .algorithmExpr (alg ["p"] [] [publicProp "B" body] [.resolve "B"])

def marked : Expr := .algorithmExpr (alg ["p"] []
    [KatLang.NavigationSourceDomain.PropDef.withRequirements (publicProp "B" body) [("p",0)]] [.resolve "B"])

def outside : Expr := .algorithmExpr (alg [] [] [privateProp "Outer"
    (alg ["p"] [] [publicProp "B" body] [.resolve "B"])] [.dotCall (.resolve "Outer") "B" none])

def other : Expr := .algorithmExpr (alg [] [] [privateProp "Outer"
    (alg ["p"] [] [publicProp "B" body] [.resolve "B"])] [.call (.resolve "Outer") [.num 7]])

#guard (neverPassingReads outside).map (·.map (·.member)) == some ["B"]
#guard neverPassingFree other

def binding : Need := ⟨7#usize,0#usize⟩
def pathsAt (id : graph.Instance) : Path :=
  if id = 0#usize then [some id] else [some id,some 0#usize]

def params : Port := ⟨.Outside 1#usize,
  alloc.vec.Vec.from [binding] (by simp;have := RustM2.room;omega),alloc.vec.Vec.new _⟩

def top : Port := ⟨.Outside 0#usize,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

def table : Levels := ⟨alloc.vec.Vec.from [⟨none,false⟩,⟨some 0#usize,false⟩]
    (by simp;have := RustM2.room;omega)⟩

def one (codes : Map) : Model :=
  ⟨⟨table,pathsAt,[top,params],codes,[]⟩,[⟨1#usize,0#usize,["#",propertySegment "B"]⟩],[binding],fun n => if n = 7#usize then "p" else "other"⟩

def shape (e : Expr) := e = plain ∨ e = marked

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2600000 in
theorem first : installed [] plain = (marked,true) := by rfl

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2600000 in
theorem second : installed [] marked = (marked,true) := by rfl

theorem different : (memberExposures marked == memberExposures plain) = false := by decide +kernel
theorem stable : (memberExposures marked == memberExposures marked) = true := by decide +kernel

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2600000 in
theorem checked : chkExpr (.exposure ruleMode) [] marked = true := by rfl

end RustM4.Access.Judgment.Witness
