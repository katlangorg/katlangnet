import Proofs.M4.ExposureExample

/-! Repeated display paths identify neither a member nor its owner.
Here both levels have a parameter named p. Only the first B uses it. -/

namespace RustM4.Access.Judgment.Witness

open Aeneas.Std katlang_kernel KatLang KatLang.NavigationSourceDomain

def constantB := publicProp "B" (alg [] [] [] [.boolLiteral true])
def siblings : Expr := .listLiteral [plain,.algorithmExpr (alg ["p"] [] [constantB] [.resolve "B"])]
def siblingResult : Expr := .listLiteral [marked,.algorithmExpr (alg ["p"] [] [constantB] [.resolve "B"])]

def armsOf (firstB : PropDef) : Expr :=
  .algorithmExpr (.conditional none []
    [⟨.bind "p",alg [] [] [firstB] [.resolve "B"]⟩,
     ⟨.litBool true,alg [] [] [constantB] [.resolve "B"]⟩] none)

def twice (codes : Map) (path : List String) (arm : Bool) : Model :=
  let v := one codes
  let outsideB := if arm then 4#usize else 0#usize
  let outsideC := if arm then 5#usize else 2#usize
  let levels : Levels := ⟨alloc.vec.Vec.from
    [⟨none,false⟩,⟨some outsideB,false⟩,⟨none,false⟩,⟨some outsideC,false⟩,
     ⟨some 0#usize,false⟩,⟨some 2#usize,false⟩]
    (by simp;have := RustM2.room;omega)⟩
  let parents (i : graph.Instance) : Path :=
    if i = 4#usize then [some i,some 0#usize] else
    if i = 5#usize then [some i,some 2#usize] else [some i]
  let paths (i : graph.Instance) : Path :=
    if i = 1#usize then some i :: parents outsideB else
    if i = 3#usize then some i :: parents outsideC else parents i
  let blank (i : graph.Instance) : Port := ⟨.Outside i,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩
  { v with
    publicSlots := [⟨1#usize,outsideB,path⟩,⟨3#usize,outsideC,path⟩]
    network := { v.network with levels,paths,ports :=
      [top,params,blank 2#usize,blank 3#usize,blank 4#usize,blank 5#usize] }
    binders := [binding,⟨7#usize,2#usize⟩] }

def twoRows (path : List String) (arm : Bool) : List MemberExposure :=
  [⟨path,.localCapturedAncestorParams ["p"],some [("p",some (if arm then 1 else 0))]⟩,⟨path,.exported,none⟩]

theorem twoSlots {e path} {arm : Bool} (codes : Map) (both : memberExposures e = twoRows path arm) :
    Aligned (twice codes path arm) e ∧ reported (twice codes path arm) e 1#usize binding ∧
    ∀ n, ¬ reported (twice codes path arm) e 3#usize n := by
  constructor
  · refine ⟨by simp [twice],?_⟩
    rw [both]
    refine .cons ⟨rfl,?_,?_,?_,?_⟩ (.cons ⟨rfl,rfl⟩ .nil)
    · exact List.cons_ne_nil _ _
    · exact List.nodup_singleton _
    · rfl
    intro o mem
    have eq : o = ("p",some (if arm then 1 else 0)) := List.mem_singleton.mp mem
    exact ⟨binding,List.mem_cons_self,if arm then 1 else 0,eq,by cases arm <;> rfl⟩
  constructor
  · refine ⟨(_,0),List.mem_zipIdx_iff_getElem?.mpr rfl,rfl,?_,by rw [both];rfl,rfl,if arm then 1 else 0,by cases arm <;> rfl,?_⟩
    exact List.mem_singleton_self _
  intro n
  simp [reported,twice,both,twoRows,List.zipIdx_cons,cites]

private theorem in_one_round (input output : Expr)
    (erased : eraseExposure input = input) (plainTree : unwiredExpr input = true)
    (added : mapExpr deriveRule [] input = (output,true))
    (different : (memberExposures output == memberExposures input) = false)
    (settled : mapExpr deriveRule [] output = (output,true))
    (stable : (memberExposures output == memberExposures output) = true)
    (checked : chkExpr (.exposure ruleMode) [] output = true) :
    deriveExposure input [] = .complete output 1 := by
  rw [deriveExposure,erased,deriveErasedExposure]
  simp only [plainTree,Bool.not_true,Bool.false_eq_true,ite_false]
  change deriveExposureRounds [] (_ + 2) 0 input = _
  rw [deriveExposureRounds,added]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false,different]
  rw [deriveExposureRounds,settled]
  simp [stable,checked]

set_option maxRecDepth 4600 in
set_option maxHeartbeats 5000000 in
theorem sibling_positions (codes : Map) :
    let m := twice codes ["#",propertySegment "B"] false
    ∃ c r, deriveExposure siblings [] = .complete c r ∧ Aligned m c ∧
      reported m c 1#usize binding ∧ ∀ n, ¬ reported m c 3#usize n := by
  refine ⟨siblingResult,1,?_,?_⟩
  · apply in_one_round
    · rfl
    · decide +kernel
    · rfl
    · decide +kernel
    · rfl
    · decide +kernel
    · rfl
  exact twoSlots codes rfl

set_option maxRecDepth 4600 in
set_option maxHeartbeats 5000000 in
theorem branch_positions (codes : Map) :
    let m := twice codes ["#","#",propertySegment "B"] true
    ∃ c r, deriveExposure (armsOf (publicProp "B" body)) [] = .complete c r ∧ Aligned m c ∧
      reported m c 1#usize binding ∧ ∀ n, ¬ reported m c 3#usize n := by
  refine ⟨armsOf (KatLang.NavigationSourceDomain.PropDef.withRequirements (publicProp "B" body)
    [("p",1)]),1,?_,?_⟩
  · apply in_one_round
    · rfl
    · decide +kernel
    · simp only [armsOf,mapExpr,mapAlg,mapBranches,KatLang.Pattern.boundNames]
      rfl
    · decide +kernel
    · simp only [armsOf,mapExpr,mapAlg,mapBranches,KatLang.Pattern.boundNames]
      rfl
    · decide +kernel
    · simp only [armsOf,chkExpr,chkAlg,chkBranches,KatLang.Pattern.boundNames]
      rfl
  exact twoSlots codes rfl

end RustM4.Access.Judgment.Witness
