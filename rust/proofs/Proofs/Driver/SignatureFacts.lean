import Proofs.Driver.LevelFacts
import Proofs.Driver.KeyProof
import Proofs.Names.Index

/-! The facts used by family checks follow from all written parameter lists. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {w : SourceFile} {p a : Point}

variable {ps : List Pat}

abbrev levelsOf (ps : List Pat) := ps :: restLevels ps
abbrev interim (ps : List Pat) := repair false false ps

theorem collected (ps : List Pat) : collectorsFixed (levelsOf ps) = levelsOf (interim ps) := by
  simp only [levelsOf,collectorsFixed,List.map_cons,interim,restRepair]

structure MeasuredHead (s : Source) (ps : List Pat) (h : Head) : Prop where
  eligible : h.facts.ordinary = Clauses.allEligible ps
  immediate : h.facts.direct_collector = ps.any matchesCollect
  marked : h.facts.meta = (flattened ps).any metaBinder
  covers : h.facts.catch_all = catchAll s (interim ps)
  first : h.facts.first_binding = ((flattened ps).filterMap patternName).head?
  code : HasKey s (interim ps) h.shape
  too : h.excess = excess ps
  duplicate : excess ps = false → h.repeated_collector = repeated s ps matchesCollect
  remove : (h.bad_meta && h.facts.ordinary) = removeMeta s ps

variable {h : Head} {n id : Usize}

theorem matters (w : SourceFile) (ps : List Pat) (h : Head) (start : Bool)
    (fact : Examined w.s start ((interim ps).any matchesCollect)
      ((restLevels (interim ps)).flatten.any metaBinder) (levelsOf (interim ps)).flatten h) :
    (h.bad_meta && h.facts.ordinary) = removeMeta w.s ps := by
  have perm := orderVisit (interim ps)
  have simple : h.facts.ordinary = Clauses.allEligible ps := by
    rw [fact.simple,allOrder perm,←canGroup,repairEligible]
  rw [simple,Bool.and_comm,removeMeta]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [fact.rejected,nestedMeta,sameClash perm,←conflict,sameMetaName,Bool.or_eq_true]

theorem measuredHead
    (ordered : InOrder w p a ps)
    (size : n.val = ps.length)
    (doneLevels : ExaminedLevels w.s (classOf w.s (levelsOf (interim ps)).flatten)
      (n != 0#usize) false false true [] (Fragment.stampHead id n) 0 (levelsOf (interim ps)) h)
    (too : h.excess = excess ps) :
    MeasuredHead w.s ps h := by
  have perm := orderVisit (interim ps)
  have start : (n != 0#usize) = !(interim ps).isEmpty := by
    rw [Bool.eq_iff_iff]
    simp [eqval,size,← List.length_eq_zero_iff,interim,repair_length]
  have fact : Examined w.s (!(interim ps).isEmpty) ((interim ps).any matchesCollect)
      ((restLevels (interim ps)).flatten.any metaBinder) (levelsOf (interim ps)).flatten h := by
    simpa [start,onTop,insideMeta,levelsOf] using doneLevels.fact
  constructor
  · rw [fact.simple,allOrder perm,←canGroup,repairEligible]
  · rw [fact.immediate,levelCollectors];rfl
  · rw [fact.hasMeta,anyOrder perm,repairedMeta];rfl
  · exact fact.covers.trans (catchesTop w.s _)
  · rw [sameNameSites (repairPlace false false ps)]
    exact (Trail.repair ordered (repairPlace false false ps)).first
      (fact.first.perm (perm.filterMap patternName))
  · obtain ⟨xs,ys,code,sy,co⟩ := doneLevels.code
    change Names.digits _ = [] ++ xs at sy
    change Names.digits _ = [] ++ ys at co
    rw [List.nil_append] at sy co
    rw [HasKey,sy,co]
    exact code
  · exact too
  · intro valid
    apply Bool.eq_iff_iff.mpr
    rw [fact.repeated,sameClash perm,interim,untouchedCollector valid,conflict]
  exact matters w ps h _ fact

end

/-! The family receives the repaired parameters and the facts relevant for that head. -/

section

variable {z : Reader}

variable {ps : List Pat}

structure CheckedFacts (s : Source) (ps : List Pat) (f : Facts) (k : catalog.Key)
    (clean : Prop) : Prop where
  eligible : f.ordinary = Clauses.allEligible ps
  immediate : f.direct_collector = ps.any matchesCollect
  marked : f.meta = (flattened ps).any metaBinder
  first : f.first_binding = ((flattened ps).filterMap patternName).head?
  covers : clean → f.catch_all = catchAll s ps
  code : clean → HasKey s ps k

variable {s : Source} {f : Facts} {k : catalog.Key} {h : Head} {clean sure : Prop}

theorem CheckedFacts.use (z : CheckedFacts s ps f k clean) (enough : sure → clean) :
    CheckedFacts s ps f k sure :=
  ⟨z.eligible,z.immediate,z.marked,z.first,z.covers ∘ enough,z.code ∘ enough⟩

abbrev finalParams (s : Source) (ps : List Pat) := repair (removeMeta s ps) false ps

def finalFacts (s : Source) (ps : List Pat) (h : Head) :=
  if removeMeta s ps then {h.facts with «meta» := false} else h.facts

theorem MeasuredHead.finished (z : MeasuredHead s ps h)
    (clear : clean → removeMeta s ps = false) :
    CheckedFacts s (finalParams s ps) (finalFacts s ps h) h.shape clean := by
  constructor
  · rw [repairEligible]
    unfold finalFacts;split <;> exact z.eligible
  · rw [levelCollectors]
    unfold finalFacts;split <;> exact z.immediate
  · rw [repairedMeta]
    unfold finalFacts
    cases removeMeta s ps <;> simp [z.marked]
  · rw [←sameNameSites (repairPlace (removeMeta s ps) false ps)]
    unfold finalFacts;split <;> exact z.first
  · intro good
    unfold finalParams finalFacts
    rw [clear good]
    exact z.covers
  intro good
  unfold finalParams
  rw [clear good]
  exact z.code

theorem finalLevels (s : Source) (ps : List Pat) :
    (levelsOf (finalParams s ps)).length = (levelsOf ps).length := by
  simp only [levelsOf,finalParams,List.length_cons,restRepair,List.length_map]

theorem finalPieces (s : Source) (ps : List Pat) :
    pieces (finalParams s ps) = pieces ps := by
  rw [pieces,pieces,repairFlatLength]

end

/-! Duplicate membership ignores recovered arms and uses the grammar's equivalence. -/

section

variable {ps : List Pat} {i : Nat}

variable {s : Source} {k d : catalog.Key} {c : catalog.Catalog} {arms : List Syntax.Arm}
  {head : Syntax.Head} {body : Syntax.Scope}

/-- A family catalog contains the match classes of exactly its
intact heads. Recovered heads have no effect on future matches. -/
structure ArmKeys (s : Source) (c : catalog.Catalog) (arms : List Syntax.Arm) : Prop where
  index : Names.Indexed c
  size : c.keys.val.length ≤ arms.length
  matchesQuery : ∀ ⦃ps k⦄, HasKey s ps k → (k ∈ c.keys.val ↔ presentIn s ps arms = true)

theorem noKeys (s : Source) : ArmKeys s Names.blank [] :=
  ⟨Names.empty,le_rfl,fun _ _ _ => by simp [Names.blank,presentIn]⟩

theorem ArmKeys.ignore (h : ArmKeys s c arms) (bad : head.recovered = true) :
    ArmKeys s c (arms++[.mk head body]) := by
  refine ⟨h.index,h.size.trans (by simp),?_⟩
  intro ps k code
  rw [h.matchesQuery code]
  simp [presentIn,Grammar.armHead,bad]

theorem ArmKeys.add (h : ArmKeys s c arms) (good : head.recovered = false)
    (code : HasKey s head.parameters k) (room : arms.length < Usize.max) (body : Syntax.Scope) :
    ∃ i lookup, catalog.Catalog.intern c k = .ok ((i,!presentIn s head.parameters arms),lookup) ∧
      ArmKeys s lookup (arms++[.mk head body]) := by
  obtain ⟨i,fresh,d,run,ok,get,law⟩ := Names.intern h.index k (h.size.trans_lt room)
  have old := h.matchesQuery code
  have mem := List.mem_of_getElem? get
  have eq : fresh = !presentIn s head.parameters arms := by
    cases fresh with
    | false =>
      change d = c at law
      rw [law] at mem
      simp [old.mp mem]
    | true =>
      change k ∉ c.keys.val ∧ _ at law
      have ne : presentIn s head.parameters arms ≠ true := mt old.mpr law.1
      simp [ne]
  refine ⟨i,d,by rw [←eq];exact run,ok,?_,?_⟩
  · have := h.size
    split at law
    · simp [law.2.2,this]
    subst d
    exact this.trans (by simp)
  intro ps query valid
  have next : query ∈ d.keys.val ↔ query ∈ c.keys.val ∨ k = query := by
    split at law
    · simp [law.2.2,eq_comm]
    subst d
    exact ⟨Or.inl,fun h => h.elim id (fun e => e ▸ mem)⟩
  rw [next,h.matchesQuery valid,keyAgreement code valid]
  simp [presentIn,Grammar.armHead,good]
  exact or_congr Iff.rfl (decide_eq_true_iff.symm)

end

end RustM3.Driver
