import Proofs.Ground

/-! The closed head is a valid, ordinary KatLang parameter level. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution

open ParameterPattern

def formals (t : Text) (ps : Elab.Params) : List ParameterPattern :=
  fromParameters (ps.map (param t))

@[simp] theorem formals_nil (t : Text) : formals t [] = [] := rfl
@[simp] theorem formals_cons (t : Text) (p : syntax.Parameter) (ps : Elab.Params) :
    formals t (p :: ps) = .capture (param t p) :: formals t ps := rfl

theorem formal_patterns (t : Text) (ps : Elab.Params) :
    (formals t ps).map NeedPattern.ofParameter = patterns t ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [formals_cons,List.map_cons,ih]
    cases h : p.collecting <;> simp [param,patterns,h,NeedPattern.ofParameter]

theorem counts (t : Text) (ps : Elab.Params) :
    collectingCaptureCountAtCurrentLevel (formals t ps) = collectors ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [formals_cons,collectingCaptureCountAtCurrentLevel,ih]
    cases h : p.collecting <;> simp [param,collectors,h,Nat.add_comm]

theorem occurrences (t : Text) (ps : Elab.Params) (n : String) :
    anyNameOccurrences n (formals t ps) = (names t ps).count n := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [formals_cons,anyNameOccurrences,nameOccurrences,ih]
    simp [param,names,List.count_cons,Nat.add_comm]

structure AdmittedHead (qs : List ParameterPattern) : Prop where
  group : anyHasSingletonSequenceGroup qs = false
  collector : hasMultipleCollectingCapturesAtAnyLevel qs = false
  repeated : signatureViolation? qs = none
  noMeta : metaViolation? qs = none

theorem empty_head : AdmittedHead [] := by constructor <;> rfl

theorem admitted_head (t : Text) (ps : Elab.Params) (unique : (names t ps).Nodup)
    (valid : collectors ps ≤ 1) : AdmittedHead (formals t ps) := by
  have simple : anyHasSingletonSequenceGroup (formals t ps) = false := by
    clear unique valid
    induction ps <;> simp_all [anyHasSingletonSequenceGroup,hasSingletonSequenceGroup]
  have noNested : anyHasMultipleCollectingLevel (formals t ps) = false := by
    clear simple unique valid
    induction ps <;> simp_all [anyHasMultipleCollectingLevel,hasMultipleCollectingLevel]
  have one : hasMultipleCollectingCapturesAtAnyLevel (formals t ps) = false := by
    simp [hasMultipleCollectingCapturesAtAnyLevel,counts,noNested,valid]
  have noRepeats : hasRepeatedCaptureNameIncludingCollecting (formals t ps) = false := by
    apply List.any_eq_false.mpr
    intro n _
    have := List.nodup_iff_count_le_one.mp unique n
    simp [occurrences]
    omega
  have noMeta : (formals t ps).find? hasNestedMeta = none := by
    apply List.find?_eq_none.mpr
    simp [formals,fromParameters,hasNestedMeta]
  have plain : topLevelMetaNames (formals t ps) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro p mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hq
    cases h : x.collecting <;> simp [param,h]
  exact ⟨simple,one,by simp [signatureViolation?,simple,one,noRepeats],
    by simp [metaViolation?,noMeta,plain]⟩

end Execution
end RustM2
