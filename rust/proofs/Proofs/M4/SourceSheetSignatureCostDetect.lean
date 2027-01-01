import Proofs.M4.SourceSheetSignatureCostVisits

/-! Detection starts from the fresh identity map. The optional second
level includes the formal read, independently of the spelling. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open SourceSheetAnswers (itemAt)

variable {o : Opening}

private theorem initial (q : Detected o) :
    Copies q.toSettled (fun _ => False) q.empty o.l.program := by
  obtain ⟨_,again,place⟩ := Configured.fresh_map o.s.program o.start.fields.map
  cases Result.ok_injective (again.symm.trans q.extendMap)
  have init := o.start.fields.map
  have none : o.s.map.places.val = [] := by
    unfold overlay.Map.empty at init
    obtain ⟨_,_,init⟩ := returned init
    rw [←Result.ok_injective init]
    rfl
  refine ⟨.refl _ _,fun i x get => ?_⟩
  rw [←o.start.fields.table] at get
  exact ⟨_,place.fresh i (by simp [none]) (List.getElem?_eq_some_iff.mp get).1,rfl,
    fun _ t => t,False.elim⟩

theorem detect (q : Detected o) (ready : Share o q.a 2) :
    ∃ P, Copies q.toSettled P q.map q.h ∧
      ∀ d, o.c = some d → ∀ k, Reads o.l.program d.item k → P d.item := by
  have run := q.detect
  rw [o.start.fields.table,overlay.Map.detect] at run
  obtain ⟨_,start,run⟩ := returned run
  cases Result.ok_injective start
  have rest := rest_start (alloc.vec.Vec.deref q.u.order)
  rw [deref_val,q.order.1] at rest
  obtain ⟨_,go,tail⟩ := RustM2.more rest
  rw [overlay.Map.detect_loop,go,bind_ok] at run
  obtain ⟨⟨_,_⟩,root,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_,_,one⟩ := level ready (initial q) root
  cases h : o.c with
  | none =>
    simp [h] at tail
    rw [overlay.Map.detect_loop,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨_,one,by simp⟩
  | some d =>
    simp only [h,Option.map_some,Option.toList_some] at tail
    obtain ⟨_,next,last⟩ := RustM2.more tail
    rw [overlay.Map.detect_loop,next,bind_ok] at run
    obtain ⟨⟨_,_⟩,child,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    rw [overlay.Map.detect_loop,exhausted last,bind_ok] at run
    cases Result.ok_injective run
    obtain ⟨l,at_,two⟩ := level ready one child
    refine ⟨_,two,fun e eq k read => ?_⟩
    cases Option.some.inj eq
    obtain ⟨v,get,mem⟩ := itemAt q.toSettled h read
    obtain ⟨_,seen,same⟩ := levelAt q.toSettled get
    cases Result.ok_injective (seen.symm.trans at_)
    have stable := congrArg scope.Level.occurrences same
    change l.occurrences = v.occurrences at stable
    exact .inl (by rw [stable]; exact mem)

end RustM4.Sheet.SourceSheetSignatureCost
