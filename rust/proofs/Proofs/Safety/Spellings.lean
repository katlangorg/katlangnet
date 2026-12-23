import Proofs.Elaboration

/-! Safety of name operations is independent of the M2 ASCII
alphabet. Include both failed range reads and dissimilar lengths. -/

namespace RustM3.Safety

open Aeneas.Std katlang_kernel RustM2

section

variable {text : Text}

theorem rangeTotal (text : Text) (s : source.Span) :
    ∃ r, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice U16)
      text ⟨s.start,s.end⟩ = .ok r := by
  change ∃ r, core.slice.index.SliceIndexRangeUsizeSlice.get ⟨s.start,s.end⟩ text = .ok r
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get
  split <;> exact ⟨_,rfl⟩

theorem sameTotal (text : Text) (s t : source.Span) :
    ∃ same, source.same text s t = .ok same := by
  obtain ⟨a,left⟩ := rangeTotal text s
  obtain ⟨b,right⟩ := rangeTotal text t
  cases a with
  | none => exact ⟨false,by simp [source.same,left]⟩
  | some l =>
    cases b with
    | none => exact ⟨false,by simp [source.same,left,right]⟩
    | some r =>
      have cmp : ∀ x y, WP.spec (core.cmp.PartialEqU16.ne x y) (fun n => n = true ↔ ¬x = y) := by
        intro x y
        change WP.spec (.ok (decide (¬ x = y))) _
        simp [WP.spec_ok]
      obtain ⟨x,eq,_⟩ := RustBinder.total
        (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU16 l r cmp)
      exact ⟨x,by simp only [source.same,left,right,bind_ok,eq]⟩

theorem settingTotal (text : Text) (loc : source.Span) :
    ∃ setting, source.setting text loc = .ok setting := by
  obtain ⟨a,atName⟩ := rangeTotal text loc
  cases a with
  | none => exact ⟨true,by simp [source.setting,atName]⟩
  | some units =>
    simp only [source.setting,atName,bind_ok,ordinal_ascii,lift]
    split <;> exact ⟨_,rfl⟩

end

/-! An arbitrary lookup that succeeds returns an in-bounds index.
This argument needs no spelling hypothesis. -/

section

variable {text : Text} {id : source.Span} {ps : Elab.Params}

theorem findParameter (text : Text) (id : source.Span)
    (it : Elab.Counter) (h : Rest it.iter ps) (len : it.count.val + ps.length ≤ Usize.max) :
    ∃ o, elaboration.lookup_loop it text id = .ok o ∧
      ∀ i, o = some i → i.val < it.count.val + ps.length := by
  induction ps generalizing it with
  | nil =>
    rw [elaboration.lookup_loop,Elab.endParameters h]
    exact ⟨none,by simp,by simp⟩
  | cons p ps ih =>
    obtain ⟨j,get,hj,step⟩ := Elab.nextParameter h len
    obtain ⟨same,eq⟩ := sameTotal text p.name id
    rw [elaboration.lookup_loop,get]
    cases same with
    | true => exact ⟨some it.count,by simp [eq],by simp⟩
    | false =>
      obtain ⟨x,run,bound⟩ := ih j hj (by simp at len;omega)
      refine ⟨x,by simp [eq,run],?_⟩
      intro i atI
      have := bound i atI
      simp only [List.length_cons];omega

theorem lookupTotal (text : Text) (id : source.Span) (s : Slice syntax.Parameter) :
    ∃ o, elaboration.lookup text s id = .ok o ∧
      ∀ i, o = some i → i.val < s.val.length := by
  have h := findParameter text id ⟨⟨s,0⟩,0#usize⟩ (rest_start _) (by simp)
  simpa [elaboration.lookup,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using h

theorem resolveTotal (text : Text) (s : Slice syntax.Parameter) (term : syntax.Term) :
    (∃ l, elaboration.resolve text s term = .ok (.Err l) ∧ l ≠ .Invariant) ∨
    (∃ b, elaboration.resolve text s term = .ok (.Ok b) ∧
      ∀ i, b = .Parameter i → i.val < s.val.length) := by
  cases term with
  | Literal => exact .inr ⟨_,rfl,by simp⟩
  | Nullary => exact .inl ⟨_,rfl,by simp⟩
  | Reference n =>
    obtain ⟨o,run,ok⟩ := lookupTotal text n s
    rw [elaboration.resolve,run,bind_ok]
    cases o with
    | none => exact .inl ⟨_,rfl,by simp⟩
    | some i => exact .inr ⟨_,rfl,by simpa using ok⟩

end

/-! No lexical assumptions are required for safe signature traversal
or for knowing the tags on the accepting path. -/

section

variable {text : Text} {ps : Elab.Params}

theorem tagVector (text : Text) (s : Slice syntax.Parameter)
    (ps seen : Elab.Params) (eq : s.val = seen ++ ps)
    (it : Elab.Counter) (h : Rest it.iter ps) (index : it.count.val = seen.length)
    (tags : Elab.Tags) (kinds : tags.val = Elab.typed text seen) :
    elaboration.signature_loop it text s tags = .ok (.Err .Repeated) ∨
    (∃ w, elaboration.signature_loop it text s tags = .ok (.Ok w) ∧
      w.val = Elab.typed text s.val) := by
  induction ps generalizing it seen tags with
  | nil =>
    have : s.val = seen := by simpa using eq
    refine .inr ⟨tags,?_,by rw [this,kinds]⟩
    rw [elaboration.signature_loop,Elab.endParameters h]
    simp
  | cons p ps ih =>
    have b := s.property
    rw [eq,List.length_append,List.length_cons] at b
    obtain ⟨j,get,hj,jn⟩ := Elab.nextParameter h (by rw [index,List.length_cons];exact b)
    obtain ⟨pre,range,_⟩ := readRange s (lo := 0#usize) (hi := it.count)
      (by simp) (by simp [eq,index])
    obtain ⟨o,find,_⟩ := lookupTotal text p.name pre
    rw [elaboration.signature_loop,get]
    cases o with
    | some => exact .inl (by simp [range,find,core.option.Option.is_some])
    | none =>
      let k := RustBinder.classify (.bind (ident text p.name) p.collecting)
      have len : tags.val.length = seen.length := by simp [kinds,Elab.typed,patterns]
      obtain ⟨w,add,hw⟩ := push tags k (by omega)
      have typed' : w.val = Elab.typed text (seen ++ [p]) := by simp [hw,kinds,Elab.typed,patterns,k]
      have r := ih (seen ++ [p]) (by simp [eq]) j hj (by simp [jn,index]) w typed'
      simpa [range,find,core.option.Option.is_some,Elab.tag text p,add,k] using r

theorem signatureTotal (text : Text) (s : Slice syntax.Parameter) :
    elaboration.signature text s = .ok (.Err .Repeated) ∨
    (∃ w, elaboration.signature text s = .ok (.Ok w) ∧ w.val = Elab.typed text s.val) := by
  have r := tagVector text s s.val [] rfl ⟨⟨s,0⟩,0#usize⟩ (rest_start _) (by simp)
    (alloc.vec.Vec.new _) (by simp [Elab.typed,patterns])
  simpa [elaboration.signature,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default] using r

end

end RustM3.Safety
