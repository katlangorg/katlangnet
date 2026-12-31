import Proofs.M4.SourceRunsRefused

/-! MOD-10: three errors that no module can change. They are reported before any request. -/

open Aeneas Aeneas.Std Result

copy_text early_x_absent := RustM4.Required.fixedText "x" .absent
copy_text error_x_absent := RustM4.Required.beforeError "x" .absent
copy_text early_x_ambiguous := RustM4.Required.fixedText "x" .ambiguous
copy_text error_x_ambiguous := RustM4.Required.beforeError "x" .ambiguous
copy_text early_x_directive := RustM4.Required.fixedText "x" .directive
copy_text error_x_directive := RustM4.Required.beforeError "x" .directive
copy_text early_px_absent := RustM4.Required.fixedText "~x" .absent
copy_text error_px_absent := RustM4.Required.beforeError "~x" .absent
copy_text early_px_ambiguous := RustM4.Required.fixedText "~x" .ambiguous
copy_text error_px_ambiguous := RustM4.Required.beforeError "~x" .ambiguous
copy_text early_px_directive := RustM4.Required.fixedText "~x" .directive
copy_text error_px_directive := RustM4.Required.beforeError "~x" .directive
copy_text early_xp_absent := RustM4.Required.fixedText "x~" .absent
copy_text error_xp_absent := RustM4.Required.beforeError "x~" .absent
copy_text early_xp_ambiguous := RustM4.Required.fixedText "x~" .ambiguous
copy_text error_xp_ambiguous := RustM4.Required.beforeError "x~" .ambiguous
copy_text early_xp_directive := RustM4.Required.fixedText "x~" .directive
copy_text error_xp_directive := RustM4.Required.beforeError "x~" .directive

namespace RustM4.SourceRuns

open katlang_kernel

noncomputable def early_absent (l : List Nat) (n c : Nat) : Prop :=
  seen (loading l c bare') (KernelRuns.Look.earlyAbsent n (Nat.add n 3) 4 (Vect.of KernelRuns.text.name_g)
    (Vect.of KernelRuns.text.name_foo)) =
      some (least c 1000,least c 1000)

noncomputable def early_ambiguous (l : List Nat) (n c : Nat) : Prop :=
  seen (loading l c bare') (KernelRuns.Look.earlyDouble n (Nat.add n 3) 4 (Vect.of KernelRuns.text.name_g)
    (Vect.of KernelRuns.text.name_foo)) =
      some (least c 1000,least c 1000)

noncomputable def early_directive (l : List Nat) (n c : Nat) : Prop :=
  seen (loading l c bare') (KernelRuns.Look.earlyLoad n (Nat.add n 4) 4 (Vect.of KernelRuns.text.name_g)) =
      some (least c 1000,least c 1000)

private theorem early_x_absent (c : Nat) : early_absent KernelRuns.text.early_x_absent
    KernelRuns.text.error_x_absent.size c :=
  every (Q := early_absent _ _) (by by_running) c
private theorem early_x_ambiguous (c : Nat) : early_ambiguous KernelRuns.text.early_x_ambiguous
    KernelRuns.text.error_x_ambiguous.size c :=
  every (Q := early_ambiguous _ _) (by by_running) c
private theorem early_x_directive (c : Nat) : early_directive KernelRuns.text.early_x_directive
    KernelRuns.text.error_x_directive.size c :=
  every (Q := early_directive _ _) (by by_running) c
private theorem early_px_absent (c : Nat) : early_absent KernelRuns.text.early_px_absent
    KernelRuns.text.error_px_absent.size c :=
  every (Q := early_absent _ _) (by by_running) c
private theorem early_px_ambiguous (c : Nat) : early_ambiguous KernelRuns.text.early_px_ambiguous
    KernelRuns.text.error_px_ambiguous.size c :=
  every (Q := early_ambiguous _ _) (by by_running) c
private theorem early_px_directive (c : Nat) : early_directive KernelRuns.text.early_px_directive
    KernelRuns.text.error_px_directive.size c :=
  every (Q := early_directive _ _) (by by_running) c
private theorem early_xp_absent (c : Nat) : early_absent KernelRuns.text.early_xp_absent
    KernelRuns.text.error_xp_absent.size c :=
  every (Q := early_absent _ _) (by by_running) c
private theorem early_xp_ambiguous (c : Nat) : early_ambiguous KernelRuns.text.early_xp_ambiguous
    KernelRuns.text.error_xp_ambiguous.size c :=
  every (Q := early_ambiguous _ _) (by by_running) c
private theorem early_xp_directive (c : Nat) : early_directive KernelRuns.text.early_xp_directive
    KernelRuns.text.error_xp_directive.size c :=
  every (Q := early_directive _ _) (by by_running) c

private theorem early_absent_case {row : String} {l : List Nat}
    (hl : Spelled (Required.fixedText row .absent) l)
    (small : l.length ≤ 4294967295) {n : Nat}
    (hn : (RustM2.Encoding.units (Required.beforeError row .absent)).length = n) (room : n + 3 ≤ 4294967295)
    (run : ∀ c, early_absent l n c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ a,
      t.val = RustM2.Encoding.units (Required.fixedText row .absent) ∧
      ops.val = [] ∧ table.resources.val = [] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.Early a cap.val row .absent := by
  obtain ⟨g,hg,sg⟩ := submitted KernelRuns.text.name_g.same (by decide)
  obtain ⟨foo,hf,sf⟩ := submitted KernelRuns.text.name_foo.same (by decide)
  obtain ⟨start,hs⟩ := number n (by omega)
  obtain ⟨finish,he⟩ := number (n + 3) room
  refine bare_case hl small (t := Look.earlyAbsent start finish 4#usize g foo)
    (KernelRuns.Look.earlyAbsent.same _ _ hs _ _ he _ _ rfl _ _ sg _ _ sf) cap (run cap.val) ?_
  rintro a _ ⟨ds,es,ls,_,sum,h⟩
  simp only [Look.earlyAbsent,Look.bind_iff] at h
  obtain ⟨r,h1,h2⟩ := h
  obtain ⟨a1,a2,a3,a4,a5,b,m,h3,h4,at_⟩ := Look.refused_ok h1 hg sum (hs.trans hn.symm) (w := 3)
    (by rw [he,hn])
  obtain ⟨field,edge,w,e,i⟩ := Look.lacks_ok h2 hf
  have e : edge = none := by cases edge with
    | none => rfl
    | some => cases e
  subst e
  rw [i] at at_
  exact ⟨a1,a2,a3,a4,a5,b,m,r.1,h3,h4,field,w,at_⟩

private theorem early_ambiguous_case {row : String} {l : List Nat}
    (hl : Spelled (Required.fixedText row .ambiguous) l)
    (small : l.length ≤ 4294967295) {n : Nat}
    (hn : (RustM2.Encoding.units (Required.beforeError row .ambiguous)).length = n) (room : n + 3 ≤ 4294967295)
    (run : ∀ c, early_ambiguous l n c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ a,
      t.val = RustM2.Encoding.units (Required.fixedText row .ambiguous) ∧
      ops.val = [] ∧ table.resources.val = [] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.Early a cap.val row .ambiguous := by
  obtain ⟨g,hg,sg⟩ := submitted KernelRuns.text.name_g.same (by decide)
  obtain ⟨foo,hf,sf⟩ := submitted KernelRuns.text.name_foo.same (by decide)
  obtain ⟨start,hs⟩ := number n (by omega)
  obtain ⟨finish,he⟩ := number (n + 3) room
  refine bare_case hl small (t := Look.earlyDouble start finish 4#usize g foo)
    (KernelRuns.Look.earlyDouble.same _ _ hs _ _ he _ _ rfl _ _ sg _ _ sf) cap (run cap.val) ?_
  rintro a _ ⟨ds,es,ls,_,sum,h⟩
  simp only [Look.earlyDouble,Look.bind_iff] at h
  obtain ⟨r,h1,h2⟩ := h
  obtain ⟨a1,a2,a3,a4,a5,b,m,h3,h4,at_⟩ := Look.refused_ok h1 hg sum (hs.trans hn.symm) (w := 3)
    (by rw [he,hn])
  obtain ⟨field,w,i⟩ := Look.doubles_ok h2 hf
  rw [i] at at_
  exact ⟨a1,a2,a3,a4,a5,b,m,r.1,h3,h4,field,w,at_⟩

private theorem early_directive_case {row : String} {l : List Nat}
    (hl : Spelled (Required.fixedText row .directive) l)
    (small : l.length ≤ 4294967295) {n : Nat}
    (hn : (RustM2.Encoding.units (Required.beforeError row .directive)).length = n) (room : n + 4 ≤ 4294967295)
    (run : ∀ c, early_directive l n c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ a,
      t.val = RustM2.Encoding.units (Required.fixedText row .directive) ∧
      ops.val = [] ∧ table.resources.val = [] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.Early a cap.val row .directive := by
  obtain ⟨g,hg,sg⟩ := submitted KernelRuns.text.name_g.same (by decide)
  obtain ⟨start,hs⟩ := number n (by omega)
  obtain ⟨finish,he⟩ := number (n + 4) room
  refine bare_case hl small (t := Look.earlyLoad start finish 4#usize g)
    (KernelRuns.Look.earlyLoad.same _ _ hs _ _ he _ _ rfl _ _ sg) cap (run cap.val) ?_
  rintro a _ ⟨ds,es,ls,_,sum,h⟩
  simp only [Look.earlyLoad,Look.bind_iff] at h
  obtain ⟨r,h1,h2⟩ := h
  obtain ⟨a1,a2,a3,a4,a5,b,m,h3,h4,at_⟩ := Look.refused_ok h1 hg sum (hs.trans hn.symm) (w := 4)
    (by rw [he,hn])
  rw [Look.unbound_ok h2] at at_
  exact ⟨a1,a2,a3,a4,a5,b,m,r.1,h3,h4,at_⟩

theorem early_errors : ∀ (cap : Usize), ∀ row ∈ ["x","~x","x~"], ∀ fault : Required.FixedError,
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ a,
      t.val = RustM2.Encoding.units (Required.fixedText row fault) ∧
      ops.val = [] ∧ table.resources.val = [] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.Early a cap.val row fault := by
  intro cap row mem fault
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> cases fault
  · exact early_absent_case KernelRuns.text.early_x_absent.same KernelRuns.text.early_x_absent.small
      KernelRuns.text.error_x_absent.length
      (by decide) early_x_absent cap
  · exact early_ambiguous_case KernelRuns.text.early_x_ambiguous.same
      KernelRuns.text.early_x_ambiguous.small KernelRuns.text.error_x_ambiguous.length
      (by decide) early_x_ambiguous cap
  · exact early_directive_case KernelRuns.text.early_x_directive.same
      KernelRuns.text.early_x_directive.small KernelRuns.text.error_x_directive.length
      (by decide) early_x_directive cap
  · exact early_absent_case KernelRuns.text.early_px_absent.same
      KernelRuns.text.early_px_absent.small KernelRuns.text.error_px_absent.length
      (by decide) early_px_absent cap
  · exact early_ambiguous_case KernelRuns.text.early_px_ambiguous.same
      KernelRuns.text.early_px_ambiguous.small KernelRuns.text.error_px_ambiguous.length
      (by decide) early_px_ambiguous cap
  · exact early_directive_case KernelRuns.text.early_px_directive.same
      KernelRuns.text.early_px_directive.small KernelRuns.text.error_px_directive.length
      (by decide) early_px_directive cap
  · exact early_absent_case KernelRuns.text.early_xp_absent.same
      KernelRuns.text.early_xp_absent.small KernelRuns.text.error_xp_absent.length
      (by decide) early_xp_absent cap
  · exact early_ambiguous_case KernelRuns.text.early_xp_ambiguous.same
      KernelRuns.text.early_xp_ambiguous.small KernelRuns.text.error_xp_ambiguous.length
      (by decide) early_xp_ambiguous cap
  · exact early_directive_case KernelRuns.text.early_xp_directive.same
      KernelRuns.text.early_xp_directive.small KernelRuns.text.error_xp_directive.length
      (by decide) early_xp_directive cap

end RustM4.SourceRuns
