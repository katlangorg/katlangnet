import Proofs.M4.SourceRunsRefused

/-! MOD-10: an intrinsic name has no lexical fallback, so the missing or doubled
name is reported at once, although a module can still supply the member. -/

open Aeneas Aeneas.Std Result

copy_text key_string := "string"
copy_text intrinsic_string_f := RustM4.Required.intrinsicText "string" false
copy_text marker_string_f := RustM4.Required.beforeIntrinsic "string" false
copy_text intrinsic_string_t := RustM4.Required.intrinsicText "string" true
copy_text marker_string_t := RustM4.Required.beforeIntrinsic "string" true
copy_text key_Algorithm := "Algorithm"
copy_text intrinsic_Algorithm_f := RustM4.Required.intrinsicText "Algorithm" false
copy_text marker_Algorithm_f := RustM4.Required.beforeIntrinsic "Algorithm" false
copy_text intrinsic_Algorithm_t := RustM4.Required.intrinsicText "Algorithm" true
copy_text marker_Algorithm_t := RustM4.Required.beforeIntrinsic "Algorithm" true
copy_text key_Invoke := "Invoke"
copy_text intrinsic_Invoke_f := RustM4.Required.intrinsicText "Invoke" false
copy_text marker_Invoke_f := RustM4.Required.beforeIntrinsic "Invoke" false
copy_text intrinsic_Invoke_t := RustM4.Required.intrinsicText "Invoke" true
copy_text marker_Invoke_t := RustM4.Required.beforeIntrinsic "Invoke" true
copy_text key_Arguments := "Arguments"
copy_text intrinsic_Arguments_f := RustM4.Required.intrinsicText "Arguments" false
copy_text marker_Arguments_f := RustM4.Required.beforeIntrinsic "Arguments" false
copy_text intrinsic_Arguments_t := RustM4.Required.intrinsicText "Arguments" true
copy_text marker_Arguments_t := RustM4.Required.beforeIntrinsic "Arguments" true

namespace RustM4.SourceRuns

open katlang_kernel

noncomputable def intrinsic_absent (l key : List Nat) (n w c : Nat) : Prop :=
  seen (loading l c bare') (KernelRuns.Look.innerAbsent n (Nat.add n w) 2 1 (Vect.of KernelRuns.text.name_outer)
    (Vect.of KernelRuns.text.name_g) (Vect.of key) false) = some (least c 1000,least c 1000)

noncomputable def intrinsic_double (l key : List Nat) (n w c : Nat) : Prop :=
  seen (loading l c bare') (KernelRuns.Look.innerDouble n (Nat.add n w) 2 1 (Vect.of KernelRuns.text.name_outer)
    (Vect.of KernelRuns.text.name_g) (Vect.of key)) = some (least c 1000,least c 1000)

private theorem intrinsic_string_f (c : Nat) : intrinsic_absent KernelRuns.text.intrinsic_string_f
    KernelRuns.text.key_string KernelRuns.text.marker_string_f.size KernelRuns.text.key_string.size c :=
  every (Q := intrinsic_absent _ _ _ _) (by by_running) c
private theorem intrinsic_string_t (c : Nat) : intrinsic_double KernelRuns.text.intrinsic_string_t
    KernelRuns.text.key_string KernelRuns.text.marker_string_t.size KernelRuns.text.key_string.size c :=
  every (Q := intrinsic_double _ _ _ _) (by by_running) c
private theorem intrinsic_Algorithm_f (c : Nat) : intrinsic_absent KernelRuns.text.intrinsic_Algorithm_f
    KernelRuns.text.key_Algorithm KernelRuns.text.marker_Algorithm_f.size KernelRuns.text.key_Algorithm.size c :=
  every (Q := intrinsic_absent _ _ _ _) (by by_running) c
private theorem intrinsic_Algorithm_t (c : Nat) : intrinsic_double KernelRuns.text.intrinsic_Algorithm_t
    KernelRuns.text.key_Algorithm KernelRuns.text.marker_Algorithm_t.size KernelRuns.text.key_Algorithm.size c :=
  every (Q := intrinsic_double _ _ _ _) (by by_running) c
private theorem intrinsic_Invoke_f (c : Nat) : intrinsic_absent KernelRuns.text.intrinsic_Invoke_f
    KernelRuns.text.key_Invoke KernelRuns.text.marker_Invoke_f.size KernelRuns.text.key_Invoke.size c :=
  every (Q := intrinsic_absent _ _ _ _) (by by_running) c
private theorem intrinsic_Invoke_t (c : Nat) : intrinsic_double KernelRuns.text.intrinsic_Invoke_t
    KernelRuns.text.key_Invoke KernelRuns.text.marker_Invoke_t.size KernelRuns.text.key_Invoke.size c :=
  every (Q := intrinsic_double _ _ _ _) (by by_running) c
private theorem intrinsic_Arguments_f (c : Nat) : intrinsic_absent KernelRuns.text.intrinsic_Arguments_f
    KernelRuns.text.key_Arguments KernelRuns.text.marker_Arguments_f.size KernelRuns.text.key_Arguments.size c :=
  every (Q := intrinsic_absent _ _ _ _) (by by_running) c
private theorem intrinsic_Arguments_t (c : Nat) : intrinsic_double KernelRuns.text.intrinsic_Arguments_t
    KernelRuns.text.key_Arguments KernelRuns.text.marker_Arguments_t.size KernelRuns.text.key_Arguments.size c :=
  every (Q := intrinsic_double _ _ _ _) (by by_running) c

private theorem intrinsic_absent_case {key : String} {l k : List Nat}
    (hl : Spelled (Required.intrinsicText key false) l)
    (small : l.length ≤ 4294967295) (hk : Spelled key k) (sk : k.length ≤ 4294967295) {n w : Nat}
    (hn : (RustM2.Encoding.units (Required.beforeIntrinsic key false)).length = n)
    (hw : (RustM2.Encoding.units key).length = w) (room : n + w ≤ 4294967295)
    (run : ∀ c, intrinsic_absent l k n w c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ a,
      t.val = RustM2.Encoding.units (Required.intrinsicText key false) ∧
      ops.val = [] ∧ table.resources.val = [] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.IntrinsicTiming a cap.val key false := by
  obtain ⟨o,ho,so⟩ := submitted KernelRuns.text.name_outer.same (by decide)
  obtain ⟨g,hg,sg⟩ := submitted KernelRuns.text.name_g.same (by decide)
  obtain ⟨foo,hf,sf⟩ := submitted hk sk
  obtain ⟨start,hs⟩ := number n (by omega)
  obtain ⟨finish,he⟩ := number (n + w) room
  refine bare_case hl small (t := Look.innerAbsent start finish 2#usize 1#usize o g foo false)
    (KernelRuns.Look.innerAbsent.same _ _ hs _ _ he _ _ rfl _ _ rfl _ _ so _ _ sg _ _ sf _ _ rfl) cap (run cap.val) ?_
  rintro a _ ⟨ds,es,ls,_,sum,h⟩
  simp only [Look.innerAbsent,Look.bind_iff] at h
  obtain ⟨r,h1,h2⟩ := h
  obtain ⟨a1,a2,a3,a4,a5,b,i,outer,m,h3,h4,h5,at_⟩ := Look.nested_ok h1 ho hg sum (hs.trans hn.symm)
    (w := (RustM2.Encoding.units key).length) (by rw [he,hn,hw])
  obtain ⟨field,edge,x,e,q⟩ := Look.lacks_ok h2 hf
  have e : edge = none := by cases edge with
    | none => rfl
    | some => cases e
  subst e
  rw [q] at at_
  exact ⟨a1,a2,a3,a4,a5,b,i,outer,m,r.1,field,h3,h4,h5,x,at_⟩

private theorem intrinsic_double_case {key : String} {l k : List Nat}
    (hl : Spelled (Required.intrinsicText key true) l)
    (small : l.length ≤ 4294967295) (hk : Spelled key k) (sk : k.length ≤ 4294967295) {n w : Nat}
    (hn : (RustM2.Encoding.units (Required.beforeIntrinsic key true)).length = n)
    (hw : (RustM2.Encoding.units key).length = w) (room : n + w ≤ 4294967295)
    (run : ∀ c, intrinsic_double l k n w c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ a,
      t.val = RustM2.Encoding.units (Required.intrinsicText key true) ∧
      ops.val = [] ∧ table.resources.val = [] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.IntrinsicTiming a cap.val key true := by
  obtain ⟨o,ho,so⟩ := submitted KernelRuns.text.name_outer.same (by decide)
  obtain ⟨g,hg,sg⟩ := submitted KernelRuns.text.name_g.same (by decide)
  obtain ⟨foo,hf,sf⟩ := submitted hk sk
  obtain ⟨start,hs⟩ := number n (by omega)
  obtain ⟨finish,he⟩ := number (n + w) room
  refine bare_case hl small (t := Look.innerDouble start finish 2#usize 1#usize o g foo)
    (KernelRuns.Look.innerDouble.same _ _ hs _ _ he _ _ rfl _ _ rfl _ _ so _ _ sg _ _ sf) cap (run cap.val) ?_
  rintro a _ ⟨ds,es,ls,_,sum,h⟩
  simp only [Look.innerDouble,Look.bind_iff] at h
  obtain ⟨r,h1,h2⟩ := h
  obtain ⟨a1,a2,a3,a4,a5,b,i,outer,m,h3,h4,h5,at_⟩ := Look.nested_ok h1 ho hg sum (hs.trans hn.symm)
    (w := (RustM2.Encoding.units key).length) (by rw [he,hn,hw])
  obtain ⟨field,x,q⟩ := Look.doubles_ok h2 hf
  rw [q] at at_
  exact ⟨a1,a2,a3,a4,a5,b,i,outer,m,r.1,field,h3,h4,h5,x,at_⟩

theorem intrinsic_timing : ∀ (cap : Usize), ∀ key ∈ ["string","Algorithm","Invoke","Arguments"], ∀ two : Bool,
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ a,
      t.val = RustM2.Encoding.units (Required.intrinsicText key two) ∧
      ops.val = [] ∧ table.resources.val = [] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.IntrinsicTiming a cap.val key two := by
  intro cap key mem two
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> cases two
  · exact intrinsic_absent_case KernelRuns.text.intrinsic_string_f.same
      KernelRuns.text.intrinsic_string_f.small
      KernelRuns.text.key_string.same KernelRuns.text.key_string.small KernelRuns.text.marker_string_f.length
      KernelRuns.text.key_string.length (by decide) intrinsic_string_f cap
  · exact intrinsic_double_case KernelRuns.text.intrinsic_string_t.same
      KernelRuns.text.intrinsic_string_t.small
      KernelRuns.text.key_string.same KernelRuns.text.key_string.small KernelRuns.text.marker_string_t.length
      KernelRuns.text.key_string.length (by decide) intrinsic_string_t cap
  · exact intrinsic_absent_case KernelRuns.text.intrinsic_Algorithm_f.same
      KernelRuns.text.intrinsic_Algorithm_f.small
      KernelRuns.text.key_Algorithm.same KernelRuns.text.key_Algorithm.small KernelRuns.text.marker_Algorithm_f.length
      KernelRuns.text.key_Algorithm.length (by decide) intrinsic_Algorithm_f cap
  · exact intrinsic_double_case KernelRuns.text.intrinsic_Algorithm_t.same
      KernelRuns.text.intrinsic_Algorithm_t.small
      KernelRuns.text.key_Algorithm.same KernelRuns.text.key_Algorithm.small KernelRuns.text.marker_Algorithm_t.length
      KernelRuns.text.key_Algorithm.length (by decide) intrinsic_Algorithm_t cap
  · exact intrinsic_absent_case KernelRuns.text.intrinsic_Invoke_f.same
      KernelRuns.text.intrinsic_Invoke_f.small
      KernelRuns.text.key_Invoke.same KernelRuns.text.key_Invoke.small KernelRuns.text.marker_Invoke_f.length
      KernelRuns.text.key_Invoke.length (by decide) intrinsic_Invoke_f cap
  · exact intrinsic_double_case KernelRuns.text.intrinsic_Invoke_t.same
      KernelRuns.text.intrinsic_Invoke_t.small
      KernelRuns.text.key_Invoke.same KernelRuns.text.key_Invoke.small KernelRuns.text.marker_Invoke_t.length
      KernelRuns.text.key_Invoke.length (by decide) intrinsic_Invoke_t cap
  · exact intrinsic_absent_case KernelRuns.text.intrinsic_Arguments_f.same
      KernelRuns.text.intrinsic_Arguments_f.small
      KernelRuns.text.key_Arguments.same KernelRuns.text.key_Arguments.small KernelRuns.text.marker_Arguments_f.length
      KernelRuns.text.key_Arguments.length (by decide) intrinsic_Arguments_f cap
  · exact intrinsic_double_case KernelRuns.text.intrinsic_Arguments_t.same
      KernelRuns.text.intrinsic_Arguments_t.small
      KernelRuns.text.key_Arguments.same KernelRuns.text.key_Arguments.small KernelRuns.text.marker_Arguments_t.length
      KernelRuns.text.key_Arguments.length (by decide) intrinsic_Arguments_t cap

end RustM4.SourceRuns
