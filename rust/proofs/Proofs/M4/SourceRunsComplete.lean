import Proofs.M4.SourceRunsNames

/-! The opened name, the lifted read and the padded identity in complete runs. -/

open Aeneas Aeneas.Std Result

copy_text opened_text := "open Lib\nLib = { public X = 1 }\nA = X + y"
copy_text opened_lib := "Lib"
copy_text opened_x := "X"
copy_text opened_a := "A"
copy_text opened_y := "y"
copy_text lifted_text := "Inc(x) = x + 1\nK = Inc + 0\n0"
copy_text lifted_inc := "Inc"
copy_text lifted_k := "K"
copy_text padded_source := "Id(a) = a\nId(true)"

namespace RustM4.SourceRuns

open katlang_kernel

private theorem provider_run : KernelRuns.Look.providerRun (Vect.of KernelRuns.text.opened_lib)
    (Vect.of KernelRuns.text.opened_x) (Vect.of KernelRuns.text.opened_a) (Vect.of KernelRuns.text.opened_y)
    (Vect.of KernelRuns.text.opened_text) = some () := by by_running

private theorem lift_run : KernelRuns.Look.liftRun (Vect.of KernelRuns.text.lifted_inc)
    (Vect.of KernelRuns.text.lifted_k) (Vect.of KernelRuns.text.name_x)
    (Vect.of KernelRuns.text.lifted_text) = some () := by by_running

/-- The second clause of `SourceLookup`. -/
theorem provider : ∃ t : RustM3.Units, ∃ out,
    t.val = RustM2.Encoding.units "open Lib\nLib = { public X = 1 }\nA = X + y" ∧
    katlang_kernel.run t = .ok out ∧ Required.Provider out.input := by
  obtain ⟨lib,k1,s1⟩ := submitted KernelRuns.text.opened_lib.same (by decide)
  obtain ⟨nx,k2,s2⟩ := submitted KernelRuns.text.opened_x.same (by decide)
  obtain ⟨na,k3,s3⟩ := submitted KernelRuns.text.opened_a.same (by decide)
  obtain ⟨ny,k4,s4⟩ := submitted KernelRuns.text.opened_y.same (by decide)
  obtain ⟨x,hx,sx⟩ := submitted KernelRuns.text.opened_text.same KernelRuns.text.opened_text.small
  obtain ⟨_,h,_⟩ := KernelRuns.Look.providerRun.same _ _ s1 _ _ s2 _ _ s3 _ _ s4 _ _ sx _ provider_run
  simp only [Look.providerRun,Look.bind_iff] at h
  obtain ⟨out,run,h⟩ := h
  exact ⟨x,out,hx,run,Look.provider_ok h k1 k2 k3 k4⟩

/-- The first clause of `SignatureConstruction`. -/
theorem lift : ∃ t : RustM3.Units, ∃ out,
    t.val = RustM2.Encoding.units "Inc(x) = x + 1\nK = Inc + 0\n0" ∧
    katlang_kernel.run t = .ok out ∧ Required.Lift out.input := by
  obtain ⟨inc,k1,s1⟩ := submitted KernelRuns.text.lifted_inc.same (by decide)
  obtain ⟨nk,k2,s2⟩ := submitted KernelRuns.text.lifted_k.same (by decide)
  obtain ⟨nx,k3,s3⟩ := submitted KernelRuns.text.name_x.same (by decide)
  obtain ⟨x,hx,sx⟩ := submitted KernelRuns.text.lifted_text.same KernelRuns.text.lifted_text.small
  obtain ⟨_,h,_⟩ := KernelRuns.Look.liftRun.same _ _ s1 _ _ s2 _ _ s3 _ _ sx _ lift_run
  simp only [Look.liftRun,Look.bind_iff] at h
  obtain ⟨out,run,h⟩ := h
  exact ⟨x,out,hx,run,Look.lift_ok h k1 k2 k3⟩

/-! ## Padding -/

/-- The units of the padded source, in the copy. -/
noncomputable def padded' (n : Nat) : Vect Nat :=
  Vect.of (KernelRuns.text.padded_source ++ List.replicate n 32)

private theorem padded_items (n : Nat) : Items Num (KernelRuns.text.padded_source ++ List.replicate n 32)
    (RustM2.Encoding.units "Id(a) = a\nId(true)" ++ List.replicate n 32#u16) := by
  have := nums_items (RustM2.Encoding.units "Id(a) = a\nId(true)" ++ List.replicate n 32#u16)
  rw [List.map_append,List.map_replicate] at this
  rw [← show (RustM2.Encoding.units "Id(a) = a\nId(true)").map (·.val) = KernelRuns.text.padded_source from
    KernelRuns.text.padded_source.same]
  exact this

private theorem padding (n : Nat) (small : n ≤ 8192) : ∃ t : RustM3.Units,
    t.val = RustM2.Encoding.units "Id(a) = a\nId(true)" ++ List.replicate n 32#u16 ∧ Slc Num (padded' n) t := by
  have size : (RustM2.Encoding.units "Id(a) = a\nId(true)").length = 18 := KernelRuns.text.padded_source.length
  have room : (RustM2.Encoding.units "Id(a) = a\nId(true)" ++ List.replicate n 32#u16).length ≤ Usize.max := by
    rw [List.length_append,List.length_replicate,size]
    rcases System.Platform.numBits_eq with w | w <;> simp [Usize.max,Usize.numBits,w] <;> omega
  refine ⟨Slice.from _ room,Slice.from_val _ _,?_⟩
  change Lists Num _ (Slice.from _ room).val
  rw [Slice.from_val]; exact Lists.of (padded_items n)

private theorem padded_below : KernelRuns.Look.executed (padded' 4077) = some () := by by_running
private theorem padded_limit : KernelRuns.Look.executed (padded' 4078) = some () := by by_running
private theorem padded_above : KernelRuns.Look.stopped (padded' 4079) = some () := by by_running

/-- The last clause of `ProductionCoverage`. -/
theorem padded : ∀ n ∈ [4095, 4096, 4097], ∃ t out,
    katlang_kernel.run t = .ok out ∧ Completion.PaddedIdentity n t out := by
  have size : (RustM2.Encoding.units "Id(a) = a\nId(true)").length = 18 := KernelRuns.text.padded_source.length
  intro n mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · obtain ⟨t,ht,st⟩ := padding 4077 (by decide)
    obtain ⟨_,h,_⟩ := KernelRuns.Look.executed.same _ _ st _ padded_below
    simp only [Look.executed,Look.bind_iff,Look.given_iff] at h
    obtain ⟨out,run,_,h1,r,h2,h3⟩ := h
    obtain ⟨x,rfl,h4⟩ := Look.finished_ok h3
    exact ⟨t,out,run,by rw [ht,List.length_append,List.length_replicate,size],by rw [ht,size],
      Look.admitted_ok h1,x,h2,h4⟩
  · obtain ⟨t,ht,st⟩ := padding 4078 (by decide)
    obtain ⟨_,h,_⟩ := KernelRuns.Look.executed.same _ _ st _ padded_limit
    simp only [Look.executed,Look.bind_iff,Look.given_iff] at h
    obtain ⟨out,run,_,h1,r,h2,h3⟩ := h
    obtain ⟨x,rfl,h4⟩ := Look.finished_ok h3
    exact ⟨t,out,run,by rw [ht,List.length_append,List.length_replicate,size],by rw [ht,size],
      Look.admitted_ok h1,x,h2,h4⟩
  · obtain ⟨t,ht,st⟩ := padding 4079 (by decide)
    obtain ⟨_,h,_⟩ := KernelRuns.Look.stopped.same _ _ st _ padded_above
    simp only [Look.stopped,Look.bind_iff,Look.given_iff] at h
    obtain ⟨out,run,_,h1,r,h2,h3⟩ := h
    cases Look.refusedLength_ok h3
    exact ⟨t,out,run,by rw [ht,List.length_append,List.length_replicate,size],by rw [ht,size],
      Look.admitted_ok h1,h2⟩

end RustM4.SourceRuns
