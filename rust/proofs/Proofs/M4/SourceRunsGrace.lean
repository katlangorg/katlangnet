import Proofs.M4.SourceRunsChosen

/-! MOD-10: a marker that does nothing waits only while its reason can change. -/

open Aeneas Aeneas.Std Result

copy_text module_near := "public foo = 5"
copy_text mark_gain := RustM4.Required.beforeGrace .gain
copy_text grace_gain_f := RustM4.Required.graceText .gain false
copy_text grace_gain_t := RustM4.Required.graceText .gain true
copy_text mark_stable := RustM4.Required.beforeGrace .stable
copy_text grace_stable_f := RustM4.Required.graceText .stable false
copy_text grace_stable_t := RustM4.Required.graceText .stable true
copy_text mark_farther := RustM4.Required.beforeGrace .farther
copy_text grace_farther_f := RustM4.Required.graceText .farther false
copy_text grace_farther_t := RustM4.Required.graceText .farther true
copy_text mark_nearer := RustM4.Required.beforeGrace .nearer
copy_text grace_nearer_f := RustM4.Required.graceText .nearer false
copy_text grace_nearer_t := RustM4.Required.graceText .nearer true
copy_text mark_parallel := RustM4.Required.beforeGrace .parallel
copy_text grace_parallel_f := RustM4.Required.graceText .parallel false
copy_text grace_parallel_t := RustM4.Required.graceText .parallel true

namespace RustM4.SourceRuns

open katlang_kernel

private theorem grace_gain_f_f (c : Nat) : markedRun KernelRuns.text.grace_gain_f KernelRuns.text.module_f
    KernelRuns.text.mark_gain.size false c := every (Q := markedRun _ _ _ _) (by by_running) c
private theorem grace_gain_f_t (c : Nat) : markedRun KernelRuns.text.grace_gain_f KernelRuns.text.module_t
    KernelRuns.text.mark_gain.size true c := every (Q := markedRun _ _ _ _) (by by_running) c
private theorem grace_gain_t_f (c : Nat) : markedRun KernelRuns.text.grace_gain_t KernelRuns.text.module_f
    KernelRuns.text.mark_gain.size false c := every (Q := markedRun _ _ _ _) (by by_running) c
private theorem grace_gain_t_t (c : Nat) : markedRun KernelRuns.text.grace_gain_t KernelRuns.text.module_t
    KernelRuns.text.mark_gain.size true c := every (Q := markedRun _ _ _ _) (by by_running) c
private theorem grace_stable_f_f (c : Nat) : markRun KernelRuns.text.grace_stable_f KernelRuns.text.module_f
    KernelRuns.text.mark_stable.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_stable_f_t (c : Nat) : markRun KernelRuns.text.grace_stable_f KernelRuns.text.module_t
    KernelRuns.text.mark_stable.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_stable_t_f (c : Nat) : markRun KernelRuns.text.grace_stable_t KernelRuns.text.module_f
    KernelRuns.text.mark_stable.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_stable_t_t (c : Nat) : markRun KernelRuns.text.grace_stable_t KernelRuns.text.module_t
    KernelRuns.text.mark_stable.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_farther_f_f (c : Nat) : markRun KernelRuns.text.grace_farther_f KernelRuns.text.module_f
    KernelRuns.text.mark_farther.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_farther_f_t (c : Nat) : markRun KernelRuns.text.grace_farther_f
    KernelRuns.text.module_near
    KernelRuns.text.mark_farther.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_farther_t_f (c : Nat) : markRun KernelRuns.text.grace_farther_t KernelRuns.text.module_f
    KernelRuns.text.mark_farther.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_farther_t_t (c : Nat) : markRun KernelRuns.text.grace_farther_t
    KernelRuns.text.module_near
    KernelRuns.text.mark_farther.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_nearer_f_f (c : Nat) : markRun KernelRuns.text.grace_nearer_f KernelRuns.text.module_f
    KernelRuns.text.mark_nearer.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_nearer_f_t (c : Nat) : markRun KernelRuns.text.grace_nearer_f
    KernelRuns.text.module_near
    KernelRuns.text.mark_nearer.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_nearer_t_f (c : Nat) : markRun KernelRuns.text.grace_nearer_t KernelRuns.text.module_f
    KernelRuns.text.mark_nearer.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_nearer_t_t (c : Nat) : markRun KernelRuns.text.grace_nearer_t
    KernelRuns.text.module_near
    KernelRuns.text.mark_nearer.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_parallel_f_f (c : Nat) : markRun KernelRuns.text.grace_parallel_f
    KernelRuns.text.module_f
    KernelRuns.text.mark_parallel.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_parallel_f_t (c : Nat) : markRun KernelRuns.text.grace_parallel_f
    KernelRuns.text.module_near
    KernelRuns.text.mark_parallel.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_parallel_t_f (c : Nat) : markRun KernelRuns.text.grace_parallel_t
    KernelRuns.text.module_f
    KernelRuns.text.mark_parallel.size c := every (Q := markRun _ _ _) (by by_running) c
private theorem grace_parallel_t_t (c : Nat) : markRun KernelRuns.text.grace_parallel_t
    KernelRuns.text.module_near
    KernelRuns.text.mark_parallel.size c := every (Q := markRun _ _ _) (by by_running) c

private theorem grace_gain {prefixMark supplied : Bool} {l k : List Nat} {text : String}
    (hl : Spelled (Required.graceText .gain prefixMark) l) (small : l.length ≤ 4294967295)
    (hk : Spelled text k) (sk : k.length ≤ 4294967295) {n : Nat}
    (hn : (RustM2.Encoding.units (Required.beforeGrace .gain)).length = n) (room : n + 4 ≤ 4294967295)
    (run : ∀ c, markedRun l k n supplied c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ resource a,
      t.val = RustM2.Encoding.units (Required.graceText .gain prefixMark) ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat" text ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.GraceTiming a cap.val Required.MarkerScope.gain ∧
      ∃ pending, a.modules.deferred.val = [pending] ∧
        (Required.MarkerScope.gain = .gain → ∃ b, materialization.select_clause a pending.body table = .ok (some b) ∧
          Required.afterGrace b cap.val supplied pending.body) := by
  obtain ⟨url,hu,su⟩ := submitted KernelRuns.text.address.same (by decide)
  obtain ⟨foo,hf,sf⟩ := submitted KernelRuns.text.name_foo.same (by decide)
  obtain ⟨start,hs⟩ := number n (by omega)
  obtain ⟨finish,he⟩ := number (n + 4) room
  refine chosen_case hl small KernelRuns.text.address.same KernelRuns.text.address.small hk sk
    KernelRuns.Look.waits.same
    (fun _ _ h => KernelRuns.Look.markedAfter.same _ _ hs _ _ he _ _ su _ _ sf _ _ rfl _ _ h) cap (run cap.val)
    (P := fun a table => Required.GraceTiming a cap.val Required.MarkerScope.gain ∧
        ∃ pending, a.modules.deferred.val = [pending] ∧
        (Required.MarkerScope.gain = .gain → ∃ b, materialization.select_clause a pending.body table = .ok (some b) ∧
          Required.afterGrace b cap.val supplied pending.body)) ?_
  rintro a id b _ table ⟨ds,es,ls,_,sum,h⟩ pick ⟨dt,et,lt,_,sum2,h2⟩
  obtain ⟨a1,a2,a3,a4,a5,rfl,a6,a7,rfl,pending,a8,rfl⟩ := Look.waits_ok h
  simp only [Look.markedAfter,Look.bind_iff,Look.nil_iff] at h2
  obtain ⟨_,b1,_,rfl,b2⟩ := h2
  obtain ⟨c1,m,c2,c3⟩ := Look.picked_ok b1 hu
  exact ⟨⟨a1,a2,a3,a4,a7,a5,sum⟩,pending,a8,fun _ => ⟨b,pick,c1,m,c2,c3,
    Look.marked_ok b2 hf sum2 (hs.trans hn.symm) (by rw [he,hn])⟩⟩

private theorem grace_fixed {kind : Required.MarkerScope} (other : kind ≠ .gain) {prefixMark supplied : Bool}
    {l k : List Nat} {text : String}
    (hl : Spelled (Required.graceText kind prefixMark) l) (small : l.length ≤ 4294967295)
    (hk : Spelled text k) (sk : k.length ≤ 4294967295) {n : Nat}
    (hn : (RustM2.Encoding.units (Required.beforeGrace kind)).length = n) (room : n + 4 ≤ 4294967295)
    (run : ∀ c, markRun l k n c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ resource a,
      t.val = RustM2.Encoding.units (Required.graceText kind prefixMark) ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat" text ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.GraceTiming a cap.val kind ∧
      ∃ pending, a.modules.deferred.val = [pending] ∧
        (kind = .gain → ∃ b, materialization.select_clause a pending.body table = .ok (some b) ∧
          Required.afterGrace b cap.val supplied pending.body) := by
  obtain ⟨foo,hf,sf⟩ := submitted KernelRuns.text.name_foo.same (by decide)
  obtain ⟨start,hs⟩ := number n (by omega)
  obtain ⟨finish,he⟩ := number (n + 4) room
  obtain ⟨t,ops,table,resource,a,e1,e2,e3,e4,e5,e6,e7,pending,e8⟩ :=
    table_case hl small KernelRuns.text.address.same KernelRuns.text.address.small hk sk
      (t := Look.marks start finish foo) (KernelRuns.Look.marks.same _ _ hs _ _ he _ _ sf) cap (run cap.val)
      (P := fun a => Required.GraceTiming a cap.val kind ∧ ∃ pending, a.modules.deferred.val = [pending]) (by
      rintro a _ ⟨ds,es,ls,_,sum,h⟩
      simp only [Look.marks,Look.bind_iff,Look.lone_iff] at h
      obtain ⟨_,h1,pending,h2,h3⟩ := h
      obtain ⟨a1,a2,a3,a4,a5,rfl⟩ := Look.idle_ok h1
      refine ⟨⟨a1,a2,a3,a4,?_⟩,pending,h2⟩
      rw [ite_eq_right other]
      exact ⟨a5,Look.marked_ok h3 hf sum (hs.trans hn.symm) (by rw [he,hn])⟩)
  exact ⟨t,ops,table,resource,a,e1,e2,e3,e4,e5,e6,e7,pending,e8,fun h => absurd h other⟩

theorem grace_timing : ∀ (cap : Usize) (kind : Required.MarkerScope) (prefixMark supplied : Bool),
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ resource a,
      t.val = RustM2.Encoding.units (Required.graceText kind prefixMark) ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat"
        (Required.graceModule kind supplied) ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.GraceTiming a cap.val kind ∧
      ∃ pending, a.modules.deferred.val = [pending] ∧
        (kind = .gain → ∃ b, materialization.select_clause a pending.body table = .ok (some b) ∧
          Required.afterGrace b cap.val supplied pending.body) := by
  intro cap kind prefixMark supplied
  cases kind <;> cases prefixMark <;> cases supplied
  · exact grace_gain KernelRuns.text.grace_gain_f.same KernelRuns.text.grace_gain_f.small
      KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.mark_gain.length (by decide) grace_gain_f_f cap
  · exact grace_gain KernelRuns.text.grace_gain_f.same KernelRuns.text.grace_gain_f.small
      KernelRuns.text.module_t.same
      KernelRuns.text.module_t.small KernelRuns.text.mark_gain.length (by decide) grace_gain_f_t cap
  · exact grace_gain KernelRuns.text.grace_gain_t.same KernelRuns.text.grace_gain_t.small
      KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.mark_gain.length (by decide) grace_gain_t_f cap
  · exact grace_gain KernelRuns.text.grace_gain_t.same KernelRuns.text.grace_gain_t.small
      KernelRuns.text.module_t.same
      KernelRuns.text.module_t.small KernelRuns.text.mark_gain.length (by decide) grace_gain_t_t cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_stable_f.same
      KernelRuns.text.grace_stable_f.small KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.mark_stable.length (by decide) grace_stable_f_f cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_stable_f.same
      KernelRuns.text.grace_stable_f.small KernelRuns.text.module_t.same
      KernelRuns.text.module_t.small KernelRuns.text.mark_stable.length (by decide) grace_stable_f_t cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_stable_t.same
      KernelRuns.text.grace_stable_t.small KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.mark_stable.length (by decide) grace_stable_t_f cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_stable_t.same
      KernelRuns.text.grace_stable_t.small KernelRuns.text.module_t.same
      KernelRuns.text.module_t.small KernelRuns.text.mark_stable.length (by decide) grace_stable_t_t cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_farther_f.same
      KernelRuns.text.grace_farther_f.small KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.mark_farther.length (by decide) grace_farther_f_f cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_farther_f.same
      KernelRuns.text.grace_farther_f.small KernelRuns.text.module_near.same
      KernelRuns.text.module_near.small KernelRuns.text.mark_farther.length (by decide) grace_farther_f_t cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_farther_t.same
      KernelRuns.text.grace_farther_t.small KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.mark_farther.length (by decide) grace_farther_t_f cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_farther_t.same
      KernelRuns.text.grace_farther_t.small KernelRuns.text.module_near.same
      KernelRuns.text.module_near.small KernelRuns.text.mark_farther.length (by decide) grace_farther_t_t cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_nearer_f.same
      KernelRuns.text.grace_nearer_f.small KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.mark_nearer.length (by decide) grace_nearer_f_f cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_nearer_f.same
      KernelRuns.text.grace_nearer_f.small KernelRuns.text.module_near.same
      KernelRuns.text.module_near.small KernelRuns.text.mark_nearer.length (by decide) grace_nearer_f_t cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_nearer_t.same
      KernelRuns.text.grace_nearer_t.small KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.mark_nearer.length (by decide) grace_nearer_t_f cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_nearer_t.same
      KernelRuns.text.grace_nearer_t.small KernelRuns.text.module_near.same
      KernelRuns.text.module_near.small KernelRuns.text.mark_nearer.length (by decide) grace_nearer_t_t cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_parallel_f.same
      KernelRuns.text.grace_parallel_f.small KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.mark_parallel.length (by decide) grace_parallel_f_f cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_parallel_f.same
      KernelRuns.text.grace_parallel_f.small KernelRuns.text.module_near.same
      KernelRuns.text.module_near.small KernelRuns.text.mark_parallel.length (by decide) grace_parallel_f_t cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_parallel_t.same
      KernelRuns.text.grace_parallel_t.small KernelRuns.text.module_f.same
      KernelRuns.text.module_f.small KernelRuns.text.mark_parallel.length (by decide) grace_parallel_t_f cap
  · exact grace_fixed (by decide) KernelRuns.text.grace_parallel_t.same
      KernelRuns.text.grace_parallel_t.small KernelRuns.text.module_near.same
      KernelRuns.text.module_near.small KernelRuns.text.mark_parallel.length (by decide) grace_parallel_t_t cap

end RustM4.SourceRuns
