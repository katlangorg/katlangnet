import Proofs.M4.SourceRunsChosen

/-! MOD-10: a name that no module can supply is reported before any request. -/

open Aeneas Aeneas.Std Result

copy_text stable_x_f := RustM4.Required.stableText "x" false
copy_text owner_x_f := RustM4.Required.beforeOwner "x" false
copy_text stable_x_t := RustM4.Required.stableText "x" true
copy_text owner_x_t := RustM4.Required.beforeOwner "x" true
copy_text stable_px_f := RustM4.Required.stableText "~x" false
copy_text owner_px_f := RustM4.Required.beforeOwner "~x" false
copy_text stable_px_t := RustM4.Required.stableText "~x" true
copy_text owner_px_t := RustM4.Required.beforeOwner "~x" true
copy_text stable_xp_f := RustM4.Required.stableText "x~" false
copy_text owner_xp_f := RustM4.Required.beforeOwner "x~" false
copy_text stable_xp_t := RustM4.Required.stableText "x~" true
copy_text owner_xp_t := RustM4.Required.beforeOwner "x~" true

namespace RustM4.SourceRuns

open katlang_kernel

noncomputable def stableRun (l m : List Nat) (n : Nat) (dot : Bool) (c : Nat) : Prop :=
  seen (loading l c (table' KernelRuns.text.address m)) (KernelRuns.Look.innerAbsent n (Nat.add n 3) 1 1
    (Vect.of KernelRuns.text.name_outer) (Vect.of KernelRuns.text.name_g) (Vect.of KernelRuns.text.name_foo) dot) =
      some (least c 1000,least c 1000)

private theorem stable_x_f_f (c : Nat) : stableRun KernelRuns.text.stable_x_f KernelRuns.text.module_f
    KernelRuns.text.owner_x_f.size false c :=
  every (Q := stableRun _ _ _ _) (by by_running) c
private theorem stable_x_f_t (c : Nat) : stableRun KernelRuns.text.stable_x_f KernelRuns.text.module_t
    KernelRuns.text.owner_x_f.size false c :=
  every (Q := stableRun _ _ _ _) (by by_running) c
private theorem stable_x_t_f (c : Nat) : stableRun KernelRuns.text.stable_x_t KernelRuns.text.module_f
    KernelRuns.text.owner_x_t.size true c :=
  every (Q := stableRun _ _ _ _) (by by_running) c
private theorem stable_x_t_t (c : Nat) : stableRun KernelRuns.text.stable_x_t KernelRuns.text.module_t
    KernelRuns.text.owner_x_t.size true c :=
  every (Q := stableRun _ _ _ _) (by by_running) c
private theorem stable_px_f_f (c : Nat) : stableRun KernelRuns.text.stable_px_f KernelRuns.text.module_f
    KernelRuns.text.owner_px_f.size false c :=
  every (Q := stableRun _ _ _ _) (by by_running) c
private theorem stable_px_f_t (c : Nat) : stableRun KernelRuns.text.stable_px_f KernelRuns.text.module_t
    KernelRuns.text.owner_px_f.size false c :=
  every (Q := stableRun _ _ _ _) (by by_running) c
private theorem stable_px_t_f (c : Nat) : stableRun KernelRuns.text.stable_px_t KernelRuns.text.module_f
    KernelRuns.text.owner_px_t.size true c :=
  every (Q := stableRun _ _ _ _) (by by_running) c
private theorem stable_px_t_t (c : Nat) : stableRun KernelRuns.text.stable_px_t KernelRuns.text.module_t
    KernelRuns.text.owner_px_t.size true c :=
  every (Q := stableRun _ _ _ _) (by by_running) c
private theorem stable_xp_f_f (c : Nat) : stableRun KernelRuns.text.stable_xp_f KernelRuns.text.module_f
    KernelRuns.text.owner_xp_f.size false c :=
  every (Q := stableRun _ _ _ _) (by by_running) c
private theorem stable_xp_f_t (c : Nat) : stableRun KernelRuns.text.stable_xp_f KernelRuns.text.module_t
    KernelRuns.text.owner_xp_f.size false c :=
  every (Q := stableRun _ _ _ _) (by by_running) c
private theorem stable_xp_t_f (c : Nat) : stableRun KernelRuns.text.stable_xp_t KernelRuns.text.module_f
    KernelRuns.text.owner_xp_t.size true c :=
  every (Q := stableRun _ _ _ _) (by by_running) c
private theorem stable_xp_t_t (c : Nat) : stableRun KernelRuns.text.stable_xp_t KernelRuns.text.module_t
    KernelRuns.text.owner_xp_t.size true c :=
  every (Q := stableRun _ _ _ _) (by by_running) c

private theorem stable_case {row : String} {dot : Bool} {l k : List Nat} {text : String}
    (hl : Spelled (Required.stableText row dot) l) (small : l.length ≤ 4294967295)
    (hk : Spelled text k) (sk : k.length ≤ 4294967295) {n : Nat}
    (hn : (RustM2.Encoding.units (Required.beforeOwner row dot)).length = n) (room : n + 3 ≤ 4294967295)
    (run : ∀ c, stableRun l k n dot c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ resource a,
      t.val = RustM2.Encoding.units (Required.stableText row dot) ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat" text ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.StableAbsent a cap.val row dot := by
  obtain ⟨o,ho,so⟩ := submitted KernelRuns.text.name_outer.same (by decide)
  obtain ⟨g,hg,sg⟩ := submitted KernelRuns.text.name_g.same (by decide)
  obtain ⟨foo,hf,sf⟩ := submitted KernelRuns.text.name_foo.same (by decide)
  obtain ⟨start,hs⟩ := number n (by omega)
  obtain ⟨finish,he⟩ := number (n + 3) room
  refine table_case hl small KernelRuns.text.address.same KernelRuns.text.address.small hk sk
    (t := Look.innerAbsent start finish 1#usize 1#usize o g foo dot)
    (KernelRuns.Look.innerAbsent.same _ _ hs _ _ he _ _ rfl _ _ rfl _ _ so _ _ sg _ _ sf _ _ rfl) cap (run cap.val) ?_
  rintro a _ ⟨ds,es,ls,_,sum,h⟩
  simp only [Look.innerAbsent,Look.bind_iff] at h
  obtain ⟨r,h1,h2⟩ := h
  obtain ⟨a1,a2,a3,a4,a5,b,i,outer,m,h3,h4,h5,at_⟩ := Look.nested_ok h1 ho hg sum (hs.trans hn.symm)
    (w := 3) (by rw [he,hn])
  obtain ⟨field,edge,x,e,q⟩ := Look.lacks_ok h2 hf
  rw [q] at at_
  exact ⟨a1,a2,a3,a4,a5,b,i,outer,m,r.1,field,edge,h3,h4,h5,x,e,at_⟩

theorem stable_absent : ∀ (cap : Usize), ∀ row ∈ ["x","~x","x~"], ∀ dot supplied : Bool,
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ resource a,
      t.val = RustM2.Encoding.units (Required.stableText row dot) ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat"
        (if supplied then "public k = 5" else "public Other = 5") ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.StableAbsent a cap.val row dot := by
  intro cap row mem dot supplied
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> cases dot <;> cases supplied
  · exact stable_case KernelRuns.text.stable_x_f.same KernelRuns.text.stable_x_f.small
      KernelRuns.text.module_f.same KernelRuns.text.module_f.small KernelRuns.text.owner_x_f.length
      (by decide) stable_x_f_f cap
  · exact stable_case KernelRuns.text.stable_x_f.same KernelRuns.text.stable_x_f.small
      KernelRuns.text.module_t.same KernelRuns.text.module_t.small KernelRuns.text.owner_x_f.length
      (by decide) stable_x_f_t cap
  · exact stable_case KernelRuns.text.stable_x_t.same KernelRuns.text.stable_x_t.small
      KernelRuns.text.module_f.same KernelRuns.text.module_f.small KernelRuns.text.owner_x_t.length
      (by decide) stable_x_t_f cap
  · exact stable_case KernelRuns.text.stable_x_t.same KernelRuns.text.stable_x_t.small
      KernelRuns.text.module_t.same KernelRuns.text.module_t.small KernelRuns.text.owner_x_t.length
      (by decide) stable_x_t_t cap
  · exact stable_case KernelRuns.text.stable_px_f.same KernelRuns.text.stable_px_f.small
      KernelRuns.text.module_f.same KernelRuns.text.module_f.small KernelRuns.text.owner_px_f.length
      (by decide) stable_px_f_f cap
  · exact stable_case KernelRuns.text.stable_px_f.same KernelRuns.text.stable_px_f.small
      KernelRuns.text.module_t.same KernelRuns.text.module_t.small KernelRuns.text.owner_px_f.length
      (by decide) stable_px_f_t cap
  · exact stable_case KernelRuns.text.stable_px_t.same KernelRuns.text.stable_px_t.small
      KernelRuns.text.module_f.same KernelRuns.text.module_f.small KernelRuns.text.owner_px_t.length
      (by decide) stable_px_t_f cap
  · exact stable_case KernelRuns.text.stable_px_t.same KernelRuns.text.stable_px_t.small
      KernelRuns.text.module_t.same KernelRuns.text.module_t.small KernelRuns.text.owner_px_t.length
      (by decide) stable_px_t_t cap
  · exact stable_case KernelRuns.text.stable_xp_f.same KernelRuns.text.stable_xp_f.small
      KernelRuns.text.module_f.same KernelRuns.text.module_f.small KernelRuns.text.owner_xp_f.length
      (by decide) stable_xp_f_f cap
  · exact stable_case KernelRuns.text.stable_xp_f.same KernelRuns.text.stable_xp_f.small
      KernelRuns.text.module_t.same KernelRuns.text.module_t.small KernelRuns.text.owner_xp_f.length
      (by decide) stable_xp_f_t cap
  · exact stable_case KernelRuns.text.stable_xp_t.same KernelRuns.text.stable_xp_t.small
      KernelRuns.text.module_f.same KernelRuns.text.module_f.small KernelRuns.text.owner_xp_t.length
      (by decide) stable_xp_t_f cap
  · exact stable_case KernelRuns.text.stable_xp_t.same KernelRuns.text.stable_xp_t.small
      KernelRuns.text.module_t.same KernelRuns.text.module_t.small KernelRuns.text.owner_xp_t.length
      (by decide) stable_xp_t_t cap

end RustM4.SourceRuns
