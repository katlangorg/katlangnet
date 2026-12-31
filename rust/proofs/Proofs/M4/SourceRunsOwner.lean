import Proofs.M4.SourceRunsChosen

/-! MOD-10: only the enclosing owner can gain the name, so the report waits for the module. -/

open Aeneas Aeneas.Std Result

copy_text after_x_f := RustM4.Required.beforeOwner "x" false ++ "foo\nG() + Y.X.foo\n}\nn\n}\nH(0)"
copy_text start_x_f := RustM4.Required.beforeOwner "x" false
copy_text after_x_t := RustM4.Required.beforeOwner "x" true ++ "foo\nG() + Y.X.foo\n}\nn\n}\nH(0)"
copy_text start_x_t := RustM4.Required.beforeOwner "x" true
copy_text after_px_f := RustM4.Required.beforeOwner "~x" false ++ "foo\nG() + Y.X.foo\n}\nn\n}\nH(0)"
copy_text start_px_f := RustM4.Required.beforeOwner "~x" false
copy_text after_px_t := RustM4.Required.beforeOwner "~x" true ++ "foo\nG() + Y.X.foo\n}\nn\n}\nH(0)"
copy_text start_px_t := RustM4.Required.beforeOwner "~x" true
copy_text after_xp_f := RustM4.Required.beforeOwner "x~" false ++ "foo\nG() + Y.X.foo\n}\nn\n}\nH(0)"
copy_text start_xp_f := RustM4.Required.beforeOwner "x~" false
copy_text after_xp_t := RustM4.Required.beforeOwner "x~" true ++ "foo\nG() + Y.X.foo\n}\nn\n}\nH(0)"
copy_text start_xp_t := RustM4.Required.beforeOwner "x~" true

namespace RustM4.SourceRuns

open katlang_kernel

private theorem after_x_f_f (c : Nat) : unsettledRun KernelRuns.text.after_x_f KernelRuns.text.module_f
    KernelRuns.text.start_x_f.size false c := every (Q := unsettledRun _ _ _ _) (by by_running) c
private theorem after_x_f_t (c : Nat) : settledRun KernelRuns.text.after_x_f KernelRuns.text.module_t c :=
  every (Q := settledRun _ _) (by by_running) c
private theorem after_x_t_f (c : Nat) : unsettledRun KernelRuns.text.after_x_t KernelRuns.text.module_f
    KernelRuns.text.start_x_t.size true c := every (Q := unsettledRun _ _ _ _) (by by_running) c
private theorem after_x_t_t (c : Nat) : settledRun KernelRuns.text.after_x_t KernelRuns.text.module_t c :=
  every (Q := settledRun _ _) (by by_running) c
private theorem after_px_f_f (c : Nat) : unsettledRun KernelRuns.text.after_px_f KernelRuns.text.module_f
    KernelRuns.text.start_px_f.size false c := every (Q := unsettledRun _ _ _ _) (by by_running) c
private theorem after_px_f_t (c : Nat) : settledRun KernelRuns.text.after_px_f KernelRuns.text.module_t c :=
  every (Q := settledRun _ _) (by by_running) c
private theorem after_px_t_f (c : Nat) : unsettledRun KernelRuns.text.after_px_t KernelRuns.text.module_f
    KernelRuns.text.start_px_t.size true c := every (Q := unsettledRun _ _ _ _) (by by_running) c
private theorem after_px_t_t (c : Nat) : settledRun KernelRuns.text.after_px_t KernelRuns.text.module_t c :=
  every (Q := settledRun _ _) (by by_running) c
private theorem after_xp_f_f (c : Nat) : unsettledRun KernelRuns.text.after_xp_f KernelRuns.text.module_f
    KernelRuns.text.start_xp_f.size false c := every (Q := unsettledRun _ _ _ _) (by by_running) c
private theorem after_xp_f_t (c : Nat) : settledRun KernelRuns.text.after_xp_f KernelRuns.text.module_t c :=
  every (Q := settledRun _ _) (by by_running) c
private theorem after_xp_t_f (c : Nat) : unsettledRun KernelRuns.text.after_xp_t KernelRuns.text.module_f
    KernelRuns.text.start_xp_t.size true c := every (Q := unsettledRun _ _ _ _) (by by_running) c
private theorem after_xp_t_t (c : Nat) : settledRun KernelRuns.text.after_xp_t KernelRuns.text.module_t c :=
  every (Q := settledRun _ _) (by by_running) c

private theorem after_owner_bound {row : String} {dot : Bool} {l : List Nat}
    (hl : Spelled (Required.beforeOwner row dot ++ "foo\nG() + Y.X.foo\n}\nn\n}\nH(0)") l)
    (small : l.length ≤ 4294967295) (run : ∀ c, settledRun l KernelRuns.text.module_t c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs,
    ∃ resource a pending b,
      t.val = RustM2.Encoding.units (Required.beforeOwner row dot ++ "foo\nG() + Y.X.foo\n}\nn\n}\nH(0)") ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat" "public k = 5" ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      a.modules.deferred.val = [pending] ∧
      materialization.select_clause a pending.body table = .ok (some b) ∧
      Required.afterOwner a b cap.val row dot true pending.body := by
  obtain ⟨url,hu,su⟩ := submitted KernelRuns.text.address.same (by decide)
  obtain ⟨t,ops,table,resource,a,e1,e2,e3,e4,e5,e6,pending,b,e7,e8,e9⟩ :=
    chosen_case hl small KernelRuns.text.address.same KernelRuns.text.address.small
      KernelRuns.text.module_t.same KernelRuns.text.module_t.small KernelRuns.Look.waits.same
      (fun _ _ h => KernelRuns.Look.settled.same _ _ su _ _ h) cap (run cap.val)
      (P := fun a table => ∃ pending b, a.modules.deferred.val = [pending] ∧
        materialization.select_clause a pending.body table = .ok (some b) ∧
        Required.afterOwner a b cap.val row dot true pending.body) (by
      rintro a id b _ table ⟨ds,es,ls,_,sum,h⟩ pick ⟨dt,et,lt,_,sum2,h2⟩
      obtain ⟨a1,a2,a3,a4,a5,rfl,_,a7,rfl,pending,a8,rfl⟩ := Look.waits_ok h
      obtain ⟨⟨b1,n,b2,b3⟩,b4,rfl,rfl⟩ := Look.settled_ok h2 hu
      exact ⟨pending,b,a8,pick,a1,a2,a3,a4,a5,a7,sum,b1,n,b2,b3,b4,sum2⟩)
  exact ⟨t,ops,table,resource,a,pending,b,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩

private theorem after_owner_free {row : String} {dot : Bool} {l : List Nat}
    (hl : Spelled (Required.beforeOwner row dot ++ "foo\nG() + Y.X.foo\n}\nn\n}\nH(0)") l)
    (small : l.length ≤ 4294967295) {n : Nat}
    (hn : (RustM2.Encoding.units (Required.beforeOwner row dot)).length = n) (room : n + 3 ≤ 4294967295)
    (run : ∀ c, unsettledRun l KernelRuns.text.module_f n dot c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs,
    ∃ resource a pending b,
      t.val = RustM2.Encoding.units (Required.beforeOwner row dot ++ "foo\nG() + Y.X.foo\n}\nn\n}\nH(0)") ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat" "public Other = 5" ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      a.modules.deferred.val = [pending] ∧
      materialization.select_clause a pending.body table = .ok (some b) ∧
      Required.afterOwner a b cap.val row dot false pending.body := by
  obtain ⟨url,hu,su⟩ := submitted KernelRuns.text.address.same (by decide)
  obtain ⟨foo,hf,sf⟩ := submitted KernelRuns.text.name_foo.same (by decide)
  obtain ⟨start,hs⟩ := number n (by omega)
  obtain ⟨finish,he⟩ := number (n + 3) room
  obtain ⟨t,ops,table,resource,a,e1,e2,e3,e4,e5,e6,pending,b,e7,e8,e9⟩ :=
    chosen_case hl small KernelRuns.text.address.same KernelRuns.text.address.small
      KernelRuns.text.module_f.same KernelRuns.text.module_f.small KernelRuns.Look.waits.same
      (fun _ _ h => KernelRuns.Look.unsettled.same _ _ hs _ _ he _ _ su _ _ sf _ _ rfl _ _ h) cap (run cap.val)
      (P := fun a table => ∃ pending b, a.modules.deferred.val = [pending] ∧
        materialization.select_clause a pending.body table = .ok (some b) ∧
        Required.afterOwner a b cap.val row dot false pending.body) (by
      rintro a id b _ table ⟨ds,es,ls,_,sum,h⟩ pick ⟨dt,et,lt,_,sum2,h2⟩
      obtain ⟨a1,a2,a3,a4,a5,rfl,_,a7,rfl,pending,a8,rfl⟩ := Look.waits_ok h
      simp only [Look.unsettled,Look.bind_iff,Look.nil_iff,Look.massert_iff] at h2
      obtain ⟨_,b1,_,rfl,issue,b2,q,b3,_,b4,b5⟩ := h2
      obtain ⟨c1,m,c2,c3⟩ := Look.picked_ok b1 hu
      have at_ := Look.located_ok b2 sum2 (hs.trans hn.symm) (width := 3) (by rw [he,hn])
      rw [Look.undeclared_ok b3] at at_
      exact ⟨pending,b,a8,pick,a1,a2,a3,a4,a5,a7,sum,c1,m,c2,c3,q.1,q.2.1,q.2.2,Look.spelled_ok b5 hf,b4,at_⟩)
  exact ⟨t,ops,table,resource,a,pending,b,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩

theorem after_owner : ∀ (cap : Usize), ∀ row ∈ ["x","~x","x~"], ∀ dot supplied : Bool,
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs,
    ∃ resource a pending b,
      t.val = RustM2.Encoding.units (Required.beforeOwner row dot ++ "foo\nG() + Y.X.foo\n}\nn\n}\nH(0)") ∧
      ops.val = [] ∧ table.resources.val = [resource] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      Required.Provided resource "https://katlang.org/fixed-verdicts/a.kat"
        (if supplied then "public k = 5" else "public Other = 5") ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      a.modules.deferred.val = [pending] ∧
      materialization.select_clause a pending.body table = .ok (some b) ∧
      Required.afterOwner a b cap.val row dot supplied pending.body := by
  intro cap row mem dot supplied
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl <;> cases dot <;> cases supplied
  · exact after_owner_free KernelRuns.text.after_x_f.same KernelRuns.text.after_x_f.small
      KernelRuns.text.start_x_f.length
      (by decide) after_x_f_f cap
  · exact after_owner_bound KernelRuns.text.after_x_f.same KernelRuns.text.after_x_f.small after_x_f_t cap
  · exact after_owner_free KernelRuns.text.after_x_t.same KernelRuns.text.after_x_t.small
      KernelRuns.text.start_x_t.length
      (by decide) after_x_t_f cap
  · exact after_owner_bound KernelRuns.text.after_x_t.same KernelRuns.text.after_x_t.small after_x_t_t cap
  · exact after_owner_free KernelRuns.text.after_px_f.same KernelRuns.text.after_px_f.small
      KernelRuns.text.start_px_f.length
      (by decide) after_px_f_f cap
  · exact after_owner_bound KernelRuns.text.after_px_f.same KernelRuns.text.after_px_f.small after_px_f_t cap
  · exact after_owner_free KernelRuns.text.after_px_t.same KernelRuns.text.after_px_t.small
      KernelRuns.text.start_px_t.length
      (by decide) after_px_t_f cap
  · exact after_owner_bound KernelRuns.text.after_px_t.same KernelRuns.text.after_px_t.small after_px_t_t cap
  · exact after_owner_free KernelRuns.text.after_xp_f.same KernelRuns.text.after_xp_f.small
      KernelRuns.text.start_xp_f.length
      (by decide) after_xp_f_f cap
  · exact after_owner_bound KernelRuns.text.after_xp_f.same KernelRuns.text.after_xp_f.small after_xp_f_t cap
  · exact after_owner_free KernelRuns.text.after_xp_t.same KernelRuns.text.after_xp_t.small
      KernelRuns.text.start_xp_t.length
      (by decide) after_xp_t_f cap
  · exact after_owner_bound KernelRuns.text.after_xp_t.same KernelRuns.text.after_xp_t.small after_xp_t_t cap

end RustM4.SourceRuns
