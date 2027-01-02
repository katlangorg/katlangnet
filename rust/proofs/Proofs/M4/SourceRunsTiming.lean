import Proofs.M4.SourceRunsRefused
import Proofs.M4.SourceRunsWritten

/-! MOD-10 for a missing name behind a dot: the error is reported before any
request, and a pending module alone changes nothing. -/

open Aeneas Aeneas.Std Result

set_option backward.match.sparseCases false

namespace RustM4.SourceRuns

open katlang_kernel

namespace Look

/-- The missing fallback of a dot edge is reported at once. -/
def misses (start finish i : Usize) (g foo : Slice U16) (a : Analysis)
    (_ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) : Result Unit := do
  idle a es false
  massert (a.provisional = false)
  let pending ← lone a.modules.deferred
  let issue ← located a ls start finish
  let m ← member a.program pending.body i g
  let body ← nth a.program.bodies m.2
  let out ← single a.program body.output
  let place ← nth a.map.places out
  let dot ← written place.origin
  always place.route
  let route ← nth a.facts.references dot
  always route.route
  let edge ← term a.program dot
  let d ← dotted edge
  let binding ← nth a.facts.references d.2.2.2
  missing binding.resolution
  let inner ← term a.program d.2.2.2
  let spelled ← read inner
  massert (spelled = d.2.1)
  spells a.program d.2.1 foo
  sited d.2.2.1 start finish
  let r ← undeclared issue
  massert (r.1 = m.2)
  massert (r.2.1 = d.2.1)
  let e ← given r.2.2
  massert (e = dot)

end Look

end RustM4.SourceRuns

copy_runs RustM4.SourceRuns.Look.misses

copy_text closed_tmp := RustM4.Required.beforeMiss "Tmp" ++ "foo\nn\n}\nH(0)"
copy_text closed_x := RustM4.Required.beforeMiss "x" ++ "foo\nn\n}\nH(0)"
copy_text closed_px := RustM4.Required.beforeMiss "~x" ++ "foo\nn\n}\nH(0)"
copy_text closed_xp := RustM4.Required.beforeMiss "x~" ++ "foo\nn\n}\nH(0)"
copy_text before_x := RustM4.Required.beforeMiss "x"
copy_text before_px := RustM4.Required.beforeMiss "~x"
copy_text before_xp := RustM4.Required.beforeMiss "x~"

namespace RustM4.SourceRuns

open katlang_kernel

noncomputable def missRun (l : List Nat) (start : Nat) (c : Nat) : Prop :=
  seen (loading l c bare') (KernelRuns.Look.misses start (Nat.add start 3) 2
    (Vect.of KernelRuns.text.name_g) (Vect.of KernelRuns.text.name_foo)) =
      some (least c 1000,least c 1000)

noncomputable def waitRun (l : List Nat) (c : Nat) : Prop :=
  seen (loading l c bare') KernelRuns.Look.waits = some (least c 1000,least c 1000)

private theorem closed_tmp (c : Nat) : waitRun KernelRuns.text.closed_tmp c :=
  every (Q := waitRun _) (by by_running) c
private theorem closed_x (c : Nat) : missRun KernelRuns.text.closed_x KernelRuns.text.before_x.size c :=
  every (Q := missRun _ _) (by by_running) c
private theorem closed_px (c : Nat) : missRun KernelRuns.text.closed_px KernelRuns.text.before_px.size c :=
  every (Q := missRun _ _) (by by_running) c
private theorem closed_xp (c : Nat) : missRun KernelRuns.text.closed_xp KernelRuns.text.before_xp.size c :=
  every (Q := missRun _ _) (by by_running) c

private theorem closed_case {row : String} (other : row ≠ "Tmp") {l : List Nat}
    (hl : Spelled (Required.beforeMiss row ++ "foo\nn\n}\nH(0)") l) (small : l.length ≤ 4294967295)
    {n : Nat} (hn : (RustM2.Encoding.units (Required.beforeMiss row)).length = n)
    (room : n + 3 ≤ 4294967295) (run : ∀ c, missRun l n c) (cap : Usize) :
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ a,
      t.val = RustM2.Encoding.units (Required.beforeMiss row ++ "foo\nn\n}\nH(0)") ∧
      ops.val = [] ∧ table.resources.val = [] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.ClosedTiming a cap.val row := by
  obtain ⟨g,hg,sg⟩ := submitted KernelRuns.text.name_g.same (by decide)
  obtain ⟨foo,hf,sf⟩ := submitted KernelRuns.text.name_foo.same (by decide)
  obtain ⟨start,hs⟩ := number n (by omega)
  obtain ⟨finish,he⟩ := number (n + 3) room
  refine bare_case hl small (t := Look.misses start finish 2#usize g foo) (KernelRuns.Look.misses.same _ _ hs _ _ he _ _ rfl _ _ sg _ _ sf) cap
    (run cap.val) ?_
  rintro a _ ⟨ds,es,ls,_,sum,h⟩
  simp only [Look.misses,Look.bind_iff,Look.massert_iff,Look.lone_iff,Look.nth_iff,Look.given_iff] at h
  obtain ⟨_,h1,_,h2,pending,h3,issue,h4,m,h5,body,h6,out,h7,place,h8,dot,h9,_,h10,route,h11,_,h12,
    edge,h13,d,h14,binding,h15,_,h16,inner,h17,spelled,h18,_,h19,_,h20,_,h21,r,h22,_,h23,_,h24,e,h25,h26⟩ := h
  obtain ⟨a1,a2,a3,a4,a5,rfl⟩ := Look.idle_ok h1
  obtain ⟨no,site,u1,u2,u3,one⟩ := Look.located_ok h4 sum (width := 3) hs he
  have loc := Look.sited_ok h21
  have t1 := Look.term_ok h13
  rw [Look.dotted_ok h14] at t1
  have t2 := Look.term_ok h17
  rw [Look.read_ok h18,h19] at t2
  have i := Look.undeclared_ok h22
  rw [h23,h24,h25,h26] at i
  have same : site = d.2.2.1 := by
    rw [loc]
    obtain ⟨u,⟨s1,s2⟩⟩ := site
    simp only at u1 u2 u3
    have e1 : s1 = start := UScalar.eq_of_val_eq (by rw [u2,hs])
    have e2 : s2 = finish := UScalar.eq_of_val_eq (by rw [u3,he])
    rw [u1,e1,e2]
  refine ⟨a1,a2,a3,a4,h2,pending,h3,?_⟩
  rw [ite_eq_right other]
  refine ⟨no,a5,m.1,m.2,body,out,place,dot,d.1,d.2.1,d.2.2.1,d.2.2.2,route,binding,Look.member_ok h5 hg,
    h6,Look.single_ok h7,h8,Look.written_ok h9,Look.always_ok h10,h11,Look.always_ok h12,h15,
    Look.missing_ok h16,t1,t2,Look.spelled_ok h20 hf,by rw [loc],by rw [loc,hn]; exact hs,
    by rw [loc]; change finish.val = start.val + 3; omega,?_⟩
  rw [← same,← i]
  exact one

theorem closed_timing : ∀ (cap : Usize), ∀ row ∈ ["x","~x","x~","Tmp"],
    ∃ t : RustM3.Units, ∃ ops : Slice prelude.Operation, ∃ table : modules.source.Inputs, ∃ a,
      t.val = RustM2.Encoding.units (Required.beforeMiss row ++ "foo\nn\n}\nH(0)") ∧
      ops.val = [] ∧ table.resources.val = [] ∧ table.limits = ⟨64#usize,256#usize,8388608#usize⟩ ∧
      with_modules t cap .Native ops ⟨1073741824#usize,none⟩ (some table) = .ok a ∧
      Required.ClosedTiming a cap.val row := by
  intro cap row mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact closed_case (by decide) KernelRuns.text.closed_x.same KernelRuns.text.closed_x.small
      KernelRuns.text.before_x.length
      (by decide) closed_x cap
  · exact closed_case (by decide) KernelRuns.text.closed_px.same KernelRuns.text.closed_px.small
      KernelRuns.text.before_px.length
      (by decide) closed_px cap
  · exact closed_case (by decide) KernelRuns.text.closed_xp.same KernelRuns.text.closed_xp.small
      KernelRuns.text.before_xp.length
      (by decide) closed_xp cap
  · refine bare_case KernelRuns.text.closed_tmp.same KernelRuns.text.closed_tmp.small
      KernelRuns.Look.waits.same cap (closed_tmp cap.val) ?_
    rintro a id ⟨ds,es,ls,_,sum,h⟩
    obtain ⟨a1,a2,a3,a4,a5,rfl,a6,a7,rfl,pending,a8,_⟩ := Look.waits_ok h
    exact ⟨a1,a2,a3,a4,a6,pending,a8,by rw [ite_eq_left rfl]; exact ⟨a7,a5,sum⟩⟩

end RustM4.SourceRuns
