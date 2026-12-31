import Proofs.M4.SourceRunsPathChecks

/-! The three failed member reads, for every capacity. -/

open Aeneas Aeneas.Std Result

namespace RustM4.SourceRuns

open katlang_kernel

noncomputable def directRun (c : Nat) : Prop :=
  seen (KernelRuns.analyze (Vect.of KernelRuns.text.path_direct) c .Native)
    (KernelRuns.Look.direct (Vect.of KernelRuns.text.name_g) (Vect.of KernelRuns.text.name_p)
      (Vect.of KernelRuns.text.name_q)) = some (least c 1000,least c 1000)
noncomputable def innerRun (c : Nat) : Prop :=
  seen (KernelRuns.analyze (Vect.of KernelRuns.text.path_inner) c .Native)
    (KernelRuns.Look.inner (Vect.of KernelRuns.text.name_g) (Vect.of KernelRuns.text.name_p)
      (Vect.of KernelRuns.text.name_q) (Vect.of KernelRuns.text.name_hidden)) =
      some (least c 1000,least c 1000)
noncomputable def outerRun (c : Nat) : Prop :=
  seen (KernelRuns.analyze (Vect.of KernelRuns.text.path_outer) c .Native)
    (KernelRuns.Look.outer (Vect.of KernelRuns.text.name_g) (Vect.of KernelRuns.text.name_p)
      (Vect.of KernelRuns.text.name_q) (Vect.of KernelRuns.text.name_x)) =
      some (least c 1000,least c 1000)

theorem path_direct (c : Nat) : directRun c := every (by by_running) c
theorem path_inner (c : Nat) : innerRun c := every (by by_running) c
theorem path_outer (c : Nat) : outerRun c := every (by by_running) c

/-- A check on a run without loading gives the clause for one text. -/
private theorem plain_case {s : String} {l : List Nat} (hl : Spelled s l) (small : l.length ≤ 4294967295)
    {β' β : Type} {R : β' → β → Prop} {t' : Check' β'} {t : Check β} (agree : Agrees R t' t) (cap : Usize)
    (run : seen (KernelRuns.analyze (Vect.of l) cap.val .Native) t' =
      some (least cap.val 1000,least cap.val 1000))
    {P : Analysis → Prop} (post : ∀ a y, Shown a cap.val t y → P a) :
    ∃ t : RustM3.Units, ∃ a, t.val = RustM2.Encoding.units s ∧ analyze t cap .Native = .ok a ∧ P a := by
  obtain ⟨x,hx,sx⟩ := submitted hl small
  obtain ⟨a,y,r,shown⟩ := seen_same (KernelRuns.analyze.same _ _ sx _ _ rfl _ _ .Native) agree run
  exact ⟨x,a,hx,r,post a y shown⟩

theorem path_reports : ∀ (cap : Usize), ∀ sample ∈ [("Q","Fam.Q","Q",false),
      ("Hidden","Fam.Hidden.Q","Hidden",false),("Hidden","1.Q","P",true)],
    ∃ t : RustM3.Units, ∃ a, t.val = RustM2.Encoding.units (Required.failedRead sample.1 sample.2.1) ∧
      analyze t cap .Native = .ok a ∧ Required.PathReport a cap.val sample.2.2.1 sample.2.2.2 := by
  intro cap sample mem
  obtain ⟨g,hg,sg⟩ := submitted KernelRuns.text.name_g.same (by decide)
  obtain ⟨p,hp,sp⟩ := submitted KernelRuns.text.name_p.same (by decide)
  obtain ⟨q,hq,sq⟩ := submitted KernelRuns.text.name_q.same (by decide)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · refine plain_case KernelRuns.text.path_direct.same KernelRuns.text.path_direct.small
      (t := Look.direct g p q) (KernelRuns.Look.direct.same _ _ sg _ _ sp _ _ sq) cap (path_direct cap.val) ?_
    rintro a _ ⟨ds,es,ls,_,sum,h⟩
    simp only [Look.direct,Look.bind_iff,Look.empty_iff] at h
    obtain ⟨r,h1,_,h2,s,h3,e,h4,family,h5,h6⟩ := h
    obtain ⟨k,m,r1,r2,r3,r4⟩ := Look.entry_ok h1 hg hp
    obtain ⟨b,out,b1,b2,b3⟩ := Look.summand_ok h3
    have stored := Look.edge_ok h4 hq
    rw [Look.branch_ok h5] at stored
    exact ⟨⟨r.1,k,r.2.1,m,r.2.2.1,r.2.2.2,r1,r2,r3,r4,h2⟩,r.1,k,r.2.1,m,r.2.2.1,b,out,s.1,s.2,e.1,r1,r2,r3,
      b1,b2,b3,family,stored,Look.deniedAt_ok h6 hq sum⟩
  · obtain ⟨x,hx,sx⟩ := submitted KernelRuns.text.name_hidden.same (by decide)
    refine plain_case KernelRuns.text.path_inner.same KernelRuns.text.path_inner.small
      (t := Look.inner g p q x) (KernelRuns.Look.inner.same _ _ sg _ _ sp _ _ sq _ _ sx) cap (path_inner cap.val) ?_
    rintro a _ ⟨ds,es,ls,_,sum,h⟩
    simp only [Look.inner,Look.bind_iff,Look.empty_iff] at h
    obtain ⟨r,h1,_,h2,s,h3,e,h4,_,h5,f,h6,family,h7,h8⟩ := h
    obtain ⟨k,m,r1,r2,r3,r4⟩ := Look.entry_ok h1 hg hp
    obtain ⟨b,out,b1,b2,b3⟩ := Look.summand_ok h3
    have first := Look.edge_ok h4 hq
    rw [Look.failure_ok h5] at first
    have second := Look.edge_ok h6 hx
    rw [Look.branch_ok h7] at second
    exact ⟨⟨r.1,k,r.2.1,m,r.2.2.1,r.2.2.2,r1,r2,r3,r4,h2⟩,r.1,k,r.2.1,m,r.2.2.1,b,out,s.1,s.2,e.1,r1,r2,r3,
      b1,b2,b3,f.1,family,first,second,Look.deniedAt_ok h8 hx sum⟩
  · obtain ⟨x,hx,sx⟩ := submitted KernelRuns.text.name_x.same (by decide)
    refine plain_case KernelRuns.text.path_outer.same KernelRuns.text.path_outer.small
      (t := Look.outer g p q x) (KernelRuns.Look.outer.same _ _ sg _ _ sp _ _ sq _ _ sx) cap (path_outer cap.val) ?_
    rintro a _ ⟨ds,es,ls,_,sum,h⟩
    simp only [Look.outer,Look.bind_iff,Look.lone_iff,Look.massert_iff,Look.nth_iff] at h
    obtain ⟨r,h1,need,h2,_,h3,_,h4,_,h5,s,h6,e,h7,miss,h8,head,h9,final,h10,h11⟩ := h
    obtain ⟨k,m,r1,r2,r3,r4⟩ := Look.entry_ok h1 hg hp
    obtain ⟨b,out,b1,b2,b3⟩ := Look.summand_ok h6
    have stored := Look.edge_ok h7 hq
    rw [Look.extended_ok h8] at stored
    exact ⟨⟨r.1,k,r.2.1,m,r.2.2.1,r.2.2.2,r1,r2,r3,r4,need,h2,h3,h4,Look.spelled_ok h5 hx⟩,
      r.1,k,r.2.1,m,r.2.2.1,b,out,s.1,s.2,e.1,r1,r2,r3,b1,b2,b3,
      miss,head,final,stored,h9,Look.single_ok h10,Look.deniedAt_ok h11 hp sum⟩

end RustM4.SourceRuns
