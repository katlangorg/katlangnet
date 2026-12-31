import Proofs.M4.SourceRunsLook

/-! The first run: a text with an unsupported string and no resource. -/

open Aeneas Aeneas.Std Result

set_option backward.match.sparseCases false

namespace RustM4.SourceRuns

open katlang_kernel

namespace Look

def doubled (d : diagnostics.Diagnostic) (s e : Usize) : Result Unit :=
  match d with
  | ⟨.Lexical .UnsupportedDouble,some ⟨a,b⟩,.Error⟩ => do
    massert (a = s)
    massert (b = e)
  | _ => fail .panic

def unavailable (n : reports.Notice) (s e : Usize) : Result Unit :=
  match n with
  | ⟨.Loading,some ⟨u,⟨a,b⟩⟩,.Unavailable,.Error⟩ => do
    massert (u = 0#usize)
    massert (a = s)
    massert (b = e)
  | _ => fail .panic

private theorem doubled_ok {d : diagnostics.Diagnostic} {s e : Usize} {u : Unit} (h : doubled d s e = ok u) :
    d = ⟨.Lexical .UnsupportedDouble,some ⟨s,e⟩,.Error⟩ := by
  unfold doubled at h
  split at h
  · simp only [bind_iff,massert_iff] at h
    obtain ⟨_,rfl,rfl⟩ := h
    rfl
  · exact absurd h fail_not_ok

private theorem unavailable_ok {n : reports.Notice} {s e : Usize} {u : Unit} (h : unavailable n s e = ok u) :
    n = ⟨.Loading,some ⟨0#usize,⟨s,e⟩⟩,.Unavailable,.Error⟩ := by
  unfold unavailable at h
  split at h
  · simp only [bind_iff,massert_iff] at h
    obtain ⟨_,rfl,_,rfl,rfl⟩ := h
    rfl
  · exact absurd h fail_not_ok

def skipped (m : modules.source.Modules) (flag : Bool) : Result Unit := do
  empty m.requests
  empty m.sources
  empty m.splices
  massert (m.syntax_blocked = flag)
  massert (m.cancelled = false)

private theorem skipped_ok {m : modules.source.Modules} {flag : Bool} {u : Unit} (h : skipped m flag = ok u) :
    Loading.Skipped m flag := by
  simp only [skipped,bind_iff,massert_iff,empty_iff] at h
  obtain ⟨_,h1,_,h2,_,h3,_,h4,h5⟩ := h
  exact ⟨h1,h2,h3,h4,h5⟩

def openHere (a : Analysis) (ds es : List diagnostics.Diagnostic) (ls : List reports.Notice) :
    Result Unit := do
  skipped a.modules true
  absent a.admission
  let d ← one ds
  doubled d 5#usize 11#usize
  let e ← one es
  doubled e 5#usize 11#usize
  let n ← one ls
  unavailable n 5#usize 11#usize

end Look

end RustM4.SourceRuns

copy_runs RustM4.SourceRuns.Look.openHere
copy_text open_here := "open \"here\"\n2"

namespace RustM4.SourceRuns

open katlang_kernel

def OpenHere (c : Nat) : Prop :=
  seen (KernelRuns.analyze (Vect.of KernelRuns.text.open_here) c .Native) KernelRuns.Look.openHere =
    some (least c 1000,least c 1000)

private theorem open_here_run (c : Nat) : OpenHere c := every (by by_running) c

theorem open_here : ∀ cap : Usize, ∃ t : RustM3.Units, ∃ a,
    t.val = RustM2.Encoding.units "open \"here\"\n2" ∧
    analyze t cap .Native = .ok a ∧ Loading.Skipped a.modules true ∧ a.admission = none ∧
    let atWord : source.Span := ⟨5#usize,11#usize⟩
    let syntaxError : diagnostics.Diagnostic := ⟨.Lexical .UnsupportedDouble,some atWord,.Error⟩
    let unavailable : reports.Notice := ⟨.Loading,some ⟨0#usize,atWord⟩,.Unavailable,.Error⟩
    RustM3.Retains a.document.diagnostics [syntaxError] (min cap.val 1000) ∧
    Reporting.Summary a.reports [syntaxError] [unavailable] (min cap.val 1000) := by
  intro cap
  obtain ⟨t,ht,st⟩ := submitted KernelRuns.text.open_here.same (by decide)
  obtain ⟨a,_,run,ds,es,ls,keep,sum,seen⟩ := seen_same
    (KernelRuns.analyze.same _ _ st _ _ rfl _ _ .Native) KernelRuns.Look.openHere.same (open_here_run cap.val)
  simp only [Look.openHere,Look.bind_iff,Look.absent_iff,Look.one_iff] at seen
  obtain ⟨_,h1,_,h2,d,rfl,_,hd,e,rfl,_,he,n,rfl,hn⟩ := seen
  cases Look.doubled_ok hd
  cases Look.doubled_ok he
  cases Look.unavailable_ok hn
  exact ⟨t,a,ht,run,Look.skipped_ok h1,h2,keep,sum⟩

end RustM4.SourceRuns
