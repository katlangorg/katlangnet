import Proofs.Depth.Measures

/-! The outstanding paths decrease on each pop, including for weight-zero parts. -/

namespace RustM3.Depth

open Aeneas.Std katlang_kernel RustM2 parser parser.measure Grammar Storage

section

variable {t : raw.Tree} {w : Work} {p : Path} {a : Part} {js : Jobs} {xs : List Entry}

inductive Agenda (t : raw.Tree) : Jobs → List Entry → Prop where
  | none : Agenda t [] []
  | next {p : Path} {a s js xs} :
    Represents t a s → p.depth.val ≤ 640 → Agenda t js xs →
    Agenda t ((p,a)::js) (route p.depth.val p.nearest s ++ xs)

theorem Agenda.room (queue : Agenda t js xs) : js.length ≤ xs.length := by
  induction queue with
  | none => exact Nat.le_refl _
  | @next _ _ s _ _ _ _ _ ih =>
    cases s; simp [route]; omega

theorem length (p : Path) (ys : List Spine) : ys.length ≤ (routes p.depth.val p.nearest ys).length := by
  induction ys with
  | nil => simp
  | cons s ys ih => cases s; simp [routes,route]; omega

theorem Agenda.add {ps ys} (queue : Agenda t js xs) (rep : List.Forall₂ (Represents t) ps ys)
    (low : p.depth.val ≤ 640) :
    Agenda t (ps.map (p,·) ++ js) (routes p.depth.val p.nearest ys ++ xs) := by
  induction rep with
  | nil => simpa [routes] using queue
  | cons h _ ih => simpa [routes] using Agenda.next h low ih

theorem pull (pending : Slots w.tasks w.pending ((p,a)::js)) :
    ∃ q, Work.pop w = .ok (some (p,a),q) ∧ Slots q.tasks q.pending js ∧
      q.height = w.height ∧ q.missing = w.missing := by
  obtain ⟨nz,get,kept⟩ := Slots.less pending
  refine ⟨{w with pending := Slots.dec w.pending},?_,kept,rfl,rfl⟩
  simp [Work.pop,nz,lift,readAt,←Slots.dec.eq_def,get]

end

/-! Pending reports are emitted once, in order, preserving earlier diagnostics and the overflow state. -/

section

open diagnostics

variable {m : Parser} {ds : List Diagnostic} {cap : Nat}

def missingAt (s : source.Span) : Diagnostic := Recovery.report .MissingOutput s

def tooDeep (site : Option source.Span) : Diagnostic := ⟨.Syntax .Structure,site,.Error⟩

def noted (m : Parser) (n : Notices) := {m with input := {m.input with notes := n}}

theorem flush {xs : List source.Span} {it : Iter source.Span}
    (h : Rest it xs) (live : m.input.stopped = false)
    (ok : Retains m.input.notes ds cap) (bound : ds.length + xs.length ≤ Usize.max) :
    ∃ n, measure.Parser.preflight_loop0_loop0 it m = .ok (noted m n) ∧
      Retains n (ds ++ xs.map missingAt) cap := by
  induction xs generalizing it ds m with
  | nil =>
    refine ⟨m.input.notes,?_,by simpa using ok⟩
    rw [measure.Parser.preflight_loop0_loop0, exhausted h]
    simp [noted]
  | cons x xs ih =>
    obtain ⟨j,take,rest⟩ := more h
    simp only [List.length_cons] at bound
    obtain ⟨n,get,kept⟩ := Recovery.error ok (by omega) .MissingOutput x
    simp [Recovery.reports,live] at kept
    obtain ⟨q,run,a⟩ := ih (m := noted m n) rest live kept (by simp;omega)
    refine ⟨q,?_,by simpa [missingAt] using a⟩
    rw [measure.Parser.preflight_loop0_loop0,take]
    simp [get]
    exact run

end

/-! The first excessive path suppresses pending output complaints. A complete walk publishes the maximum height. -/

section

open diagnostics

variable {m : Parser} {ds : List Diagnostic} {cap : Nat} {w : Work}

inductive Verdict where
  | deep (blame : Option source.Span)
  | passed (height : Nat) (missing : List source.Span)

def check (seen : Nat) (pending : List source.Span) (xs : List Entry) : Verdict :=
  if let some e := xs.find? (fun v => decide (640 < v.height)) then .deep e.blame
  else .passed (xs.foldl (fun h v => max h v.height) seen)
    (pending ++ xs.filterMap Entry.missing)

theorem check_large {seen miss xs} {x : Entry} (h : 640 < x.height) :
    check seen miss (x :: xs) = .deep x.blame := by
  simp [check,List.find?,h]

theorem check_small {seen miss xs} {x : Entry} (h : x.height ≤ 640) :
    check seen miss (x :: xs) = check (max seen x.height) (miss ++ x.missing.toList) xs := by
  simp [check,List.find?,Nat.not_lt.mpr h]
  cases eq : x.missing <;> simp [eq]

def OutcomeOf (m : Parser) (ds : List Diagnostic) (cap : Nat)
    (op : Result (Option Usize × Parser)) (v : Verdict) : Prop :=
  match v with
  | .deep blame => ∃ n, op = .ok (none,noted m n) ∧ Retains n (ds ++ [tooDeep blame]) cap
  | .passed height misses => ∃ i n, op = .ok (some i,noted m n) ∧ i.val = height ∧
      Retains n (ds ++ misses.map missingAt) cap

theorem done (empty : Slots w.tasks w.pending []) (live : m.input.stopped = false)
    (ok : Retains m.input.notes ds cap) (bound : ds.length + w.missing.val.length ≤ Usize.max) :
    OutcomeOf m ds cap (measure.Parser.preflight_loop0 w m) (check w.height.val w.missing.val []) := by
  have zero : w.pending = 0#usize := by simp [eqval,Slots.size empty]
  have rest : Rest ⟨alloc.vec.Vec.deref w.missing,0⟩ w.missing.val := by simp [Rest]
  obtain ⟨n,get,kept⟩ := flush rest live ok bound
  simp [check,OutcomeOf]
  refine ⟨w.height,n,?_,rfl,kept⟩
  rw [measure.Parser.preflight_loop0]
  simp [Work.pop,zero,core.slice.Slice.iter,get]

end

end RustM3.Depth
