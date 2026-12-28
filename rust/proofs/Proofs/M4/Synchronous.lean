import Proofs.M4.Iteration
import Relations.M4.Votes

/-! A round takes an immutable table, threads storage and resource
charges, and returns a separate vector. Every equation in that vector
was composed against the entire preceding table. A short round returns
an empty vector and never leaks its successful prefix. -/

namespace RustM4.Rounds

open Aeneas.Std katlang_kernel RustM2

abbrev Key := signature.Key
abbrev Reading := signature.rounds.Reading
abbrev Answer := Option signature.Answer
abbrev Values := Vec Answer

structure State where
  graph : graph.Graph
  bill : budget.Meter

structure Context where
  env : scope.Scopes
  equations : signature.System
  members : Slice Key

def tick (r : Reading) : Reading :=
  {r with rounds := core.num.Usize.saturating_add r.rounds 1#usize}

abbrev visit (c : Context) (r : Reading) (a : State) (k : Key) :=
  signature.rounds.Reading.equation r a.graph c.env c.equations k a.bill

inductive Simultaneous (c : Context) (r : Reading) :
    State → List Key → State → List Answer → Prop where
  | nil {a} : Simultaneous c r a [] a []
  | cons {a b d : State} {k ks ans out} :
      visit c r a k = .ok (some ans,b.graph,b.bill) →
      Simultaneous c r b ks d out →
      Simultaneous c r a (k::ks) d (some ans::out)

inductive Incomplete (c : Context) (r : Reading) :
    State → List Key → State → Prop where
  | halt {a d : State} {k ks} : visit c r a k = .ok (none,d.graph,d.bill) →
      Incomplete c r a (k::ks) d
  | cons {a b d : State} {k ks ans} :
      visit c r a k = .ok (some ans,b.graph,b.bill) →
      Incomplete c r b ks d → Incomplete c r a (k::ks) d

variable {c : Context} {r : Reading} {a b : State} {ks : List Key} {answers : List Answer}

theorem size (valid : Simultaneous c r a ks b answers) :
    answers.length = ks.length ∧ none ∉ answers := by
  induction valid with
  | nil => simp
  | cons _ _ ih => simp [ih]

abbrev sweep (c : Context) (r : Reading) (a : State) (it : Iter Key) (v : Values) :=
  signature.rounds.Reading.step_loop it r.consulted r.classes r.cells r.unassigned r.waiting r.rounds
    r.classifications a.graph c.env c.equations a.bill v

abbrev round (c : Context) (r : Reading) (a : State) :=
  signature.rounds.Reading.step r a.graph c.env c.equations c.members a.bill

theorem computed {it : Iter Key} (tail : Rest it ks) {v : Values}
    (room : v.val.length + ks.length ≤ Usize.max) (path : Simultaneous c r a ks b answers) :
    ∃ z, sweep c r a it v = .ok (z,b.graph,b.bill) ∧ z.val = v.val ++ answers := by
  induction path generalizing it v with
  | nil =>
    rw [sweep,signature.rounds.Reading.step_loop,exhausted tail,bind_ok]
    exact ⟨v,rfl,by simp⟩
  | @cons a d f k rest x ys applied _ ih =>
    obtain ⟨j,get,more⟩ := RustM2.more tail
    simp only [List.length_cons] at room
    obtain ⟨u,put,list⟩ := RustM2.push v (some x) (by omega)
    obtain ⟨z,run,final⟩ := ih more (v := u) (by simp [list];omega)
    refine ⟨z,?_,by simp [final,list]⟩
    rw [sweep,signature.rounds.Reading.step_loop,get,bind_ok]
    cases r
    simp [visit] at applied
    simpa [applied,put,sweep] using run

theorem batch (path : Simultaneous c (tick r) a c.members.val b answers) :
    ∃ z, round c r a = .ok (z,tick r,b.graph,b.bill) ∧ z.val = answers ∧
      z.val.length = c.members.val.length := by
  let it : Iter Key := ⟨c.members,0⟩
  have rest : Rest it c.members.val := by simp [Rest,it]
  obtain ⟨z,run,list⟩ := computed rest (v := alloc.vec.Vec.new _) (by simp) path
  have go : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter c.members = .ok it := rfl
  refine ⟨z,?_,by simpa using list,by simp [list,(size path).1]⟩
  unfold sweep tick at run
  simp [round,signature.rounds.Reading.step,lift,go,run,tick]

theorem empty {it : Iter Key} (tail : Rest it ks) {v : Values}
    (room : v.val.length + ks.length ≤ Usize.max) (path : Incomplete c r a ks b) :
    sweep c r a it v = .ok (alloc.vec.Vec.new _,b.graph,b.bill) := by
  induction path generalizing it v with
  | halt applied =>
    obtain ⟨_,get,_⟩ := RustM2.more tail
    rw [sweep,signature.rounds.Reading.step_loop,get,bind_ok]
    cases r
    simp [visit] at applied
    simp [applied]
  | @cons a d f k rest x applied _ ih =>
    obtain ⟨j,get,more⟩ := RustM2.more tail
    simp only [List.length_cons] at room
    obtain ⟨u,put,list⟩ := RustM2.push v (some x) (by omega)
    have run := ih more (v := u) (by simp [list];omega)
    rw [sweep,signature.rounds.Reading.step_loop,get,bind_ok]
    cases r
    simp [visit] at applied
    simpa [applied,put,sweep] using run

theorem stopped (path : Incomplete c (tick r) a c.members.val b) :
    round c r a = .ok (alloc.vec.Vec.new _,tick r,b.graph,b.bill) := by
  let it : Iter Key := ⟨c.members,0⟩
  have rest : Rest it c.members.val := by simp [Rest,it]
  have run := empty rest (v := alloc.vec.Vec.new _) (by simp) path
  have go : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter c.members = .ok it := rfl
  unfold sweep tick at run
  simp [round,signature.rounds.Reading.step,lift,go,run,tick]

end RustM4.Rounds
