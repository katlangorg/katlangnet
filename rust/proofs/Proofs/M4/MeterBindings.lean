import Proofs.M4.MeterBriskNames
import Proofs.M4.JournalAssignment

/-! Each additional assignment target follows a comma, even in
recovery. Count the resulting patterns against actual advances in
the extracted loop, without a bound on the number of targets. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations Journal

theorem assignment_target (p : Parser) (text) :
    Work p.tree p.stack 0 (assignments.Parser.assignment_target p text) := by
  unfold assignments.Parser.assignment_target
  repeat' free_step

theorem target_moves {text t first} (ok : Journal.OnTape w (stamp p.input))
    (current : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile)
    (step : assignments.Parser.assignment_target p text = .ok (first,q)) :
    clock p.input < clock q.input := by
  rw [assignments.Parser.assignment_target.eq_def] at step
  obtain ⟨_,_,step⟩ := returned step
  obtain ⟨v,loop,step⟩ := returned step
  obtain ⟨_,_,step⟩ := returned step
  obtain ⟨⟨_,u⟩,take,step⟩ := returned step
  have move := past ok current live (Journal.assignment_target_loop0 _ _ loop) take
  apply move.trans_le
  have later : Tracked (stamp u) (stamp q.input) := by
    refine (show ∀ {m : Result (raw.Binding × Parser)}, Journal.Keeps (stamp u) m →
        m = .ok (first,q) → Tracked (stamp u) (stamp q.input) from
      fun hold get => hold _ get) ?_ step
    repeat' first | apply Journal.assignment_target_loop1 | parse_step
  exact monotone later

private abbrev Additional (r : reader.Reader) (a : raw.Tree) (s : parser.Stack)
    (m : Result ParserRoom.Safe.Components) :=
  Returns (fun out => ∀ {w}, Journal.OnTape w (stamp r) →
    ∃ i, Flow a s (ParserRoom.Safe.assembled out).tree (ParserRoom.Safe.assembled out).stack i ∧
      13 * clock r + i ≤ 13 * clock (ParserRoom.Safe.assembled out).input) m

theorem bindings (text targets) : ∀ r t v d s o,
    Additional r t s (assignments.Parser.assignment_loop r t v d s o text targets) := by
  apply assignments.Parser.assignment_loop.fixpoint_induct text targets
    (motive := fun loop => ∀ r t v d s o, Additional r t s (loop r t v d s o))
  · frame_admissible
  intro loop ih r t v d s o out run w ok
  dsimp only at run
  obtain ⟨comma,yes,run⟩ := returned run
  cases comma
  · cases Result.ok_injective run
    exact ⟨0,Flow.refl _ _,le_rfl⟩
  obtain ⟨⟨_,v1⟩,take,run⟩ := returned run
  obtain ⟨⟨_,m⟩,target,run⟩ := returned run
  obtain ⟨a,save,run⟩ := returned run
  obtain ⟨token,read,kind⟩ := current_when yes
  have lt := Meter.advance ok read (by simp [kind]) take
  let before : Parser := ⟨v1,t,v,d,s,o⟩
  have move : Tracked (stamp v1) (stamp m.input) := Journal.assignment_target before _ _ target
  have tr : Tracked (stamp r) (stamp v1) := Journal.advance r _ take
  obtain ⟨i,cost,le⟩ := ih m.input a m.numbers m.declarations m.stack m.result out run
    (move.bound (tr.bound ok))
  have start : Flow t s m.tree m.stack 0 := Meter.assignment_target before _ _ target
  have := monotone move
  exact ⟨0+13+i,(start.trans ((pattern save).flow m.stack)).trans cost,by omega⟩

end RustM4.ParserRoom.Meter
