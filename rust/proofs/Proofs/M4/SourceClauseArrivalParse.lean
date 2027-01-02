import Proofs.M4.SourceClauseArrivalHeads
import Proofs.M4.SourceClauseArrivalAccepted

/-! Complete the smaller clock rate along the actual clean path,
including the pattern jobs and the final read of the parser tree. -/

namespace RustM4.Configured.SourceClauseArrival.Gauge

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom
open Journal (OnTape Tracked stamp Clean)
open Meter (Valid Ranked Edge clock key keys load width Pays Spent monotone still)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open Meter (token_is Protected start_tape)

private theorem new_item {into} (step : patterns.Parser.pattern_item p into = .ok q)
    (prior : Machine.Pending p.stack xs) :
    Machine.Pending q.stack (.Pattern (.Atom into) :: .Pattern (.More into) :: xs) := by
  rw [patterns.Parser.pattern_item,patterns.Parser.schedule_pattern] at step
  obtain ⟨m,first,step⟩ := returned step
  obtain ⟨_,push,first⟩ := returned first
  cases Result.ok_injective first
  rw [patterns.Parser.schedule_pattern] at step
  obtain ⟨_,other,step⟩ := returned step
  cases Result.ok_injective step
  exact Targets.pushed (Targets.pushed prior push) other

private theorem next_item {t into} (h : Start w p q)
    (current : reader.Reader.current p.input = .ok t)
    (yes : patterns.starts t.kind = .ok true)
    (step : patterns.Parser.pattern_item { p with input := r } into = .ok q) :
    Issued p (.Pattern (.More into)) q := by
  have work := pattern_item _ _ _ step
  by_cases lt : clock p.input < clock q.input
  · exact paid lt rfl work (by g_price_step)
  have equal := Nat.le_antisymm (Nat.le_of_not_gt lt) h.mono
  intro xs prior
  refine h.borrow rfl id work (by g_price_step) ?_ xs prior
  intro ys stack
  rw [Uses.one_stack stack (new_item step prior)]
  exact .due (show Meter.Binder q.input from ⟨t,still h.track equal current,yes⟩)

private theorem full_atom {r s text into} (h : Start w p q)
    (entry : reader.Reader.enter p.input 1#usize = .ok (true,r))
    (push : parser.Stack.push p.stack .Exit = .ok s)
    (step : patterns.Parser.atom { p with input := r, stack := s } text into = .ok q) :
    Issued p (.Pattern (.Atom into)) q := by
  let m := { p with input := r, stack := s }
  have before := Flow.plan p.tree push rfl
  by_cases lt : clock p.input < clock q.input
  · exact paid lt rfl (before.trans (atom_cost m text into _ step)) (by g_price_step)
  have move : Tracked (stamp p.input) (stamp r) := Journal.enter _ _ _ entry
  have a := monotone move
  have b : clock r ≤ clock q.input := monotone (Journal.atom m text into q step)
  obtain ⟨cost,no⟩ := unmoved_atom (p := m) (move.bound h.prior) step
    (show clock q.input ≤ clock r by omega)
  refine h.closed rfl ?_ (before.trans cost) (by g_price_step)
  rintro ⟨t,read,yes⟩
  exact no ⟨t,still move (show clock r = clock p.input by omega) read,yes⟩

private theorem metered {into pos start} {m : Result Parser} (h : Start w p q)
    (run : m = .ok q) (cost : Work p.tree p.stack 0 m) :
    Issued p (.Pattern (.Meta into pos start)) q :=
  h.closed rfl id (cost _ run) (by g_price_step)

theorem parse_pattern {text task} (h : Start w p q)
    (run : patterns.Parser.parse_pattern p text task = .ok q) :
    Issued p (.Pattern task) q := by
  rw [patterns.Parser.parse_pattern.eq_def] at run
  cases task with
  | Meta into pos start =>
    apply metered h run
    repeat' g_charge_step g_storage_step
  | Close into items start errors => exact h.closed rfl id (close_pattern _ _ _ _ _ _ run) (by g_price_step)
  | Atom into =>
    obtain ⟨⟨b,r⟩,entry,run⟩ := returned run
    cases b
    · cases Result.ok_injective run
      exact h.stop rfl (.refl _ _) (by g_price_step) (Blocks.Expr.rejected entry)
    obtain ⟨s,push,run⟩ := returned run
    exact full_atom h entry push run
  | More into =>
    obtain ⟨t,read,run⟩ := returned run
    obtain ⟨b,comma,run⟩ := returned run
    cases b
    · obtain ⟨line,_,run⟩ := returned run
      cases line
      · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by g_price_step)
      obtain ⟨starter,yes,run⟩ := returned run
      cases starter
      · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by g_price_step)
      obtain ⟨star,_,run⟩ := returned run
      cases star
      · obtain ⟨_,_,run⟩ := returned run
        exact next_item h read yes run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨unary,_,run⟩ := returned run
      cases unary
      · cases Result.ok_injective run; exact h.closed rfl id (.refl _ _) (by g_price_step)
      obtain ⟨_,_,run⟩ := returned run
      exact next_item h read yes run
    obtain ⟨⟨_,r⟩,take,run⟩ := returned run
    have lt := Meter.advance h.prior read (by simp [token_is comma]) take
    have le : clock r ≤ clock q.input :=
      monotone (Journal.pattern_item { p with input := r } into q run)
    exact paid (lt.trans_le le) rfl (pattern_item { p with input := r } into _ run) (by g_price_step)

private theorem actions {v : Parser} {s : parser.Stack}
    (seen : Reached w v) (pop : parser.Stack.pop v.stack = .ok (some x,s))
    (h : Start w {v with stack := s} q)
    (run : Machine.dispatch w.text {v with stack := s} x = .ok q) :
    Issued {v with stack := s} x q := by
  cases x with
  | Expr e => exact parse_expression seen pop rfl h run
  | Body b => exact parse_body (text := w.text) (task := b) h run
  | Pattern t => exact parse_pattern (text := w.text) (task := t) h run
  | Exit =>
    cases Result.ok_injective run
    exact h.closed rfl id (.refl _ _) (by decide)

private theorem initial (w : Driver.SourceFile) : Funded w.initial.input w.initial.tree [Machine.start] 0 := by
  rw [w.start.allocated]
  refine ⟨⟨?_,?_⟩,.inl (by simp [Quiet,Machine.start]),0,.clear,?_⟩
  · simp [Ranked,Machine.root,Machine.setup,Machine.rootTree,Machine.output,
      Machine.blank,Arena.addBody,alloc.vec.Vec.new]
  · simp [Protected,keys,key,Machine.start,Machine.root,Machine.setup,Machine.rootTree,
      Machine.output,Machine.blank,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh]
  change 7 + 2 * 0 ≤ 190 * clock w.initial.input + 8 + 0
  omega

/-- Count writes at the two list continuations along the same dispatches. -/
inductive Counted (w : Driver.SourceFile) : Parser → List Action → Nat → Prop
  | start : Counted w w.initial [Machine.start] 0
  | next {m q : Parser} {s : parser.Stack} {x : Action} {xs ys} {k} :
      Counted w m (x :: xs) k → Reached w m →
      Machine.Pending m.stack (x :: xs) → Machine.Pending s xs →
      Machine.dispatch w.text {m with stack := s} x = .ok q →
      Machine.Pending q.stack ys → Counted w q ys (k + added x)

theorem ledger (path : Reached w p) (clean : Clean (stamp p.input)) :
    ∃ xs k, Counted w p xs k ∧ Machine.Pending p.stack xs ∧ Funded p.input p.tree xs k := by
  induction path with
  | start => exact ⟨_,_,.start,w.start.frames,initial w⟩
  | @next m act s y seen live pop step ih =>
    obtain ⟨xs,k,trace,stack,ok⟩ := ih ((Journal.dispatch step).clean clean)
    cases xs with
    | nil => rw [Machine.done stack] at pop;cases Result.ok_injective pop
    | cons x ys =>
      obtain ⟨after,get,next⟩ := Machine.pop stack
      have pair := Result.ok_injective (get.symm.trans pop)
      have same : x = act := Option.some.inj (congrArg Prod.fst pair)
      have stackEq : after = s := congrArg Prod.snd pair
      subst x after
      have tape := (Journal.history seen).bound (start_tape w)
      obtain ⟨zs,final,paid⟩ := actions seen pop ⟨tape,live,Journal.travel step,clean⟩ step ys next k ok
      exact ⟨_,_,trace.next seen stack next step final,final,paid⟩

theorem footprint {t cap profile d} (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0) :
    Meter.footprint d.tree ≤ 190 * t.val.length + 131 := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨_,w,q,eq,_,_,path,ok,_,tree⟩ := Journal.clean_parse le read clean
    obtain ⟨_,_,_,_,_,_,i,credit,spent⟩ := ledger path ok
    have cap := Meter.length_bound ((Journal.history path).bound (start_tape w))
    have high := credit.high
    rw [←tree,←eq]
    unfold total load at spent
    omega
  obtain ⟨_,again,_,blank,_⟩ := source_limit t cap profile (by omega)
  cases Result.ok_injective (again.symm.trans read)
  rw [((prior% MeterDocument ParserRoom.Meter.tokenless_prices) again blank).2]
  exact Nat.zero_le _

theorem narrow : NarrowParse := by
  intro _ t cap profile d read clean
  have bound := footprint read clean
  have := Absent.charge read
  unfold Meter.footprint at bound
  omega

end RustM4.Configured.SourceClauseArrival.Gauge
