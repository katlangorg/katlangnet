import Proofs.M4.SourceClauseArrivalGauge

/-! Express amounts on the stack of a clean parse. A producer can borrow
only while at the front. Its first advance repays that loan. -/

namespace RustM4.Configured.SourceClauseArrival.Gauge

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom
open Journal (OnTape Tracked stamp Clean)
open Meter (Valid Ranked Edge clock key keys load width Pays Spent monotone still)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem Quiet.tail (h : Quiet xs) : Quiet xs.tail :=
  fun l hit => h l (List.tail_subset _ hit)

def Hot (r : reader.Reader) :=
  ∃ t, reader.Reader.current r = .ok t ∧ t.kind ≠ .EndOfFile ∧ layout.closer t.kind = .ok false

def Ready (r : reader.Reader) (xs : List Action) :=
  Quiet xs ∨ ∃ l ys, xs = .Body (.Target l) :: ys ∧ Quiet ys ∧ Hot r

theorem Ready.rest (h : Ready r (x :: xs)) : Quiet xs := by
  rcases h with safe | ⟨_,_,eq,safe,_⟩
  · exact safe.tail
  cases eq
  exact safe

def Due (r : reader.Reader) : Action → Prop
  | .Expr (.List ..) | .Expr (.Expression _) | .Expr .Unary | .Expr .Primary => Hot r
  | .Pattern (.Atom _) => Meter.Binder r
  | _ => False

inductive Credit (r : reader.Reader) : List Action → Nat → Prop
  | clear {xs : List Action} : Credit r xs 0
  | due {x : Action} {xs : List Action} : Due r x → Credit r (x :: xs) 123
  | stop {xs : List Action} : r.stopped = true → Credit r xs 123

theorem Credit.high (h : Credit r xs i) : i ≤ 123 := by cases h <;> decide

theorem Credit.zero (h : Credit r (x :: xs) i) (live : r.stopped = false)
    (none : ¬Due r x) : i = 0 := by
  cases h with
  | clear => rfl
  | due yes => contradiction
  | stop no => rw [live] at no;contradiction

def Funded (r : reader.Reader) (a : raw.Tree) (xs : List Action) (units : Nat) :=
  Valid a (keys xs) ∧ Ready r xs ∧ ∃ i, Credit r xs i ∧ total a xs + 2 * units ≤ 190 * clock r + 8 + i

def Issued (p : Parser) (x : Action) (q : Parser) :=
  ∀ xs, Machine.Pending p.stack xs → ∀ units, Funded p.input p.tree (x :: xs) units →
    ∃ ys, Machine.Pending q.stack ys ∧ Funded q.input q.tree ys (units + added x)

structure Start (w : Driver.SourceFile) (p q : Parser) : Prop where
  prior : Journal.OnTape w (stamp p.input)
  live : p.input.stopped = false
  track : Tracked (stamp p.input) (stamp q.input)
  clean : Clean (stamp q.input)

theorem Start.mono (h : Start w p q) : clock p.input ≤ clock q.input := monotone h.track

theorem Start.closed (h : Start w p q) (empty : key x = []) (none : ¬Due p.input x)
    (step : Flow p.tree p.stack q.tree q.stack i) (price : i + 2 * added x ≤ fee x) : Issued p x q := by
  rintro xs stack units ⟨ok,quiet,k,owed,bound⟩
  obtain ⟨ys,after,work⟩ := step xs stack
  rw [cons _ _ _ empty,owed.zero h.live none] at bound
  simp only [keys,List.flatMap_cons,empty,List.nil_append] at ok
  obtain ⟨final,safe,used⟩ := work ok quiet.rest
  have := h.mono
  exact ⟨ys,after,final,.inl safe,0,.clear,by omega⟩

theorem paid (advance : clock p.input < clock q.input) (empty : key x = [])
    (step : Flow p.tree p.stack q.tree q.stack i) (price : i + 2 * added x ≤ fee x + 67) : Issued p x q := by
  rintro xs stack units ⟨ok,quiet,k,owed,bound⟩
  obtain ⟨ys,after,work⟩ := step xs stack
  rw [cons _ _ _ empty] at bound
  simp only [keys,List.flatMap_cons,empty,List.nil_append] at ok
  obtain ⟨final,safe,used⟩ := work ok quiet.rest
  have := owed.high
  exact ⟨ys,after,final,.inl safe,0,.clear,by omega⟩

theorem Start.advanced (h : Start w p q) (advance : clock p.input < clock q.input)
    (empty : key x = []) (none : ¬Due p.input x)
    (step : Flow p.tree p.stack q.tree q.stack i) (price : i + 2 * added x ≤ fee x + 190) :
    Issued p x q := by
  rintro xs stack units ⟨ok,quiet,k,owed,bound⟩
  obtain ⟨ys,after,work⟩ := step xs stack
  rw [cons _ _ _ empty,owed.zero h.live none] at bound
  simp only [keys,List.flatMap_cons,empty,List.nil_append] at ok
  obtain ⟨final,safe,used⟩ := work ok quiet.rest
  exact ⟨ys,after,final,.inl safe,0,.clear,by omega⟩

theorem Start.borrow (h : Start w p q) (empty : key x = []) (none : ¬Due p.input x)
    (step : Flow p.tree p.stack q.tree q.stack i) (price : i + 2 * added x ≤ fee x + 123)
    (front : ∀ ys, Machine.Pending q.stack ys → Credit q.input ys 123) : Issued p x q := by
  rintro xs stack units ⟨ok,quiet,k,owed,bound⟩
  obtain ⟨ys,after,work⟩ := step xs stack
  rw [cons _ _ _ empty,owed.zero h.live none] at bound
  simp only [keys,List.flatMap_cons,empty,List.nil_append] at ok
  obtain ⟨final,safe,used⟩ := work ok quiet.rest
  have := h.mono
  exact ⟨ys,after,final,.inl safe,123,front ys after,by omega⟩

theorem Start.transfer (h : Start w p q) (empty : key x = [])
    (step : Flow p.tree p.stack q.tree q.stack i) (price : i + 2 * added x ≤ fee x)
    (front : Due p.input x → ∀ ys, Machine.Pending q.stack ys → Credit q.input ys 123) :
    Issued p x q := by
  by_cases needed : Due p.input x
  · rintro xs stack units ⟨ok,quiet,k,owed,bound⟩
    obtain ⟨ys,after,work⟩ := step xs stack
    rw [cons _ _ _ empty] at bound
    simp only [keys,List.flatMap_cons,empty,List.nil_append] at ok
    obtain ⟨final,safe,used⟩ := work ok quiet.rest
    have := h.mono
    have high := owed.high
    exact ⟨ys,after,final,.inl safe,123,front needed ys after,by omega⟩
  exact h.closed empty needed step price

theorem Start.stop (h : Start w p q) (empty : key x = [])
    (step : Flow p.tree p.stack q.tree q.stack i) (price : i + 2 * added x ≤ fee x)
    (stopped : q.input.stopped = true) : Issued p x q :=
  h.transfer empty step price (fun _ _ _ => .stop stopped)

theorem front {m : Parser} {e} (flow : Flow p.tree p.stack m.tree m.stack i)
    (last : Parser.expression m e = .ok q) (stack : Machine.Pending p.stack xs)
    (after : Machine.Pending q.stack ys) (due : Due q.input (.Expr e)) :
    Credit q.input ys 123 := by
  obtain ⟨zs,ok,_⟩ := flow _ stack
  rw [Parser.expression] at last
  obtain ⟨_,push,last⟩ := returned last
  cases Result.ok_injective last
  rw [Uses.one_stack after (Targets.pushed ok push)]
  exact .due due

theorem Start.hot (h : Start w p q) (same : clock q.input = clock p.input)
    (ok : Hot p.input) : Hot q.input := by
  obtain ⟨t,current,live,close⟩ := ok
  exact ⟨t,still h.track same current,live,close⟩

theorem Start.pass {m : Parser} {e} (h : Start w p q)
    (flow : Flow p.tree p.stack m.tree m.stack i)
    (step : Parser.expression m e = .ok q) (empty : key x = [])
    (price : i + fee (.Expr e) + 2 * added x ≤ fee x)
    (old : Due p.input x → Hot p.input)
    (new : Hot q.input → Due q.input (.Expr e)) : Issued p x q := by
  have cost := flow.trans (expression step)
  by_cases lt : clock p.input < clock q.input
  · exact paid lt empty cost (by omega)
  have equal := Nat.le_antisymm (Nat.le_of_not_gt lt) h.mono
  intro xs prior
  refine h.transfer empty cost price ?_ xs prior
  intro due ys after
  exact front (p := p) flow step prior after (new (h.hot equal (old due)))

theorem Start.within {m : Parser} {t} (h : Start w p q)
    (read : reader.Reader.current p.input = .ok t) (live : t.kind ≠ .EndOfFile)
    (prior : Flow p.tree p.stack m.tree m.stack 0)
    (track : Tracked (stamp p.input) (stamp m.input))
    (later : Tracked (stamp m.input) (stamp q.input))
    (strict : Journal.OnTape w (stamp m.input) →
      reader.Reader.current m.input = .ok t → t.kind ≠ .EndOfFile → clock m.input < clock q.input)
    (work : Flow m.tree m.stack q.tree q.stack i) (price : i + 2 * added x ≤ 190) (empty : key x = [])
    (none : ¬Due p.input x) :
    Issued p x q := by
  have progress : clock p.input < clock q.input := by
    by_cases earlier : clock p.input < clock m.input
    · exact earlier.trans_le (monotone later)
    have eq := Nat.le_antisymm (Nat.le_of_not_gt earlier) (monotone track)
    exact (monotone track).trans_lt (strict (track.bound h.prior) (still track eq read) live)
  exact h.advanced progress empty none (prior.trans work) (by omega)

scoped macro "g_price_step" : tactic => `(tactic| first | decide | (simp only [fee,added]; decide))

scoped macro "g_free_step" : tactic => `(tactic|
  first
  | (apply Gauge.done; exact Flow.refl _ _)
  | apply Gauge.impossible
  | (apply Gauge.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

scoped macro "g_charge_step" t:tactic : tactic => `(tactic|
  first
  | (apply Gauge.increase; $t; g_price_step)
  | (apply Gauge.sequence; $t
     case endTree => intros; rfl
     case endStack => intros; rfl
     case cost => g_price_step
     port_arg)
  | (apply Gauge.sequence (i := 0) <;>
      [skip; port_arg; (intros; rfl); (intros; rfl); exact Nat.zero_le _])
  | g_free_step)

scoped macro "g_storage_step" : tactic => `(tactic|
  first
  | apply Gauge.reserve_patterns
  | apply Gauge.reserve_rows
  | apply Gauge.append_pattern
  | apply Gauge.update_pattern
  | apply Gauge.queue
  | apply Gauge.expr
  | (apply Gauge.body_step; rfl))

scoped macro "g_value_step" : tactic => `(tactic|
  first
  | apply Gauge.operand
  | (apply Gauge.node; exact fun _ => trivial)
  | apply Gauge.placeholder
  | apply Gauge.after_token
  | g_storage_step)

end RustM4.Configured.SourceClauseArrival.Gauge
