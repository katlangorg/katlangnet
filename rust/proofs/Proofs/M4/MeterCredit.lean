import Proofs.M4.MeterClock
import Proofs.M4.MeterFlow

/-! A row without a separator can schedule the next item before
advancing the cursor. Only the leading producer may carry this
credit. It must consume input, pass the credit to a more specific
producer, or stop. No tail of the stack can accumulate credits. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

def Ordinary (r : reader.Reader) :=
  ∃ t, reader.Reader.current r = .ok t ∧ t.kind ≠ .EndOfFile ∧
    layout.closer t.kind = .ok false ∧ reader.Reader.declares r = .ok false

def Binder (r : reader.Reader) :=
  ∃ t, reader.Reader.current r = .ok t ∧ patterns.starts t.kind = .ok true

def Due (r : reader.Reader) : Action → Prop
  | .Expr (.List ..) | .Expr (.Expression _) | .Expr .Unary | .Expr .Primary => Ordinary r
  | .Pattern (.Atom _) => Binder r
  | _ => False

inductive Credit (r : reader.Reader) : List Action → Nat → Prop
  | clear {xs : List Action} : Credit r xs 0
  | due {x : Action} {xs : List Action} : Due r x → Credit r (x :: xs) 288
  | stop {xs : List Action} : r.stopped = true → Credit r xs 288

theorem Credit.high (h : Credit r xs i) : i ≤ 288 := by cases h <;> decide

theorem Credit.zero (h : Credit r (x :: xs) i) (live : r.stopped = false)
    (none : ¬Due r x) : i = 0 := by
  cases h with
  | clear => rfl
  | due yes => contradiction
  | stop no => rw [live] at no;contradiction

def Funded (r : reader.Reader) (a : raw.Tree) (xs : List Action) :=
  Valid a (keys xs) ∧ ∃ i, Credit r xs i ∧ total a xs ≤ 380 * clock r + 8 + i

def Issued (p : Parser) (x : Action) (q : Parser) :=
  ∀ xs, Machine.Pending p.stack xs → Funded p.input p.tree (x :: xs) →
    ∃ ys, Machine.Pending q.stack ys ∧ Funded q.input q.tree ys

structure Start (w : Driver.SourceFile) (p q : Parser) : Prop where
  prior : Journal.OnTape w (stamp p.input)
  live : p.input.stopped = false
  track : Tracked (stamp p.input) (stamp q.input)

theorem Start.mono (h : Start w p q) : clock p.input ≤ clock q.input := monotone h.track

theorem Start.closed (h : Start w p q) (empty : key x = []) (none : ¬Due p.input x)
    (step : Flow p.tree p.stack q.tree q.stack i) (price : i ≤ minimumFee x) : Issued p x q := by
  rintro xs stack ⟨ok,k,owed,bound⟩
  obtain ⟨ys,after,work⟩ := step xs stack
  rw [cons _ _ _ empty,owed.zero h.live none] at bound
  simp only [keys,List.flatMap_cons,empty,List.nil_append] at ok
  have debit := (due_bounds x xs).1
  obtain ⟨final,used⟩ := work ok
  have := h.mono
  exact ⟨ys,after,final,0,.clear,by omega⟩

theorem paid (advance : clock p.input < clock q.input) (empty : key x = [])
    (step : Flow p.tree p.stack q.tree q.stack i) (price : i ≤ minimumFee x + 92) : Issued p x q := by
  rintro xs stack ⟨ok,k,owed,bound⟩
  obtain ⟨ys,after,work⟩ := step xs stack
  rw [cons _ _ _ empty] at bound
  simp only [keys,List.flatMap_cons,empty,List.nil_append] at ok
  have debit := (due_bounds x xs).1
  obtain ⟨final,used⟩ := work ok
  have := owed.high
  exact ⟨ys,after,final,0,.clear,by omega⟩

/-- A non-producer cannot have an outstanding loan on a live
reader. It may therefore use the entire charge for this advance. -/
theorem Start.advanced (h : Start w p q) (advance : clock p.input < clock q.input)
    (empty : key x = []) (none : ¬Due p.input x)
    (step : Flow p.tree p.stack q.tree q.stack i) (price : i ≤ minimumFee x + 380) :
    Issued p x q := by
  rintro xs stack ⟨ok,k,owed,bound⟩
  obtain ⟨ys,after,work⟩ := step xs stack
  rw [cons _ _ _ empty,owed.zero h.live none] at bound
  simp only [keys,List.flatMap_cons,empty,List.nil_append] at ok
  have debit := (due_bounds x xs).1
  obtain ⟨final,used⟩ := work ok
  exact ⟨ys,after,final,0,.clear,by omega⟩

end RustM4.ParserRoom.Meter
