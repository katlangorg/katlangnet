import Proofs.M4.MeterCredit

/-! The credit for an unseparated item ends as soon as the reader
advances. When the cursor stays fixed, a new leading frame must
justify any additional credit at the very same token. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

theorem Start.borrow (h : Start w p q) (empty : key x = []) (none : ¬Due p.input x)
    (step : Flow p.tree p.stack q.tree q.stack i) (price : i ≤ minimumFee x + 288)
    (front : ∀ ys, Machine.Pending q.stack ys → Credit q.input ys 288) : Issued p x q := by
  rintro xs stack ⟨ok,k,owed,bound⟩
  obtain ⟨ys,after,work⟩ := step xs stack
  rw [cons _ _ _ empty,owed.zero h.live none] at bound
  simp only [keys,List.flatMap_cons,empty,List.nil_append] at ok
  obtain ⟨final,used⟩ := work ok
  have debit := (due_bounds x xs).1
  have := h.mono
  exact ⟨ys,after,final,288,front ys after,by omega⟩

theorem Start.transfer (h : Start w p q) (empty : key x = [])
    (step : Flow p.tree p.stack q.tree q.stack i) (price : i ≤ minimumFee x)
    (front : Due p.input x → ∀ ys, Machine.Pending q.stack ys → Credit q.input ys 288) :
    Issued p x q := by
  by_cases needed : Due p.input x
  · rintro xs stack ⟨ok,k,owed,bound⟩
    obtain ⟨ys,after,work⟩ := step xs stack
    rw [cons _ _ _ empty] at bound
    simp only [keys,List.flatMap_cons,empty,List.nil_append] at ok
    obtain ⟨final,used⟩ := work ok
    have debit := (due_bounds x xs).1
    have := h.mono
    have high := owed.high
    exact ⟨ys,after,final,288,front needed ys after,by omega⟩
  exact h.closed empty needed step price

theorem Start.stop (h : Start w p q) (empty : key x = [])
    (step : Flow p.tree p.stack q.tree q.stack i) (price : i ≤ minimumFee x)
    (stopped : q.input.stopped = true) : Issued p x q :=
  h.transfer empty step price (fun _ _ _ => .stop stopped)

theorem Start.ordinary (h : Start w p q) (same : clock q.input = clock p.input)
    (ok : Ordinary p.input) : Ordinary q.input := by
  obtain ⟨t,current,live,close,free⟩ := ok
  have tape : q.input.tape = p.input.tape := h.track.tape
  have idx := same_index h.track same
  refine ⟨t,?_,live,close,?_⟩
  · rw [reader.Reader.current,tape,idx]
    exact current
  rw [reader.Reader.declares,tape,idx]
  exact free

end RustM4.ParserRoom.Meter
