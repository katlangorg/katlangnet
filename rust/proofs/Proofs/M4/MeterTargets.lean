import Proofs.M4.MeterProducer
import Proofs.M4.MeterPrivate

/-! A target and its continuation keep the same open list alive.
Its reserve follows the list while a quoted or unquoted item is
parsed. Reissuing the target requires another comma. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations

theorem Start.settle (h : Start w p q) (none : ¬Due p.input x)
    (work : ∀ xs, Machine.Pending p.stack xs →
      ∃ ys, Machine.Pending q.stack ys ∧ Balance p.tree (x :: xs) q.tree ys i)
    (price : 700 * clock p.input + i ≤ 700 * clock q.input) :
    Issued p x q := by
  rintro xs stack ⟨ok,k,owed,bound⟩
  obtain ⟨ys,after,step⟩ := work _ stack
  obtain ⟨next,bill⟩ := step ok
  rw [owed.zero h.live none] at bound
  exact ⟨ys,after,next,0,.clear,by omega⟩

theorem target {l} (h : Start w p q) (run : opens.Parser.open_target p l = .ok q) :
    Issued p (.Body (.Target l)) q := by
  rw [opens.Parser.open_target.eq_def] at run
  obtain ⟨m,first,run⟩ := returned run
  have cost : Flow m.tree m.stack q.tree q.stack 32 := by
    obtain ⟨quoted,_,run⟩ := returned run
    cases quoted
    · exact expression run
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    obtain ⟨_,form,run⟩ := returned run
    obtain ⟨⟨_,_⟩,url,run⟩ := returned run
    obtain ⟨⟨args,_⟩,add,run⟩ := returned run
    obtain ⟨_,save,run⟩ := returned run
    obtain ⟨⟨id,b⟩,callee,run⟩ := returned run
    have bill := ((emit url (text_edge form)).trans (single add save)).trans
      (emit callee (fun _ => trivial))
    have last := node (p := { m with input := r, tree := b }) (f := .Call id args) (fun _ => trivial) _ run
    exact ((bill.flow m.stack).trans last).raise (by decide)
  rw [Parser.body] at first
  obtain ⟨_,push,first⟩ := returned first
  cases Result.ok_injective first
  refine h.settle (i := 0) id ?_ (by have := h.mono; omega)
  intro xs stack
  obtain ⟨ys,after,flow⟩ := cost _ (Targets.pushed stack push)
  refine ⟨ys,after,?_⟩
  intro valid
  obtain ⟨next,bill⟩ := flow valid
  refine ⟨next,?_⟩
  change total q.tree ys ≤ total p.tree (.Body (.More l) :: xs) + 32 at bill
  rw [billing _ _ _ l.items.val rfl] at bill ⊢
  simp only [fee] at bill ⊢
  omega

theorem continued {l : opens.OpenList} (h : Start w p q)
    (write : raw.Tree.put p.tree l.items n = .ok a)
    (lt : clock p.input < clock r)
    (call : Parser.body {p with input := r, tree := a} (.Target l) = .ok q) :
    Issued p (.Body (.More l)) q := by
  rw [Parser.body] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  refine h.settle (i := 288) id ?_ (show 700 * clock p.input + 288 ≤ 700 * clock r by omega)
  intro xs stack
  refine ⟨_,Targets.pushed stack push,?_⟩
  change Balance p.tree (.Body (.More l) :: xs) a (.Body (.Target l) :: xs) 288
  refine pay (xs := .Body (.More l) :: xs) (ys := .Body (.Target l) :: xs) (put write _) ?_
  simp only [List.map_cons,List.sum_cons,fee]
  omega

end RustM4.ParserRoom.Meter
