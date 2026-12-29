import Proofs.M4.UsePublish

/-! Only an existing block's wrapper can be discarded. Its child
obligation already covers both of the block's lists. A new body
instead gets the released output bundle and a fresh open list. -/

namespace RustM4.ParserRoom.Uses

open Aeneas.Std katlang_kernel RustM3 parser Blocks

variable {a b c : raw.Tree} {xs ys : List Action} {x : Action}
  {i j : Nat} {n : raw.Node} {out : raw.Bundle} {u v : List Nat}
  {z y w : Space}

def Ready (a : raw.Tree) (xs : List Action) (i : Nat) :=
  Safe ⟨a,xs,[i]⟩ ∧ Free a xs i ∧ Space.body ⟨a,xs,[i]⟩ i

theorem protected_body {s id} (ok : Safe ⟨a,x :: xs,[]⟩)
    (dest : out.val ∈ reserved a x) (onlyRow : raw.Tree.only a out = .ok (some n))
    (get : raw.Tree.expr a n = .ok s) (form : s.form = .Block id) : Ready a xs id.val := by
  obtain ⟨list,hit,mem⟩ := sole onlyRow
  have move := ok.transfer (v := [id.val]) (by
    intro i m
    cases List.mem_singleton.mp m
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨_,dest,List.mem_flatMap.mpr ⟨list,by simp [hit],?_⟩⟩
    exact List.mem_flatMap.mpr ⟨_,mem,by simp [direct,read_node get,form,block]⟩)
  have old := ok.toIntact.read get
  rw [form] at old
  exact ⟨move.safe,ok.sound.adopt dest onlyRow get form,move.body old⟩

theorem new_body {braced id} (ok : Safe ⟨a,x :: xs,[]⟩)
    (dest : out.val ∈ reserved a x)
    (call : raw.Tree.body a out braced = .ok (id,b)) : Ready b xs id.val := by
  have move := ok.pop.safe.scope (v := [id.val]) call (fun _ m => m)
  exact ⟨move.safe,(fresh ok.sound.tail call).2,scope_output call (move.bundle (ok.release dest))⟩

theorem output_body {p q : Parser} {id} (ok : Safe ⟨p.tree,x :: xs,[]⟩)
    (dest : out.val ∈ reserved p.tree x)
    (call : declarations.Parser.output_body p out = .ok (id,q)) :
    Ready q.tree xs id.val ∧ q.stack = p.stack := by
  rw [declarations.Parser.output_body] at call
  obtain ⟨o,onlyRow,call⟩ := returned call
  cases o
  case' some =>
    obtain ⟨e,get,call⟩ := returned call
    cases form : e.form <;> rw [form] at call
    case Block =>
      cases Result.ok_injective call
      exact ⟨protected_body ok dest onlyRow get form,rfl⟩
  all_goals
    obtain ⟨⟨_,_⟩,make,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨new_body ok dest make,rfl⟩

theorem Ready.emit (ok : Ready a xs i) (step : Addition a b [i])
    (nodes : b.nodes = a.nodes) (links : b.links = a.links) : Safe ⟨b,xs,[]⟩ := by
  apply Progress.safe (z := ⟨a,xs,[i]⟩)
  apply ok.1.publish step nodes links (step.accept ok.1.sound ok.2.1)
  intro k mem
  cases List.mem_singleton.mp mem
  exact ok.2.2

end RustM4.ParserRoom.Uses
