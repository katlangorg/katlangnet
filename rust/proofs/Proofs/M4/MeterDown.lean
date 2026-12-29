import Proofs.M4.MeterRamp
import Proofs.M4.UseOpenRead

/-! A path records the actual receivers read before normalization.
Reading a Grace marker can expose a node of no greater depth. -/

namespace RustM4.ParserRoom.Meter

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Journal (OnTape Tracked stamp)

variable {r v y : reader.Reader} {p q : Parser} {w : Driver.SourceFile}
  {a b c : raw.Tree} {s u : parser.Stack} {xs ys : List Action}
  {x : Action} {i j k : Nat} {n : raw.Node} {out : raw.Bundle}

open declarations
open Uses.Open (notice)

theorem ungrace {m} (call : opens.Parser.ungrace p n = .ok (m,q)) :
    q.tree = p.tree ∧ q.stack = p.stack ∧
      (∀ k, Ranked p.tree → Under p.tree n k → Under p.tree m k) := by
  rw [opens.Parser.ungrace] at call
  obtain ⟨e,get,call⟩ := returned call
  cases h : e.form <;> rw [h] at call
  case Grace =>
    obtain ⟨_,error,call⟩ := returned call
    cases Result.ok_injective call
    refine ⟨(notice error).1,(notice error).2,?_⟩
    intro k ok prior
    have read := ok.read get
    rw [h] at read
    obtain ⟨v,hit,bound⟩ := read
    exact ⟨v,hit,bound.trans (prior.upper get)⟩
  all_goals cases Result.ok_injective call;exact ⟨rfl,rfl,fun _ _ h => h⟩

private abbrev Parts := reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
  Declarations × parser.Stack × Option raw.Node × alloc.vec.Vec raw.Node × raw.Node

private abbrev Walk (p : Parser) (path : alloc.vec.Vec raw.Node) (n : raw.Node) (m : Result Parts) :=
  Returns (fun out => Ranked p.tree → (∃ k, Ramp p.tree path.val.reverse k ∧ Under p.tree n k) →
    out.2.1 = p.tree ∧ out.2.2.2.2.1 = p.stack ∧
      ∃ k, Ramp p.tree out.2.2.2.2.2.2.1.val.reverse k ∧ Under p.tree out.2.2.2.2.2.2.2 k) m

private theorem traced : ∀ (p : Parser) path n,
    Walk p path n (opens.Parser.normalize_open_loop0 p path n) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path n, Walk p path n (loop p path n))
  · frame_admissible
  intro loop ih p path n out run ok prior
  dsimp only at run
  obtain ⟨e,get,run⟩ := returned run
  cases h : e.form <;> rw [h] at run
  case Dot =>
    obtain ⟨v,prepare,run⟩ := returned run
    obtain ⟨l,add,run⟩ := returned run
    have same : v.tree = p.tree ∧ v.stack = p.stack := by
      split at prepare
      · exact notice prepare
      cases Result.ok_injective prepare
      exact ⟨rfl,rfl⟩
    obtain ⟨d,ramp,high⟩ := prior
    have edge := ok.read get
    rw [h] at edge
    obtain ⟨cap,child,read,low⟩ := edge
    have next := ih v l _ out run
    rw [same.1,same.2,Host.pushedAny add,List.reverse_append] at next
    exact next ok ⟨_,.link ramp (Blocks.read_node get) low cap (high.upper get),child,read,le_rfl⟩
  all_goals cases Result.ok_injective run;exact ⟨rfl,rfl,prior⟩

theorem down {out : Parts} (run : opens.Parser.normalize_open_loop0 p
    (alloc.vec.Vec.new raw.Node) n = .ok out) (ok : Ranked p.tree) :
    out.2.1 = p.tree ∧ out.2.2.2.2.1 = p.stack ∧
      ∃ k, Ramp p.tree out.2.2.2.2.2.2.1.val.reverse k ∧ Under p.tree out.2.2.2.2.2.2.2 k := by
  apply traced _ _ _ _ run ok
  rw [opens.Parser.normalize_open_loop0] at run
  obtain ⟨_,get,_⟩ := returned run
  exact ⟨_,.start,first get⟩

end RustM4.ParserRoom.Meter
