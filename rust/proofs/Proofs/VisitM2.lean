import Proofs.VisitNode

/-! Every supplied value, inactive or demanded, is inspected by the same preflight. The missing argument also has a bounded path. -/

namespace RustM3.Survey

open Aeneas.Std katlang_kernel parser parser.measure RustM2 Fragment

variable {m : parser.Parser} {w : Work} {xs ys : List (Path × Part)} {r p : Path} {a : Part}
  {t : raw.Tree} {n : raw.Node} {u : source.Span} {b : raw.Bundle}

variable {args : List syntax.Argument} {ts : List Tok} {issue : Option Span}
  {ns : List raw.Node}

theorem atom {arg : Bool} {e : syntax.Expression}
    (item : Expression m.tree arg n e) (small : r.depth.val+3 ≤ 640)
    (space : xs.length < Usize.max) (rest : Visits m xs) :
    Visits m ((r,.Expression n)::xs) := by
  cases item with
  | @literal _ _ v _ h =>
    apply leaf h _ (by omega) rest
    cases v
    · exact .truth _
    exact .empty
  | param h => exact leaf h (.ref _) (by omega) rest
  | call site target empty =>
    apply call site empty (by omega) (by simpa using space)
    apply leaf target (.ref _) _ rest
    rw [descendPath _ _ _ (by simp;omega)]
    simp;omega

theorem argument {arg : syntax.Argument} (item : Fragment.Argument m.tree n arg)
    (small : r.depth.val+4 ≤ 640) (space : xs.length < Usize.max)
    (rest : Visits m xs) : Visits m ((r,.Expression n)::xs) := by
  cases item with
  | one term => exact atom term (by omega) space rest
  | spread term site =>
    apply spread site (by omega) space
    apply atom term _ space rest
    rw [descendPath _ _ _ (by simp;omega)]
    simp;omega

theorem suppliedRows (items : List.Forall₂ (Fragment.Argument m.tree) ns args)
    (small : r.depth.val+4 ≤ 640) (space : xs.length+ns.length ≤ Usize.max)
    (rest : Visits m xs) : Visits m (jobs r ns ++ xs) := by
  induction items with
  | nil => exact rest
  | @cons n arg ns args item _ ih =>
    rw [List.length_cons] at space
    exact argument item small (by simp;omega) (ih (by omega))

theorem supplied {s : Span} (item : Supplied m.tree n s u args issue)
    (small : r.depth.val+6 ≤ 640)
    (space : xs.length+args.length+2 ≤ Usize.max)
    (rest : Visits m xs) : Visits m ((r,.Expression n)::xs) := by
  obtain ⟨target,b,site,id,ns,more,fields,all,err⟩ := item
  have count : ns.length = args.length := all.length_eq
  have last : more.length ≤ 1 := by
    cases issue with
    | none => change more = [] at err; simp [err]
    | some loc => obtain ⟨k,eq,_⟩ := err; simp [eq]
  let p := spanPath r u 2#usize
  have d : p.depth.val+4 ≤ 640 := by
    dsimp only [p]
    rw [descendPath _ _ _ (by simp;omega)]
    simp;omega
  apply call site fields (by omega) (by simp;omega)
  apply leaf id (.ref _) (show p.depth.val+1 ≤ 640 by omega)
  rw [show jobs p (ns++more) = jobs p ns ++ jobs p more by simp [jobs],List.append_assoc]
  apply suppliedRows all d (by simp [jobs];omega)
  cases issue with
  | none => change more = [] at err; rw [err]; exact rest
  | some loc =>
    obtain ⟨k,eq,missing⟩ := err
    rw [eq]
    exact leaf missing .missing (show p.depth.val+1 ≤ 640 by omega) rest

end RustM3.Survey
