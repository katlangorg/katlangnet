import Proofs.M4.SourceFrontierTables

/-! A property or clause adopts its only row when that row is a
block. Otherwise the parser creates a body with its own empty open
list. In the first case only the block expression is retired. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery Configured.Absent

variable {a t : raw.Tree} {xs : List Job} {out : raw.Bundle} {i : raw.Body}

theorem Frontier.allocate {braced : Bool}
    (prior : Frontier a (SourceFormJobs.rows a out ++ xs))
    (ok : Indices a) (low : out.val < a.bundles.val.length)
    (call : raw.Tree.body a out braced = .ok (i,t)) : Frontier t (.body i :: xs) := by
  rw [raw.Tree.body] at call
  obtain ⟨⟨k,c⟩,make,call⟩ := returned call
  rw [raw.Tree.bundle] at make
  obtain ⟨v,push,make⟩ := returned make
  cases Result.ok_injective make
  obtain ⟨u,put,call⟩ := returned call
  cases Result.ok_injective call
  let s : raw.Scope := ⟨alloc.vec.Vec.len a.bundles,alloc.vec.Vec.new _,out,braced⟩
  let b := {a with bundles := v,bodies := u}
  have lists : v.val = a.bundles.val ++ [alloc.vec.Vec.new _] := Host.pushedAny push
  have bodies : u.val = a.bodies.val ++ [s] := Host.pushedAny put
  have here : b.bodies.val[a.bodies.val.length]? = some s := by simp [b,bodies]
  have scope : Original b ⟨.body (alloc.vec.Vec.len a.bodies),
      source_rows b s ++ declared b s.declarations.val,0⟩ := .scope here
  have opens : SourceFormJobs.rows b s.opens = [] := by
    simp [SourceFormJobs.rows,b,s,lists]
  have more : a.bundles.val <+: b.bundles.val := ⟨_,lists.symm⟩
  refine pack ?_ scope ?_
    (Original.extensions ok rfl more (List.prefix_refl _) ⟨_,bodies.symm⟩)
  · change Frontier a ((source_rows b s ++ declared b s.declarations.val) ++ xs)
    have closed : declared b s.declarations.val = [] := rfl
    rw [source_rows,opens,List.nil_append,closed,List.append_nil]
    change Frontier a (SourceFormJobs.rows b out ++ xs)
    rwa [stored_rows more low]
  intro p valid head
  cases valid with
  | row => cases head
  | scope get =>
    cases head
    simp at get

theorem Frontier.output_body {p q : parser.Parser}
    (prior : Frontier p.tree (SourceFormJobs.rows p.tree out ++ xs))
    (ok : Indices p.tree) (call : parser.declarations.Parser.output_body p out = .ok (i,q)) :
    Frontier q.tree (.body i :: xs) := by
  rw [parser.declarations.Parser.output_body] at call
  obtain ⟨o,check,call⟩ := returned call
  have low : out.val < p.tree.bundles.val.length := by
    rw [raw.Tree.only] at check
    obtain ⟨_,read,_⟩ := returned check
    exact (ParserRoom.Extent.size read).1
  cases o
  case' some n =>
    obtain ⟨e,get,call⟩ := returned call
    cases form : e.form <;> rw [form] at call
    case Block =>
      cases Result.ok_injective call
      obtain ⟨_,read,equal⟩ := RustM3.Projection.single check
      simp only [SourceFormJobs.rows,read,Option.map_some,Option.getD_some,equal,
        List.map_cons,List.map_nil,List.singleton_append] at prior
      have opened := prior.release (.row (RustM3.Projection.node get))
      simpa only [form,SourceFormJobs.uses,List.singleton_append] using opened
  all_goals
    obtain ⟨⟨_,_⟩,create,call⟩ := returned call
    cases Result.ok_injective call
    exact prior.allocate ok low create

end RustM4.SourceAdmission.SourceBranches.Expansion
