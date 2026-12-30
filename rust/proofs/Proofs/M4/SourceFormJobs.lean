import Proofs.M4.DiscoverCount

/-! Compare discovery requests before and after lowering an original
expression. Each successful section read relates the whole list,
including repeated operands. -/

namespace RustM4.SourceAdmission
open Aeneas.Std katlang_kernel SourceImage.Discovery

namespace SourceFormJobs

def rows (a : raw.Tree) (b : raw.Bundle) : List Job :=
  ((a.bundles.val[b.val]?.map (·.val)).getD []).map Job.row

def uses (a : raw.Tree) : raw.Form → List Job
  | .Block i => [.body i]
  | .Grace n _ | .Spread n _ | .Unary _ n | .Dot n _ none _ => [.row n]
  | .Binary _ i j => [.row i,.row j]
  | .Capture b | .List b => rows a b
  | .Select n b | .Call n b | .Dot n _ (some b) _ => .row n :: rows a b
  | .Comparison n k =>
      .row n :: ((a.links.val[k.val]?.map (·.val)).getD []).map (fun l => Job.row l.operand)
  | .Number _ | .Text .. | .Boolean _ | .Resolve _ | .Empty | .Load | .Placeholder => []

def placed (r : lower.Region) : Job → Job → Prop
  | .body i, .body j => Lowering.Edge r.bodies i j
  | .row i, .row j => Lowering.Edge r.nodes i j
  | _, _ => False

end SourceFormJobs

namespace SourceFormJobs

private theorem bundle {r : lower.Region} {t : Slice U16} {d : raw.Document} {g : graph.Graph}
    {x : raw.Bundle} {y : graph.Rows} (data : Lowering.Rebased r t d g)
    (edge : Lowering.Edge r.bundles x y) (inside : x.val < d.tree.bundles.val.length) :
    ∃ v, g.rows.val[y.val]? = some v ∧
      List.Forall₂ (placed r) (rows d.tree x) (v.val.map Job.row) := by
  have read := List.getElem?_eq_getElem inside
  obtain ⟨v,get,pairs⟩ := data.rows _ _ read
  rw [←edge] at get
  refine ⟨v,get,?_⟩
  simp only [rows,read,Option.map_some,Option.getD_some]
  exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr pairs)

/-- Argument positions distinguish occurrences during ownership traversal.
Discovery keeps their nodes in that same order. -/
private theorem argumentJobs (xs : List graph.Node) :
    (Ownership.arguments xs).flatMap target = xs.map Job.row := by
  calc
    _ = xs.zipIdx.map (Job.row ∘ Prod.fst) := by
      rw [Ownership.arguments,List.flatMap_map,List.map_eq_flatMap]
      rfl
    _ = _ := by rw [←List.map_map,List.zipIdx_map_fst]

end SourceFormJobs

open SourceFormJobs

/-- A block enters its body directly. A dot's fallback is present in
the ownership read and contributes no discovery request. -/
theorem source_form_jobs {r : lower.Region} {t : Slice U16} {d : raw.Document} {g : graph.Graph}
    {f : raw.Form} {z : graph.Term} (data : Lowering.Rebased r t d g)
    (form : Lowering.Image r t d g.names f z)
    (valid : Configured.Absent.Indexed d.tree f) (n : graph.Node) :
    ∃ es, Ownership.children g z = some es ∧
      List.Forall₂ (SourceFormJobs.placed r) (SourceFormJobs.uses d.tree f)
        (expression n es z).below := by
  cases form with
  | number | string | boolean | empty | resolve | load | placeholder => exact ⟨_,rfl,.nil⟩
  | block edge | grace edge | unary edge | spread edge => exact ⟨_,rfl,.cons edge .nil⟩
  | binary left right => exact ⟨_,rfl,.cons left (.cons right .nil)⟩
  | capture edge | list edge =>
    obtain ⟨_,get,pairs⟩ := bundle data edge valid
    simp only [Ownership.children,get,Option.map_some,Option.some.injEq,exists_eq_left',
      expression,List.flatMap_map]
    rw [List.map_eq_flatMap] at pairs
    exact pairs
  | project head edge =>
    obtain ⟨_,get,pairs⟩ := bundle data edge valid
    simp only [Ownership.children,get,Option.map_some,Option.some.injEq,exists_eq_left',
      expression,List.flatMap_cons,List.flatMap_map]
    rw [List.map_eq_flatMap] at pairs
    exact .cons head pairs
  | call head edge =>
    obtain ⟨_,get,pairs⟩ := bundle data edge valid.2
    simp only [Ownership.children,get,Option.map_some,Option.some.injEq,exists_eq_left',
      expression,List.flatMap_cons,argumentJobs]
    exact .cons head pairs
  | @dot _ _ args _ _ _ lowered _ receiver _ route _ =>
    cases args <;> cases lowered <;> simp only [Lowering.Optional] at route
    · exact ⟨_,rfl,.cons receiver .nil⟩
    obtain ⟨_,get,pairs⟩ := bundle data route valid
    simp only [Ownership.children,get,Option.map_some,Option.some.injEq,exists_eq_left',
      expression,List.flatMap_cons,argumentJobs]
    exact .cons receiver pairs
  | chain head edge =>
    simp only [Configured.Absent.Indexed] at valid
    have read := List.getElem?_eq_getElem valid
    obtain ⟨ls,get,pairs⟩ := data.links _ _ read
    rw [←edge] at get
    simp only [Ownership.children,get,Option.map_some,Option.some.injEq,exists_eq_left',
      uses,read,Option.getD_some,expression,List.flatMap_cons,List.flatMap_map]
    refine .cons head ?_
    change List.Forall₂ (placed r) _ (ls.val.flatMap fun l => [Job.row l.operand])
    rw [←List.map_eq_flatMap]
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (pairs.imp fun _ _ link => link.2))

end RustM4.SourceAdmission
