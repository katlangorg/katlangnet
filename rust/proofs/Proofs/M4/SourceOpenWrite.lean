import Proofs.M4.SourceOpenTransfer
import Proofs.M4.SourceOpenCursor
import Proofs.M4.SourceBundlePlace
import Proofs.M4.SourceBodyPaths

/-! A target under correction is a temporary root. Once attached to
the scope it is reachable through that body. Only the remaining
suffix of the scratch list stays on the frontier. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery
open SourceFormJobs parser.declarations

variable {p q : Parser} {xs : List Action} {o : opens.OpenList}
    {b : raw.Scope} {a t : raw.Tree} {out : raw.Bundle} {n : raw.Node}

theorem AddedRow.parked_tail (edit : AddedRow a t out n)
    (idle : ∀ x ∈ xs, buffer x ≠ some out) (p : Parser) :
    parked {p with tree := t} xs = parked {p with tree := a} xs := by
  have work : xs.flatMap (held t) = xs.flatMap (held a) :=
    List.flatMap_congr fun x mem => edit.still x (idle x mem)
  have rest (gs) : waiting t gs = waiting a gs := by rw [edit.shape]; rfl
  simp only [parked,saved,work,rest]

private theorem rebuilt_tail (eq : t = {a with nodes := t.nodes}) (p : Parser)
    (xs : List Action) : parked {p with tree := t} xs = parked {p with tree := a} xs := by
  have rest (gs) : waiting t gs = waiting a gs := by rw [eq]; rfl
  have saved' : saved t xs = saved a xs := by
    rw [eq]
    exact saved_of_rows (fun _ => rfl) rfl _
  simp only [parked,saved',rest]

structure OpenOwner (p : Parser) (o : opens.OpenList) (xs : List Action) (b : raw.Scope) :
    Prop where
  other : b.output ≠ b.opens
  free : UnusedOperand p.tree b.opens
  away : ∀ (i : raw.Body) u, i ≠ o.scope.body →
    p.tree.bodies.val[i.val]? = some u → Separate b.opens u
  idle : ∀ x ∈ xs, buffer x ≠ some b.opens
  inside : Job.body o.scope.body ∈ parked p xs

structure OpenBuffers (p : Parser) (o : opens.OpenList) (xs : List Action) : Prop where
  free : UnusedOperand p.tree o.items
  away : ∀ s ∈ p.tree.bodies.val, Separate o.items s
  idle : ∀ x ∈ xs, buffer x ≠ some o.items
  owner : ∀ b, p.tree.bodies.val[o.scope.body.val]? = some b → OpenOwner p o xs b

def outstanding (p : Parser) (o : opens.OpenList) (xs : List Action) (j : Usize)
    (t : raw.Tree) := (rows t o.items).drop j.val ++ parked p xs

structure Transferring (p q : Parser) (o : opens.OpenList) (xs : List Action)
    (b : raw.Scope) (j : Usize) (t : raw.Tree) : Prop where
  bodies : t.bodies = p.tree.bodies
  rest : parked {p with tree := t} xs = parked p xs
  free : UnusedOperand t b.opens
  front : Frontier t (outstanding p o xs j t)
  cover : Journal.Clean (Journal.stamp q.input) → Covers t (outstanding p o xs j t)

theorem transfer_target (storage : OpenBuffers p o xs)
    (read : p.tree.bodies.val[o.scope.body.val]? = some b)
    {j : Usize} {u z : Parser} {x y : raw.Node}
    (prior : Transferring p q o xs b j u.tree)
    (get : raw.Tree.item u.tree o.items j = .ok (some x))
    (correct : opens.Parser.normalize_open u x = .ok (y,z))
    (clean : Journal.Clean (Journal.stamp q.input) → Journal.Clean (Journal.stamp z.input))
    (put : raw.Tree.put z.tree b.opens y = .ok t) :
    Transferring p q o xs b (core.num.Usize.saturating_add j 1#usize) t := by
  let k := core.num.Usize.saturating_add j 1#usize
  let js := outstanding p o xs k u.tree
  have move : outstanding p o xs j u.tree = .row x :: js := by
    unfold outstanding
    rw [target_read get]
    rfl
  have before := prior.front
  rw [move] at before
  obtain ⟨shape,front,carry⟩ := normalized_target before correct
  have free : UnusedOperand z.tree b.opens := by
    intro e mem
    rcases (before.rebuilt correct).2.2 _ mem with old | ⟨r,v,fb,form⟩
    · exact prior.free _ old
    simp [form,operand]
  have edit := added_row put
  have owner := storage.owner _ read
  have bd : z.tree.bodies = p.tree.bodies := by rw [shape]; exact prior.bodies
  have atBody : z.tree.bodies.val[o.scope.body.val]? = some b := by rw [bd]; exact read
  have inside : Job.body o.scope.body ∈ js := List.mem_append_right _ owner.inside
  have rows' : rows t o.items = rows u.tree o.items := by
    have sep := storage.away _ (List.mem_of_getElem? read)
    rw [edit.same _ sep.1.symm,shape]
    rfl
  have same : outstanding p o xs k t = js := by
    simp only [js,outstanding,rows']
  change Transferring _ _ _ _ _ k _
  refine ⟨by rw [edit.shape]; exact bd,
    (edit.parked_tail owner.idle p).trans ((rebuilt_tail shape p xs).trans prior.rest),
    by rw [edit.shape];exact free,?_,?_⟩
  · rw [same]
    refine edit.adopt atBody (.inr ⟨rfl,owner.other⟩) free ?_ front inside
    intro i s ne
    rw [bd]
    exact owner.away i s ne
  rw [same]
  intro good i s hit full
  have old := prior.cover good
  rw [move] at old
  have before' : z.tree.bodies.val[i.val]? = some s := by rw [edit.shape] at hit; exact hit
  obtain ⟨r,mem,path⟩ := carry (clean good) old i s before' full
  rcases List.mem_cons.mp mem with rfl | earlier
  · refine ⟨_,inside,.field (s := b) (by rw [edit.shape];exact atBody) ?_ (edit.carried path)⟩
    rw [source_rows,edit.appends]
    exact List.mem_append_left _ (List.mem_append_right _ (.head _))
  exact ⟨_,earlier,edit.carried path⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
