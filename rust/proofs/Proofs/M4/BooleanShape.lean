import Proofs.M4.SubmittedBooleans
import Proofs.M4.HostExample

namespace RustM4.Host.BooleanPair

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph

variable {s : host.Submission} {g : graph.Graph} {last : Bool}

theorem Holds.validated (h : Holds s) :
    WellFormed s (.Expression 4#usize) s.arena s.access := by
  refine ⟨h.valid,?_⟩
  simp [Bounds.Valid,Bounds.Starts,Bounds.Declarations,Bounds.Body,Bounds.Term,Bounds.Located,
    h.nodes,h.rows,h.patterns,h.links,h.bodies,h.members,h.access,nodes,bundles,body,Input.payload,
    procedure,unitRow,blocks]

def kids (i : graph.Rows) :=
  [bare (.Rows 0#usize false),bare (.Rows i false),bare (.Patterns 0#usize)]

structure Branches (g : graph.Graph) (last : Bool) : Prop where
  list : Children g last (.Expr 4#usize) [bare (.Rows 3#usize true)]
  rows : Children g last (.Rows 3#usize true) [rowEdge 2#usize,rowEdge 3#usize]
  left : Children g last (.Expr 2#usize) [bare (.Body 0#usize)]
  right : Children g last (.Expr 3#usize) [bare (.Body 1#usize)]
  before : Children g last (.Body 0#usize) (kids 1#usize)
  after : Children g last (.Body 1#usize) (kids 2#usize)
  absent : Children g last (.Rows 0#usize false) []
  first : Children g last (.Rows 1#usize false) [rowEdge 0#usize]
  second : Children g last (.Rows 2#usize false) [rowEdge 1#usize]
  patterns : Children g last (.Patterns 0#usize) []
  yes : Children g last (.Expr 0#usize) []
  no : Children g last (.Expr 1#usize) []

theorem Holds.branches (h : Holds s) (last : Bool) : Branches s.arena last := by
  refine ⟨.expr (e := ⟨.List 3#usize,none,none⟩) (xs := blocks.val.map (Ownership.tagged .Item))
            (by simp [h.nodes,nodes]) (by simp [Ownership.children,h.rows,bundles]),
    .rows (xs := blocks) (by simp [h.rows,bundles]),
    .expr (e := ⟨.Block 0#usize,none,none⟩) (xs := []) (by simp [h.nodes,nodes]) rfl,
    .expr (e := ⟨.Block 1#usize,none,none⟩) (xs := []) (by simp [h.nodes,nodes]) rfl,
    ?_,?_,.rows (xs := alloc.vec.Vec.new _) (by simp [h.rows,bundles]),
    .rows (r := 1#usize) (b := false) (xs := unitRow 0#usize) (by rw [h.rows];rfl),
    .rows (r := 2#usize) (b := false) (xs := unitRow 1#usize) (by rw [h.rows];rfl),
    .patterns (xs := alloc.vec.Vec.new _) (by simp [h.patterns]),
    .expr (e := ⟨.Boolean true,none,none⟩) (xs := []) (by simp [h.nodes,nodes]) rfl,
    .expr (e := ⟨.Boolean false,none,none⟩) (xs := []) (by simp [h.nodes,nodes]) rfl⟩
  · have read : s.arena.bodies.val[(0#usize).val]? = some (body 1#usize) := by simp [h.bodies]
    have room' : (contents (body 1#usize) []).length ≤ Usize.max := by
      have := room
      change 3 ≤ _
      omega
    cases last <;> exact Children.body read .nil room'
  · have read : s.arena.bodies.val[(1#usize).val]? = some (body 2#usize) := by simp [h.bodies]
    have room' : (contents (body 2#usize) []).length ≤ Usize.max := by
      have := room
      change 3 ≤ _
      omega
    cases last <;> exact Children.body read .nil room'

private inductive Height (g : graph.Graph) : Part → Nat → Prop where
  | node {p n es} : Children g false p es → (∀ e ∈ es, Height g e.part n) → Height g p (n+1)

private theorem Height.fits {p n} {d : Diagram} (h : Height g p n)
    (layout : Layout g .Evaluation d) (here : p ∈ d.nodes) :
    ∀ k, 13*n ≤ k → Below d p k := by
  induction h with
  | @node p n es children _ ih =>
    obtain ⟨_,charge⟩ := layout.charges _ here none
    have light : d.weight p ≤ 5 := by
      generalize d.weight p = w at charge ⊢
      cases charge with
      | @expr i e read =>
        cases e.term <;> simp [frames]
        rename_i _ _ _ a _
        cases a <;> simp
      | head =>
        unfold branch
        split <;> try omega
        split <;> omega
      | _ => omega
    rw [Nat.mul_succ]
    refine Example.deeper layout here light ?_
    intro e mem
    have also := layout.closed _ here _ mem
    rw [HostRules.children_same (layout.arcs _ here) children] at mem
    exact ih e mem also

theorem Holds.shallow {d : Diagram} (h : Holds s) (layout : Layout s.arena .Evaluation d)
    (here : .Expr 4#usize ∈ d.nodes) : Below d (.Expr 4#usize) 300 := by
  have x := h.branches false
  have leaf {p n} (read : Children s.arena false p []) : Height s.arena p (n+1) :=
    .node read (by simp)
  have f : Height s.arena (.Rows 1#usize false) 2 := .node x.first (by
    simp only [List.mem_singleton,forall_eq]
    exact leaf x.yes)
  have t : Height s.arena (.Rows 2#usize false) 2 := .node x.second (by
    simp only [List.mem_singleton,forall_eq]
    exact leaf x.no)
  have one : Height s.arena (.Body 0#usize) 3 := .node x.before (by
    simp [kids]
    exact ⟨leaf x.absent,f,leaf x.patterns⟩)
  have two : Height s.arena (.Body 1#usize) 3 := .node x.after (by
    simp [kids]
    exact ⟨leaf x.absent,t,leaf x.patterns⟩)
  have a : Height s.arena (.Expr 2#usize) 4 := .node x.left (by simp;exact one)
  have b : Height s.arena (.Expr 3#usize) 4 := .node x.right (by simp;exact two)
  have both : Height s.arena (.Rows 3#usize true) 5 :=
    .node x.rows (by simp;exact ⟨a,b⟩)
  have root : Height s.arena (.Expr 4#usize) 6 := .node x.list (by simp;exact both)
  exact root.fits layout here 300 (by decide)

/-- The selected boolean has no children, even in a graph that also
contains declarations and a list of blocks. -/
theorem Holds.leaf {d : Diagram} (h : Holds s) (layout : Layout s.arena .Evaluation d)
    (here : .Expr 0#usize ∈ d.nodes) : Below d (.Expr 0#usize) 300 := by
  have leaf : Height s.arena (.Expr 0#usize) 1 :=
    .node (h.branches false).yes (by simp)
  exact leaf.fits layout here 300 (by decide)

end RustM4.Host.BooleanPair
