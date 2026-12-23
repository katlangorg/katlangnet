import Proofs.Write
import Proofs.Projection

/-! Address allocation and lookup. Growth preserves all earlier
positions. Only a documented replacement changes an existing entry.
These lemmas apply to the generated Vec/slice calls, with explicit
bounds on each changing store. -/

namespace RustM3.Arena

open Aeneas.Std katlang_kernel raw RustM2

variable {α : Type}

def fresh (v : Vec α) := alloc.vec.Vec.len v

def snoc (v : Vec α) (x : α) (room : v.val.length < Usize.max) :=
  alloc.vec.Vec.from (v.val ++ [x]) (by simpa using room)

theorem index (v : Vec α) : (fresh v).val = v.val.length := by simp [fresh]

theorem list (v : Vec α) (x : α) (room : v.val.length < Usize.max) :
    (snoc v x room).val = v.val ++ [x] := by simp [snoc]

theorem append (v : Vec α) (x : α) (room : v.val.length < Usize.max) :
    alloc.vec.Vec.push v x = .ok (snoc v x room) := by
  obtain ⟨w,get,eq⟩ := RustM2.push v x room
  have same := alloc.vec.Vec.ext w (snoc v x room) (eq.trans (list _ _ _).symm)
  exact get.trans (congrArg Result.ok same)

theorem newest (v : Vec α) (x : α) (room : v.val.length < Usize.max) :
    (snoc v x room).val[(fresh v).val]? = some x := by simp [list,index]

theorem earlier {v : Vec α} {y : α} {j : Nat} (old : v.val[j]? = some y)
    (x : α) (room : v.val.length < Usize.max) :
    (snoc v x room).val[j]? = some y := by
  rw [list,List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose,old]

theorem written {v : Vec α} {i : Usize} {x : α} (old : v.val[i.val]? = some x) (y : α) :
    (write v i y).val[i.val]? = some y := by
  simp [write_val,(List.getElem?_eq_some_iff.mp old).choose]

theorem untouched (v : Vec α) (i : Usize) (y : α) (j : Nat) (ne : j ≠ i.val) :
    (write v i y).val[j]? = v.val[j]? := by
  simp [write_val,Ne.symm ne]

variable {t : Tree} {b : Body} {s : Scope} {n : Node} {e : Expr}
  {id : Bundle} {v : Vec Node} {a : Patterns} {ps : Vec Pattern}

theorem expr (h : t.nodes.val[n.val]? = some e) : Tree.expr t n = .ok e := by
  simp [Tree.expr,readAt,h]

theorem scope (h : t.bodies.val[b.val]? = some s) : Tree.scope t b = .ok s := by
  simp [Tree.scope,readAt,h]

theorem pushExpr (t : Tree) (e : Expr) (room : t.nodes.val.length < Usize.max) :
    Tree.push_expr t e = .ok (fresh t.nodes,{t with nodes := snoc t.nodes e room}) := by
  simp [Tree.push_expr,append _ _ room,fresh]

theorem emit (t : Tree) (f : Form) (s : Option source.Span) (c : Usize)
    (room : t.nodes.val.length < Usize.max) :
    Tree.emit t f s c =
      .ok (fresh t.nodes,{t with nodes := snoc t.nodes ⟨f,s,s,c⟩ room}) := by
  exact pushExpr t _ room

theorem bundle (t : Tree) (room : t.bundles.val.length < Usize.max) :
    Tree.bundle t = .ok (fresh t.bundles,
      {t with bundles := snoc t.bundles (alloc.vec.Vec.new Node) room}) := by
  simp [Tree.bundle,append _ _ room,fresh]

theorem parameters (t : Tree) (room : t.patterns.val.length < Usize.max) :
    Tree.parameters t = .ok (fresh t.patterns,
      {t with patterns := snoc t.patterns (alloc.vec.Vec.new Pattern) room}) := by
  simp [Tree.parameters,append _ _ room,fresh]

theorem put (h : t.bundles.val[id.val]? = some v) (x : Node)
    (room : v.val.length < Usize.max) :
    Tree.put t id x = .ok {t with bundles := write t.bundles id (snoc v x room)} := by
  change t.bundles.slice.val[id.val]? = some v at h
  simp [Tree.put,lift,alloc.vec.Vec.deref_mut,core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut,h,append _ _ room,write]

theorem pushPattern (h : t.patterns.val[a.val]? = some ps) (x : Pattern)
    (room : ps.val.length < Usize.max) :
    Tree.push_pattern t a x = .ok {t with patterns := write t.patterns a (snoc ps x room)} := by
  change t.patterns.slice.val[a.val]? = some ps at h
  simp [Tree.push_pattern,lift,alloc.vec.Vec.deref_mut,core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut,h,append _ _ room,write]

theorem declare (h : t.bodies.val[b.val]? = some s) (x : Declaration)
    (room : s.declarations.val.length < Usize.max) :
    Tree.declare t b x = .ok
      {t with bodies := write t.bodies b {s with declarations := snoc s.declarations x room}} := by
  change t.bodies.slice.val[b.val]? = some s at h
  simp [Tree.declare,lift,alloc.vec.Vec.deref_mut,core.slice.Slice.get_mut,
    core.slice.index.Usize.get_mut,h,append _ _ room,write]

def vacant (b : Bundle) (o : Bundle) (block : Bool) : Scope :=
  ⟨o,alloc.vec.Vec.new Declaration,b,block⟩

def addBody (t : Tree) (output : Bundle) (block : Bool)
    (m : t.bodies.val.length < Usize.max) (n : t.bundles.val.length < Usize.max) :=
  {t with
    bodies := snoc t.bodies (vacant output (fresh t.bundles) block) m
    bundles := snoc t.bundles (alloc.vec.Vec.new Node) n}

theorem body (t : Tree) (output : Bundle) (block : Bool)
    (m : t.bodies.val.length < Usize.max) (n : t.bundles.val.length < Usize.max) :
    Tree.body t output block = .ok (fresh t.bodies,addBody t output block m n) := by
  simp [Tree.body,bundle t n,append _ _ m,addBody,vacant,fresh]

end RustM3.Arena
