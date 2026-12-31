import Proofs.M4.SourceFormJobs
import Proofs.M4.JournalFrame

/-! Follow the requests of a completed call. An ordinary call and a
member keep the supplied list. A spread receiver gets a new list, with
the receiver first and then a copy of the tail. The tail is an earlier
list, so every read during the copy returns an original item. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceFormJobs

namespace SourceCallPaths

open RustM2 RustM3 Access.Root ParserRoom.Journal

variable {a b c : raw.Tree} {p q : parser.Parser} {out src : raw.Bundle} {n : raw.Node}
  {old : List (Vec raw.Node)} {v w : Vec raw.Node}

/-- A write to the last list adds one item at its end. The earlier
lists and the other tables stay the same. -/
private theorem put (call : raw.Tree.put a out n = .ok b)
    (table : a.bundles.val = old ++ [w]) (last : out.val = old.length) :
    ∃ u : Vec raw.Node, u.val = w.val ++ [n] ∧ b.bundles.val = old ++ [u] ∧
      b = {a with bundles := b.bundles} := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (Vec raw.Node)) a.bundles.slice out =
      .ok (a.bundles.val[out.val]?,a.bundles.slice.set_opt out) := RustM3.update _ _
  have hit : a.bundles.val[out.val]? = some w := by simp [table,last]
  simp only [raw.Tree.put,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair,
    hit] at call
  obtain ⟨u,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨u,Host.pushedAny push,?_,rfl⟩
  change (write a.bundles out u).val = _
  simp [write_val,table,last]

/-- The last list receives the items of `v` from position `i` on, and
nothing else changes. -/
private def Copies (old : List (Vec raw.Node)) (v : Vec raw.Node) (i : Nat) (a b : raw.Tree) :=
  ∀ w : Vec raw.Node, a.bundles.val = old ++ [w] →
    ∃ u : Vec raw.Node, u.val = w.val ++ v.val.drop i ∧ b.bundles.val = old ++ [u] ∧
      b = {a with bundles := b.bundles}

/-- Step `i` reads item `i` of the source. The destination is a later
list, so no write changes an item that is still to be read. -/
private theorem copied (count : Usize) (read : old[src.val]? = some v)
    (size : count.val = v.val.length) (last : out.val = old.length) :
    ∀ a i, Returns (Copies old v i.val a) (raw.Tree.extend_loop a out src count i) := by
  apply raw.Tree.extend_loop.fixpoint_induct out src count
    (motive := fun loop => ∀ a i, Returns (Copies old v i.val a) (loop a i))
  · frame_admissible
  intro loop ih a i b run w table
  have low := (List.getElem?_eq_some_iff.mp read).choose
  dsimp only at run
  split at run
  · rename_i step
    have inside : i.val < v.val.length := size ▸ step
    obtain ⟨_,item,run⟩ := returned run
    simp only [raw.Tree.item,fetch,deref_val,bind_ok,table,List.getElem?_append_left low,read,
      List.getElem?_eq_getElem inside] at item
    cases Result.ok_injective item
    obtain ⟨t,add,run⟩ := returned run
    obtain ⟨j,inc,run⟩ := returned run
    have next : j.val = i.val + 1 := by
      cases Result.ok_injective inc
      rw [Structural.saturated]
      exact Nat.min_eq_right (inside.trans_le (by scalar_tac))
    obtain ⟨x,grown,mid,same⟩ := put add table last
    obtain ⟨u,items,final,rest⟩ := ih t j b run x mid
    refine ⟨u,?_,final,?_⟩
    · rw [items,grown,next,List.append_assoc,List.singleton_append,
        ←List.drop_eq_getElem_cons inside]
    rw [rest,same]
  rename_i stop
  cases Result.ok_injective run
  refine ⟨w,?_,table,rfl⟩
  rw [List.drop_eq_nil_of_le (size ▸ Nat.le_of_not_gt stop),List.append_nil]

/-- The size is read before the first write, so the loop copies the
whole source in its order, repeated items included. -/
private theorem extend (call : raw.Tree.extend a out src = .ok b)
    (table : a.bundles.val = old ++ [w]) (last : out.val = old.length)
    (read : old[src.val]? = some v) :
    ∃ u : Vec raw.Node, u.val = w.val ++ v.val ∧ b.bundles.val = old ++ [u] ∧
      b = {a with bundles := b.bundles} := by
  rw [raw.Tree.extend] at call
  obtain ⟨count,size,call⟩ := returned call
  simp only [raw.Tree.size,fetch,deref_val,bind_ok,table,read,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose] at size
  cases Result.ok_injective size
  exact copied _ read (by simp) last a _ b call w table

/-- The new list holds the receiver and then the supplied tail as it
was stored before the call. The bound keeps the tail from being the
new list itself, which would copy the receiver once more. -/
private theorem spread {args : Option raw.Bundle} {t : raw.Tree}
    (make : raw.Tree.bundle a = .ok (out,b)) (add : raw.Tree.put b out n = .ok c)
    (copy : (match args with
      | none => Result.ok c
      | some tail => raw.Tree.extend c out tail) = .ok t)
    (bound : ∀ x, args = some x → x.val < a.bundles.val.length) :
    t = {a with bundles := t.bundles} ∧ a.bundles.val <+: t.bundles.val ∧
      rows t out = Job.row n :: (args.map (rows a)).getD [] := by
  rw [raw.Tree.bundle] at make
  obtain ⟨_,push,make⟩ := returned make
  cases Result.ok_injective make
  obtain ⟨w,one,table,same⟩ := put add (Host.pushedAny push) rfl
  have read : ∀ u : Vec raw.Node, t.bundles.val = a.bundles.val ++ [u] →
      rows t (alloc.vec.Vec.len a.bundles) = u.val.map Job.row := by
    intro u eq
    simp [SourceFormJobs.rows,eq]
  cases args with
  | none =>
    cases Result.ok_injective copy
    refine ⟨same,table ▸ List.prefix_append _ _,?_⟩
    rw [read _ table,one]
    rfl
  | some tail =>
    have stored := List.getElem?_eq_getElem (bound _ rfl)
    obtain ⟨u,items,full,rest⟩ := extend copy table rfl stored
    refine ⟨by rw [rest,same],full ▸ List.prefix_append _ _,?_⟩
    rw [read _ full,items,one]
    simp [SourceFormJobs.rows,stored]

/-- A chain within the limit appends one node and puts it in the
register. A longer chain leaves both alone and stops the reader. -/
private theorem chained {t : raw.Tree} {form left depth pos js}
    (run : parser.expression.Parser.chained {p with tree := t} form left depth pos = .ok q)
    (same : t = {p.tree with bundles := t.bundles})
    (front : p.tree.bundles.val <+: t.bundles.val) (jobs : uses t form = js) :
    q.tree = {p.tree with bundles := q.tree.bundles, nodes := q.tree.nodes} ∧
    p.tree.bundles.val <+: q.tree.bundles.val ∧
    ((q.result = p.result ∧ q.tree.nodes = p.tree.nodes ∧ ¬Clean (stamp q.input)) ∨
      ∃ (n : raw.Node) (e : raw.Expr), q.result = some n ∧ n.val = p.tree.nodes.val.length ∧
        q.tree.nodes.val = p.tree.nodes.val ++ [e] ∧ uses q.tree e.form = js) := by
  have nodes : t.nodes = p.tree.nodes := by rw [same]
  rw [parser.expression.Parser.chained] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,stop,run⟩ := returned run
    rw [reader.Reader.reject_chain] at stop
    obtain ⟨_,_,stop⟩ := returned stop
    cases Result.ok_injective stop
    cases Result.ok_injective run
    refine ⟨by rw [same],front,.inl ⟨rfl,nodes,fun clean => ?_⟩⟩
    exact Bool.noConfusion (show true = false from clean.2)
  obtain ⟨_,_,run⟩ := returned run
  rw [parser.expression.Parser.yield_node] at run
  obtain ⟨⟨_,_⟩,call,run⟩ := returned run
  rw [raw.Tree.emit,raw.Tree.push_expr] at call
  obtain ⟨_,add,call⟩ := returned call
  cases Result.ok_injective call
  cases Result.ok_injective run
  have grown := Host.pushedAny add
  rw [nodes] at grown
  exact ⟨by rw [same],front,.inr ⟨_,_,rfl,congrArg (·.val.length) nodes,grown,jobs⟩⟩

end SourceCallPaths

open SourceCallPaths

/-- A completed call requests its head and then the supplied rows in
their stored order. A member asks for its receiver, never for its
fallback. A spread receiver is the first row behind the callee. When
the chain is too long, the register and the nodes stay as they were
and the reader is stopped, even if the new list was already built.
Every earlier list keeps its place and its items in both cases. -/
theorem source_call_paths {p q : parser.Parser} {s : parser.expression.Supply}
    {args : Option raw.Bundle} {span : source.Span}
    (call : parser.expression.Parser.complete_call p s args span = .ok q)
    (bound : ∀ a, args = some a → a.val < p.tree.bundles.val.length) :
    q.tree = {p.tree with bundles := q.tree.bundles, nodes := q.tree.nodes} ∧
    p.tree.bundles.val <+: q.tree.bundles.val ∧
    ((q.result = p.result ∧ q.tree.nodes = p.tree.nodes ∧
        ¬ParserRoom.Journal.Clean (ParserRoom.Journal.stamp q.input)) ∨
      ∃ (n : raw.Node) (e : raw.Expr), q.result = some n ∧ n.val = p.tree.nodes.val.length ∧
        q.tree.nodes.val = p.tree.nodes.val ++ [e] ∧
        uses q.tree e.form =
          (match s with
           | .Call k => [Job.row k]
           | .Member r _ _ _ => [Job.row r]
           | .SpreadReceiver r k _ => [Job.row k, Job.row r]) ++
             (args.map (rows p.tree)).getD []) := by
  rw [parser.expression.Parser.complete_call.eq_def] at call
  cases s with
  | Call =>
    cases args with
    | none => simp at call
    | some =>
      obtain ⟨_,_,call⟩ := returned call
      exact chained call rfl (List.prefix_refl _) rfl
  | Member =>
    obtain ⟨_,_,call⟩ := returned call
    exact chained (t := p.tree) call rfl (List.prefix_refl _) (by cases args <;> rfl)
  | SpreadReceiver _ k =>
    obtain ⟨_,make,call⟩ := returned call
    obtain ⟨_,add,call⟩ := returned call
    obtain ⟨_,copy,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨same,front,jobs⟩ := spread make add copy bound
    exact chained call same front (congrArg (Job.row k :: ·) jobs)

end RustM4.SourceAdmission
