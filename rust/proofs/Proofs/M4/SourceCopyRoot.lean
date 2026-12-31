import Proofs.M4.Index
import Proofs.M4.RootReturns
import Proofs.M4.RootSlot
import Proofs.M4.SlotCount

/-! The first selection of a pending clause copies its text from one root,
and the loader then edits the copied body. That root is reached while the
index is empty, so its copy takes the next free body handle. No later task
removes a body or an index entry. A handle that already has a copy keeps
it, and a module can stay in place. Nothing is assumed about the text, the
stored handles or the space left. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel materialization.copy

namespace SourceCopyRoot

open Access.Root

variable {g h : graph.Graph} {c d : Copies} {i k : graph.Instance}

/-- The index sends `i` to `k`, and `k` is a body of the graph. -/
private structure Located (i k : graph.Instance) (t : scope.Index graph.Instance)
    (g : graph.Graph) : Prop where
  index : Ownership.Aligned t
  entry : Ownership.Entry t i 0#usize k
  inside : k.val < g.bodies.val.length

private theorem Located.body {t n p w} (found : Located i k t g) :
    Copies.body ⟨t,n,p,w⟩ i = .ok k := by
  obtain ⟨o,read,same⟩ := Ownership.indexed found.index i 0#usize
  obtain rfl := (same k).mpr found.entry
  change Aeneas.Std.bind (scope.Index.get t i 0#usize) _ = _
  rw [read,bind_ok]

/-- A missing key enters the key table before its value is stored. That
push returned, so the entries had room too. -/
private theorem spare {t u : scope.Index graph.Instance} {a b x fresh}
    (prior : Ownership.Aligned t) (absent : scope.Index.get t a b = .ok none)
    (call : scope.Index.insert t a b x = .ok (fresh,u)) :
    t.entries.val.length < Usize.max := by
  obtain ⟨key,pack,_,_⟩ := Ownership.pair a b
  obtain ⟨o,read,found⟩ := RustM3.Names.find prior.keys key
  cases o with
  | some id =>
    have inside := (List.getElem?_eq_some_iff.mp found).choose
    rw [scope.Index.get,pack,bind_ok,read,bind_ok] at absent
    have outside := List.getElem?_eq_none_iff.mp (Result.ok_injective absent)
    rw [show (alloc.vec.Vec.deref t.entries).val = t.entries.val from Slice.from_val _ _,
      ← prior.size] at outside
    exact absurd inside (Nat.not_lt.mpr outside)
  | none =>
    rw [scope.Index.insert,pack,bind_ok,catalog.Catalog.intern,read,bind_ok] at call
    obtain ⟨_,inner,_⟩ := returned call
    obtain ⟨v,push,_⟩ := returned inner
    have room := v.property
    rwa [appended push,List.length_append,prior.size] at room

/-- Reaching a body changes nothing if it has a copy. Otherwise the copy
takes the next body handle and becomes the only new entry. -/
private theorem reached {id} (prior : Ownership.Aligned c.bodies)
    (call : Copies.reach c g id = .ok (d,h)) :
    ((∃ y, Ownership.Entry c.bodies id 0#usize y) ∧ d = c ∧ h = g) ∨
      Ownership.Aligned d.bodies ∧ h.bodies.val.length = g.bodies.val.length + 1 ∧
        ∀ a b y, Ownership.Entry d.bodies a b y ↔ Ownership.Entry c.bodies a b y ∨
          (a = id ∧ b = 0#usize ∧ y = alloc.vec.Vec.len g.bodies) := by
  obtain ⟨o,read,same⟩ := Ownership.indexed prior id 0#usize
  unfold Copies.reach at call
  rw [read,bind_ok] at call
  cases o with
  | some y =>
    cases Result.ok_injective call
    exact .inl ⟨⟨y,(same y).mp rfl⟩,rfl,rfl⟩
  | none =>
    obtain ⟨⟨_,_⟩,again,call⟩ := returned call
    obtain ⟨⟨_,_⟩,save,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    unfold graph.Graph.again at again
    obtain ⟨_,_,again⟩ := returned again
    obtain ⟨_,push,again⟩ := returned again
    cases Result.ok_injective again
    obtain ⟨_,_,run,index,missing,grown⟩ :=
      Ownership.insert prior id 0#usize (alloc.vec.Vec.len g.bodies) (spare prior read save)
    cases Result.ok_injective (run.symm.trans save)
    rw [missing.mpr (by rintro ⟨y,entry⟩; cases (same y).mpr entry)] at grown
    exact .inr ⟨index,by simp [appended push],grown.2⟩

private theorem reach {id} (old : Located i k c.bodies g)
    (call : Copies.reach c g id = .ok (d,h)) : Located i k d.bodies h := by
  rcases reached old.index call with ⟨_,rfl,rfl⟩ | ⟨index,size,entries⟩
  · exact old
  · exact ⟨index,(entries _ _ _).mpr (.inl old.entry),by have := old.inside; omega⟩

/-- A module met inside a body is not copied, so nothing changes there. -/
private theorem inner {id} (old : Located i k c.bodies g)
    (call : Copies.inner c g id = .ok (d,h)) : Located i k d.bodies h := by
  unfold Copies.inner at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · exact reach old call
  · cases Result.ok_injective call
    exact old

private theorem scheduled (items : Slice graph.Node) :
    ∀ c j, Returns (fun d : Copies => d.bodies = c.bodies) (Copies.rows_loop c items j) := by
  apply Copies.rows_loop.fixpoint_induct items
    (motive := fun loop => ∀ c j, Returns (fun d : Copies => d.bodies = c.bodies) (loop c j))
  · frame_admissible
  · intro loop ih c j d call
    dsimp only at call
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨o,_,call⟩ := returned call
      cases o with
      | none => exact ih _ _ _ call
      | some n =>
        obtain ⟨w,_,call⟩ := returned call
        exact ih {c with work := w} _ _ call
    · cases Result.ok_injective call
      rfl

private theorem rows {r} (call : Copies.rows c g r = .ok d) : d.bodies = c.bodies := by
  unfold Copies.rows at call
  obtain ⟨_,_,call⟩ := returned call
  exact scheduled _ _ _ _ call

private theorem contents : ∀ it c g, Returns
    (fun p : Copies × graph.Graph => Located i k c.bodies g → Located i k p.1.bodies p.2)
    (Copies.enter_loop it c g) := by
  apply Copies.enter_loop.fixpoint_induct
    (motive := fun loop => ∀ it c g, Returns (fun p : Copies × graph.Graph =>
      Located i k c.bodies g → Located i k p.1.bodies p.2) (loop it c g))
  · frame_admissible
  · intro loop ih it c g p call old
    obtain ⟨⟨o,_⟩,_,call⟩ := returned call
    cases o with
    | none =>
      cases Result.ok_injective call
      exact old
    | some id =>
      obtain ⟨⟨_,_⟩,step,call⟩ := returned call
      exact ih _ _ _ p call (inner old step)

private theorem enter {text id} (old : Located i k c.bodies g)
    (call : Copies.enter c g text id = .ok (d,h)) : Located i k d.bodies h := by
  unfold Copies.enter at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,output,call⟩ := returned call
  obtain ⟨_,opens,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  refine contents _ _ _ _ call ?_
  rw [rows opens,rows output]
  exact old

/-- Only a block can reach a body here. Other terms just schedule nodes. -/
private theorem visit {n} (old : Located i k c.bodies g)
    (call : Copies.visit c g n = .ok (d,h)) : Located i k d.bodies h := by
  unfold Copies.visit at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact old
  · obtain ⟨w,_,call⟩ := returned call
    obtain ⟨⟨term,_,_⟩,_,call⟩ := returned call
    cases term with
    | Block => exact inner (c := {c with work := w}) old call
    | _ =>
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact old

private theorem bundle {r s} (call : Copies.bundle c g r = .ok (s,h)) : h.bodies = g.bodies := by
  unfold Copies.bundle at call
  split at call
  · cases Result.ok_injective call
    rfl
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    unfold graph.Graph.bundle at call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl

private theorem chain {x y} (call : Copies.chain c g x = .ok (y,h)) : h.bodies = g.bodies := by
  unfold Copies.chain at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  | some links =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl

/-- A copied expression can store new rows and links, but no body. -/
private theorem term {x y} (call : Copies.term c g x = .ok (y,h)) : h.bodies = g.bodies := by
  unfold Copies.term at call
  cases x with
  | Number | Text | Boolean | Empty | Read | Parameter | Hole =>
    cases Result.ok_injective call
    rfl
  | Grace | Block | Spread | Unary =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  | Binary =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    rfl
  | Capture | List =>
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    cases Result.ok_injective call
    exact bundle rows
  | Call | Select =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    cases Result.ok_injective call
    exact bundle rows
  | Comparison =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,links,call⟩ := returned call
    cases Result.ok_injective call
    exact chain links
  | Dot _ _ _ arguments =>
    obtain ⟨⟨_,_⟩,supply,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    cases arguments with
    | none =>
      cases Result.ok_injective supply
      rfl
    | some r =>
      obtain ⟨⟨_,_⟩,rows,supply⟩ := returned supply
      cases Result.ok_injective supply
      exact bundle rows

private theorem leave {n} (old : Located i k c.bodies g)
    (call : Copies.leave c g n = .ok (d,h)) : Located i k d.bodies h := by
  unfold Copies.leave at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,copy,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨old.index,old.entry,by rw [term copy]; exact old.inside⟩

private theorem members {copy} : ∀ it g, Returns
    (fun h : graph.Graph => h.bodies.val.length = g.bodies.val.length)
    (Copies.declarations_loop it c g copy) := by
  apply Copies.declarations_loop.fixpoint_induct c copy
    (motive := fun loop => ∀ it g, Returns
      (fun h : graph.Graph => h.bodies.val.length = g.bodies.val.length) (loop it g))
  · frame_admissible
  · intro loop ih it g h call
    obtain ⟨⟨o,_⟩,_,call⟩ := returned call
    cases o with
    | none =>
      cases Result.ok_injective call
      rfl
    | some m =>
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,declare,call⟩ := returned call
      exact (ih _ _ _ call).trans (Lowering.SlotCount.declaration declare)

/-- The closed body is edited in place, whichever handle it has. -/
private theorem close {text id} (old : Located i k c.bodies g)
    (call : Copies.close c g text id = .ok (d,h)) : Located i k d.bodies h := by
  unfold Copies.close at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,opens,call⟩ := returned call
  obtain ⟨⟨_,_⟩,output,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,declared,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  unfold Copies.declarations at declared
  obtain ⟨_,_,declared⟩ := returned declared
  obtain ⟨_,_,declared⟩ := returned declared
  obtain ⟨_,_,declared⟩ := returned declared
  refine ⟨old.index,old.entry,?_⟩
  rw [Lowering.SlotCount.update_count edit,members _ _ _ declared,bundle output,bundle opens]
  exact old.inside

private theorem tasks (text : Slice materialization.Original) : ∀ g c, Returns
    (fun p => Located i k c.bodies g → Located i k p.2.1 p.1) (Copies.of_loop1 g text c) := by
  apply Copies.of_loop1.fixpoint_induct text
    (motive := fun loop => ∀ g c, Returns
      (fun p => Located i k c.bodies g → Located i k p.2.1 p.1) (loop g c))
  · frame_admissible
  · intro loop ih g c p call old
    obtain ⟨⟨o,w⟩,_,call⟩ := returned call
    cases o with
    | none =>
      cases Result.ok_injective call
      exact old
    | some task =>
      cases task <;> obtain ⟨⟨_,_⟩,step,call⟩ := returned call <;> refine ih _ _ p call ?_
      · exact enter (c := {c with work := w}) old step
      · exact close (c := {c with work := w}) old step
      · exact visit (c := {c with work := w}) old step
      · exact leave (c := {c with work := w}) old step

/-- The first loop reaches a single root once. -/
private theorem root : ∀ it g c, Returns
    (fun p : graph.Graph × Copies => (RustM2.Rest it [] → p = (g,c)) ∧
      (RustM2.Rest it [i] → Copies.reach c g i = .ok (p.2,p.1))) (Copies.of_loop0 it g c) := by
  apply Copies.of_loop0.fixpoint_induct
    (motive := fun loop => ∀ it g c, Returns
      (fun p : graph.Graph × Copies => (RustM2.Rest it [] → p = (g,c)) ∧
        (RustM2.Rest it [i] → Copies.reach c g i = .ok (p.2,p.1))) (loop it g c))
  · frame_admissible
  · intro loop ih it g c p call
    dsimp only at call
    constructor <;> intro rest
    · rw [RustM2.exhausted rest,bind_ok] at call
      exact (Result.ok_injective call).symm
    · obtain ⟨_,next,rest⟩ := RustM2.more rest
      rw [next,bind_ok] at call
      obtain ⟨⟨_,_⟩,step,call⟩ := returned call
      rwa [(ih _ _ _ p call).1 rest]

end SourceCopyRoot

open SourceCopyRoot in
/-- If copying one root returns, its copy sits at the first body handle
past the old graph, and the returned graph contains that handle. The text
and every stored handle are arbitrary, so bodies can be shared or lead
back to the root. -/
theorem source_copy_root {g h : graph.Graph} {text : Slice materialization.Original}
    {i : graph.Instance} {c : Copies}
    (call : Copies.of g text (Array.to_slice (Array.make 1#usize [i])) = .ok (c,h)) :
    Copies.body c i = .ok (alloc.vec.Vec.len g.bodies) ∧
      g.bodies.val.length < h.bodies.val.length := by
  unfold Copies.of at call
  obtain ⟨_,new,call⟩ := returned call
  obtain ⟨_,iter,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,rest,call⟩ := returned call
  cases Result.ok_injective call
  unfold Copies.new at new
  obtain ⟨_,make,new⟩ := returned new
  obtain ⟨_,_,new⟩ := returned new
  obtain ⟨_,_,new⟩ := returned new
  cases Result.ok_injective new
  cases Result.ok_injective iter
  obtain ⟨_,blank,index,_,free⟩ := Ownership.empty graph.Instance
  cases Result.ok_injective (blank.symm.trans make)
  have step := (root (i := i) _ _ _ _ first).2 (RustM2.rest_start _)
  rcases reached index step with ⟨⟨y,entry⟩,_⟩ | ⟨index,size,entries⟩
  · cases (free _ _ y).mpr entry
  · have found := tasks text _ _ _ rest
      ⟨index,(entries _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩),by simp [size]⟩
    exact ⟨found.body,by simpa using found.inside⟩

end RustM4.Clauses
