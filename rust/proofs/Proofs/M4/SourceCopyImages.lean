import Proofs.M4.RootReturns
import Proofs.M4.SlotCount

/-! Which handles the two maps of a returned copy pass can answer with.
Both arenas only grow, and each map stores only handles that the pass
appended to its own arena. A handle without an entry stays itself, even
outside the original table. The proof reads one actual return, so roots
may repeat and references may be cyclic or invalid. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel materialization.copy Access.Root

namespace SourceCopyImages

/-- Every stored handle lies in the range from `lo` up to `hi`. -/
private def Within (lo hi : Nat) (t : scope.Index Usize) : Prop :=
  ∀ x ∈ t.entries.val, lo ≤ x.val ∧ x.val < hi

/-- The input `g` has grown to `h`, and the maps for bodies and for
expressions store only appended handles. -/
private structure Held (g h : graph.Graph) (b n : scope.Index Usize) : Prop where
  bodies : g.bodies.val.length ≤ h.bodies.val.length
  nodes : g.nodes.val.length ≤ h.nodes.val.length
  body : Within g.bodies.val.length h.bodies.val.length b
  node : Within g.nodes.val.length h.nodes.val.length n

/-- Contents may change, but neither arena changes its length. -/
private def Sized (g h : graph.Graph) : Prop :=
  h.bodies.val.length = g.bodies.val.length ∧ h.nodes.val.length = g.nodes.val.length

private theorem Within.mono {lo hi top : Nat} {t : scope.Index Usize}
    (h : Within lo hi t) (le : hi ≤ top) : Within lo top t :=
  fun x mem => ⟨(h x mem).1,(h x mem).2.trans_le le⟩

private theorem Within.blank {lo hi : Nat} {t : scope.Index Usize}
    (call : scope.Index.new Usize = .ok t) : Within lo hi t := by
  delta scope.Index.new at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  intro x mem
  simp at mem

private theorem Within.read {lo hi : Nat} {t : scope.Index Usize} {i j x : Usize}
    (h : Within lo hi t) (call : scope.Index.get t i j = .ok (some x)) :
    lo ≤ x.val ∧ x.val < hi := by
  delta scope.Index.get at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call
  | some k =>
    have same : (alloc.vec.Vec.deref t.entries).val = t.entries.val := Slice.from_val _ _
    have hit : (alloc.vec.Vec.deref t.entries).val[k.val]? = some x := Result.ok_injective call
    rw [same] at hit
    exact h x (List.mem_of_getElem? hit)

/-- An insertion appends its value or keeps the entries of a known key. -/
private theorem Within.store {lo hi : Nat} {t u : scope.Index Usize} {i j x : Usize} {b : Bool}
    (h : Within lo hi t) (new : lo ≤ x.val ∧ x.val < hi)
    (call : scope.Index.insert t i j x = .ok (b,u)) : Within lo hi u := by
  delta scope.Index.insert at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨⟨_,fresh⟩,_⟩,_,call⟩ := returned call
  cases fresh with
  | false =>
    cases Result.ok_injective call
    exact h
  | true =>
    obtain ⟨v,push,call⟩ := returned call
    cases Result.ok_injective call
    intro y mem
    change y ∈ v.val at mem
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
    rcases mem with old|rfl
    · exact h y old
    · exact new

private theorem Held.sized {g u h : graph.Graph} {b n : scope.Index Usize}
    (p : Held g u b n) (s : Sized u h) : Held g h b n := by
  obtain ⟨bodies,nodes⟩ := s
  exact ⟨p.bodies.trans_eq bodies.symm,p.nodes.trans_eq nodes.symm,
    p.body.mono bodies.ge,p.node.mono nodes.ge⟩

private theorem reached {g u h : graph.Graph} {c d : Copies} {i : graph.Instance}
    (p : Held g u c.bodies c.nodes) (call : Copies.reach c u i = .ok (d,h)) :
    Held g h d.bodies d.nodes := by
  delta Copies.reach at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | some =>
    cases Result.ok_injective call
    exact p
  | none =>
    obtain ⟨⟨_,_⟩,again,call⟩ := returned call
    obtain ⟨⟨_,_⟩,store,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    delta graph.Graph.again at again
    obtain ⟨_,_,again⟩ := returned again
    obtain ⟨v,push,again⟩ := returned again
    cases Result.ok_injective again
    have size : v.val.length = u.bodies.val.length + 1 := by simp [Host.pushedAny push]
    have grows : u.bodies.val.length ≤ v.val.length := by omega
    have last : u.bodies.val.length < v.val.length := by omega
    exact ⟨p.bodies.trans grows,p.nodes,
      (p.body.mono grows).store (x := alloc.vec.Vec.len u.bodies) ⟨p.bodies,last⟩ store,p.node⟩

private theorem inward {g u h : graph.Graph} {c d : Copies} {i : graph.Instance}
    (p : Held g u c.bodies c.nodes) (call : Copies.inner c u i = .ok (d,h)) :
    Held g h d.bodies d.nodes := by
  delta Copies.inner at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · exact reached p call
  · cases Result.ok_injective call
    exact p

private theorem Sized.trans {g u h : graph.Graph} (a : Sized g u) (b : Sized u h) : Sized g h :=
  ⟨b.1.trans a.1,b.2.trans a.2⟩

private theorem edited {g : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
    {back : graph.Algorithm → graph.Graph} (call : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) : Sized g (back x) := by
  refine ⟨Lowering.SlotCount.update_count call x,?_⟩
  delta graph.Graph.edit at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    rfl

private theorem declared {g h : graph.Graph} {x : graph.Property} {m : graph.Member}
    (call : graph.Graph.declare g x = .ok (m,h)) : Sized g h := by
  delta graph.Graph.declare at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact edited edit _

private theorem listed (c : Copies) (k : graph.Instance) :
    ∀ it g, Returns (Sized g) (Copies.declarations_loop it c g k) := by
  apply Copies.declarations_loop.fixpoint_induct c k
    (motive := fun loop => ∀ it g, Returns (Sized g) (loop it g))
  · frame_admissible
  intro loop ih it g h run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨rfl,rfl⟩
  | some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,store,run⟩ := returned run
    exact (declared store).trans (ih _ _ _ run)

private theorem members {c : Copies} {g h : graph.Graph} {i k : graph.Instance}
    (call : Copies.declarations c g i k = .ok h) : Sized g h := by
  delta Copies.declarations at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact listed c k _ _ _ call

private theorem bundled {c : Copies} {g h : graph.Graph} {r s : graph.Rows}
    (call : Copies.bundle c g r = .ok (s,h)) : Sized g h := by
  delta Copies.bundle at call
  split at call
  · cases Result.ok_injective call
    exact ⟨rfl,rfl⟩
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    delta graph.Graph.bundle at call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩

private theorem chained {c : Copies} {g h : graph.Graph} {r s : graph.Chain}
    (call : Copies.chain c g r = .ok (s,h)) : Sized g h := by
  delta Copies.chain at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩

/-- Copying a term appends rows and links only. -/
private theorem termed {c : Copies} {g h : graph.Graph} {t s : graph.Term}
    (call : Copies.term c g t = .ok (s,h)) : Sized g h := by
  delta Copies.term at call
  cases t with
  | Number | Text | Boolean | Empty | Read | Parameter | Hole =>
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩
  | Grace | Block | Spread | Unary =>
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩
  | Binary =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩
  | Capture | List =>
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    cases Result.ok_injective call
    exact bundled rows
  | Call | Select =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    cases Result.ok_injective call
    exact bundled rows
  | Comparison =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,links,call⟩ := returned call
    cases Result.ok_injective call
    exact chained links
  | Dot _ _ _ arguments =>
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    cases arguments with
    | none =>
      cases Result.ok_injective rows
      exact ⟨rfl,rfl⟩
    | some =>
      obtain ⟨⟨_,_⟩,made,rows⟩ := returned rows
      cases Result.ok_injective rows
      exact bundled made

/-- Filling in a reserved body keeps both maps and both lengths. -/
private theorem closed {c d : Copies} {g h : graph.Graph} {text : Slice materialization.Original}
    {i : graph.Instance} (call : Copies.close c g text i = .ok (d,h)) : d = c ∧ Sized g h := by
  delta Copies.close at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,opens,call⟩ := returned call
  obtain ⟨⟨_,_⟩,output,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,list,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,(((bundled opens).trans (bundled output)).trans (members list)).trans (edited edit _)⟩

/-- Scheduling rows changes only the pending work. -/
private theorem pushes (items : Slice graph.Node) : ∀ c i,
    Returns (fun d : Copies => d.bodies = c.bodies ∧ d.nodes = c.nodes)
      (Copies.rows_loop c items i) := by
  apply Copies.rows_loop.fixpoint_induct items
    (motive := fun loop => ∀ c i,
      Returns (fun d : Copies => d.bodies = c.bodies ∧ d.nodes = c.nodes) (loop c i))
  · frame_admissible
  intro loop ih c i d run
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih _ _ _ run
    | some =>
      obtain ⟨_,_,run⟩ := returned run
      have kept := ih _ _ _ run
      exact kept
  · cases Result.ok_injective run
    exact ⟨rfl,rfl⟩

private theorem scheduled {c d : Copies} {g : graph.Graph} {r : graph.Rows}
    (call : Copies.rows c g r = .ok d) : d.bodies = c.bodies ∧ d.nodes = c.nodes := by
  delta Copies.rows at call
  obtain ⟨_,_,call⟩ := returned call
  exact pushes _ _ _ _ call

private theorem walked (g : graph.Graph) : ∀ it c u, Held g u c.bodies c.nodes →
    Returns (fun r : Copies × graph.Graph => Held g r.2 r.1.bodies r.1.nodes)
      (Copies.enter_loop it c u) := by
  apply Copies.enter_loop.fixpoint_induct
    (motive := fun loop => ∀ it (c : Copies) u, Held g u c.bodies c.nodes →
      Returns (fun r : Copies × graph.Graph => Held g r.2 r.1.bodies r.1.nodes) (loop it c u))
  · frame_admissible
  intro loop ih it c u p r run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact p
  | some =>
    obtain ⟨⟨_,_⟩,step,run⟩ := returned run
    exact ih _ _ _ (inward p step) _ run

private theorem entered {g u h : graph.Graph} {c d : Copies}
    {text : Slice materialization.Original} {i : graph.Instance}
    (p : Held g u c.bodies c.nodes) (call : Copies.enter c u text i = .ok (d,h)) :
    Held g h d.bodies d.nodes := by
  delta Copies.enter at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨a,output,call⟩ := returned call
  obtain ⟨b,opens,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨sameBody,sameNode⟩ := scheduled output
  obtain ⟨keptBody,keptNode⟩ := scheduled opens
  have q : Held g u b.bodies b.nodes := by
    rw [keptBody,keptNode,sameBody,sameNode]
    exact p
  exact walked g _ _ _ q _ call

private theorem visited {g u h : graph.Graph} {c d : Copies} {n : graph.Node}
    (p : Held g u c.bodies c.nodes) (call : Copies.visit c u n = .ok (d,h)) :
    Held g h d.bodies d.nodes := by
  delta Copies.visit at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | some =>
    cases Result.ok_injective call
    exact p
  | none =>
    obtain ⟨w,_,call⟩ := returned call
    obtain ⟨⟨t,_,_⟩,_,call⟩ := returned call
    cases t with
    | Block => exact inward (c := {c with work := w}) p call
    | _ =>
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact p

/-- A finished expression gets the next free position of its arena. -/
private theorem left {g u h : graph.Graph} {c d : Copies} {n : graph.Node}
    (p : Held g u c.bodies c.nodes) (call : Copies.leave c u n = .ok (d,h)) :
    Held g h d.bodies d.nodes := by
  delta Copies.leave at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,v⟩,term,call⟩ := returned call
  obtain ⟨xs,push,call⟩ := returned call
  obtain ⟨⟨_,_⟩,store,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  have q := p.sized (termed term)
  have size : xs.val.length = v.nodes.val.length + 1 := by simp [Host.pushedAny push]
  have grows : v.nodes.val.length ≤ xs.val.length := by omega
  have last : v.nodes.val.length < xs.val.length := by omega
  exact ⟨q.bodies,q.nodes.trans grows,q.body,
    (q.node.mono grows).store (x := alloc.vec.Vec.len v.nodes) ⟨q.nodes,last⟩ store⟩

private theorem rooted (g : graph.Graph) : ∀ it u c, Held g u c.bodies c.nodes →
    Returns (fun r : graph.Graph × Copies => Held g r.1 r.2.bodies r.2.nodes)
      (Copies.of_loop0 it u c) := by
  apply Copies.of_loop0.fixpoint_induct
    (motive := fun loop => ∀ it u (c : Copies), Held g u c.bodies c.nodes →
      Returns (fun r : graph.Graph × Copies => Held g r.1 r.2.bodies r.2.nodes) (loop it u c))
  · frame_admissible
  intro loop ih it u c p r run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact p
  | some =>
    obtain ⟨⟨_,_⟩,step,run⟩ := returned run
    exact ih _ _ _ (reached p step) _ run

private theorem drained (g : graph.Graph) (text : Slice materialization.Original) :
    ∀ u c, Held g u c.bodies c.nodes →
      Returns (fun r => Held g r.1 r.2.1 r.2.2.1) (Copies.of_loop1 u text c) := by
  apply Copies.of_loop1.fixpoint_induct text
    (motive := fun loop => ∀ u (c : Copies), Held g u c.bodies c.nodes →
      Returns (fun r => Held g r.1 r.2.1 r.2.2.1) (loop u c))
  · frame_admissible
  intro loop ih u c p r run
  dsimp only at run
  obtain ⟨⟨o,w⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact p
  | some task =>
    cases task with
    | Body =>
      obtain ⟨⟨_,_⟩,step,run⟩ := returned run
      exact ih _ _ (entered (c := {c with work := w}) p step) _ run
    | Close =>
      obtain ⟨⟨_,_⟩,step,run⟩ := returned run
      obtain ⟨rfl,size⟩ := closed step
      exact ih _ {c with work := w} (p.sized size) _ run
    | Visit =>
      obtain ⟨⟨_,_⟩,step,run⟩ := returned run
      exact ih _ _ (visited (c := {c with work := w}) p step) _ run
    | Leave =>
      obtain ⟨⟨_,_⟩,step,run⟩ := returned run
      exact ih _ _ (left (c := {c with work := w}) p step) _ run

end SourceCopyImages

open SourceCopyImages

/-- For every returned copy pass, both arenas keep at least their input
length. Each of the two queries that renewal uses answers with the handle
it was given or with one from the appended range of the same arena. -/
theorem source_copy_images {g h : graph.Graph} {text : Slice materialization.Original}
    {roots : Slice graph.Instance} {c : Copies}
    (call : Copies.of g text roots = .ok (c,h)) :
    g.bodies.val.length ≤ h.bodies.val.length ∧
    g.nodes.val.length ≤ h.nodes.val.length ∧
    (∀ i j, Copies.body c i = .ok j →
      j = i ∨ (g.bodies.val.length ≤ j.val ∧ j.val < h.bodies.val.length)) ∧
    (∀ n m, Copies.node c n = .ok m →
      m = n ∨ (g.nodes.val.length ≤ m.val ∧ m.val < h.nodes.val.length)) := by
  delta Copies.of at call
  obtain ⟨_,fresh,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,seed,call⟩ := returned call
  obtain ⟨⟨_,_,_,_,_⟩,work,call⟩ := returned call
  cases Result.ok_injective call
  delta Copies.new at fresh
  obtain ⟨_,bodies,fresh⟩ := returned fresh
  obtain ⟨_,nodes,fresh⟩ := returned fresh
  obtain ⟨_,_,fresh⟩ := returned fresh
  cases Result.ok_injective fresh
  have p := drained g text _ _
    (rooted g _ _ _ ⟨le_rfl,le_rfl,.blank bodies,.blank nodes⟩ _ seed) _ work
  refine ⟨p.bodies,p.nodes,?_,?_⟩
  · intro i j run
    delta Copies.body at run
    obtain ⟨o,read,run⟩ := returned run
    cases o with
    | none => exact .inl (Result.ok_injective run).symm
    | some =>
      cases Result.ok_injective run
      exact .inr (p.body.read read)
  · intro n m run
    delta Copies.node at run
    obtain ⟨o,read,run⟩ := returned run
    cases o with
    | none => exact .inl (Result.ok_injective run).symm
    | some =>
      cases Result.ok_injective run
      exact .inr (p.node.read read)

end RustM4.Clauses
