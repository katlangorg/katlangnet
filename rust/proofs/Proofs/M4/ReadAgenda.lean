import Proofs.M4.Patterns
import Proofs.M4.RootSlot

/-! Recover the pending pattern forest from a returning cursor. Each
successful step restores its sibling frame. A group also restores a
child frame, so finishing the walk certifies the entire expansion. -/

namespace RustM4.Patterns

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {fs : List Frame}

private theorem pushed {w u : Work} {p : Frame}
    (st : Stack w fs) (call : walk.Pending.push w p = .ok u) : Stack u (p::fs) := by
  have room : fs.length < Usize.max := by
    by_contra! h
    have size := RustM3.Slots.size st
    have full := w.slots.property
    have noneAt : w.slots.val[w.cursor.val]? = none := List.getElem?_eq_none (by omega)
    have edit := RustM3.update w.slots w.cursor
    simp only [alloc.vec.Vec.deref_mut] at edit
    simp [walk.Pending.push,lift,alloc.vec.Vec.deref_mut,edit,noneAt,
      RustM3.Slots.untouched] at call
    obtain ⟨v,run,_⟩ := returned call
    have size' := v.property
    rw [Access.Root.appended run,List.length_append,List.length_singleton] at size'
    obtain ⟨tail,shape⟩ := RustM3.Slots.data st
    rw [shape,List.length_append,List.length_reverse] at size'
    omega
  obtain ⟨_,put,after⟩ := Stack.push st p room
  cases Result.ok_injective (put.symm.trans call)
  exact after

def Continuation (g : graph.Graph) (fs : List Frame) (o : Option graph.Pattern)
    (w : Work) : Prop :=
  match o with
  | none => Agenda g fs []
  | some p => ∃ more, Stack w more ∧
      ∀ tail, Agenda g more tail → Agenda g fs (p::tail)

private theorem parent {id : graph.Patterns} {i : Usize} {v : Vec graph.Pattern}
    {p : graph.Pattern} {tail : List graph.Pattern}
    (read : g.patterns.val[id.val]? = some v) (atHead : v.val[i.val]? = some p)
    {below children : List graph.Pattern} (kid : Contents g (child p) children)
    (tree : Expansion g children below)
    (rest : Agenda g ((id,RustM3.Layout.inc i)::fs) tail) :
    Agenda g ((id,i)::fs) (p::(below ++ tail)) := by
  cases rest with
  | next get after later more =>
    cases Option.some.inj (read.symm.trans get)
    have lt := (List.getElem?_eq_some_iff.mp atHead).choose
    rw [RustM3.Layout.inc_val i (lt.trans_le v.property)] at after
    have first := (List.getElem?_eq_some_iff.mp atHead).choose_spec
    have drop := List.drop_eq_getElem_cons lt
    rw [first,after] at drop
    simpa using Agenda.next (i := i) read drop (.node kid tree later) more

private theorem rewind {c : walk.PatternWalk} {o w}
    (st : Stack c.work fs) (call : walk.PatternWalk.located_loop c g = .ok (o,w)) :
    Continuation g fs (o.map (·.2.2)) w := by
  induction fs generalizing c with
  | nil =>
    rw [walk.PatternWalk.located_loop,Stack.nil st,bind_ok] at call
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
    exact Agenda.done
  | cons frame fs ih =>
    obtain ⟨id,i⟩ := frame
    obtain ⟨u,pop,prev⟩ := Stack.pop st
    rw [walk.PatternWalk.located_loop,pop,bind_ok] at call
    have d : (alloc.vec.Vec.deref g.patterns).val = g.patterns.val := Slice.from_val _ _
    cases read : g.patterns.val[id.val]? with
    | none => simp [graph.Graph.items,fetch,d,read] at call
    | some v =>
      cases hit : v.val[i.val]? with
      | none =>
        have skip {ys} (a : Agenda g fs ys) : Agenda g ((id,i)::fs) ys := by
          have stop := List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp hit)
          exact Agenda.next read stop .empty a
        simp [graph.Graph.items,fetch,d,read,hit] at call
        have rest := ih (c := ⟨u⟩) prev call
        cases eq : o.map (·.2.2) with
        | none =>
          rw [eq] at rest
          exact skip rest
        | some p =>
          rw [eq] at rest
          obtain ⟨more,next,back⟩ := rest
          exact ⟨more,next,fun tail a => skip (back tail a)⟩
      | some p =>
        obtain ⟨suffix,layout⟩ := RustM3.Slots.data st
        have bound := c.work.slots.property
        rw [layout,List.length_append,List.length_reverse,List.length_cons] at bound
        obtain ⟨z,put,stack⟩ := Stack.push prev (id,RustM3.Layout.inc i) (by omega)
        have leaf (h : child p = none) :
            Continuation g ((id,i)::fs) (some p) z := by
          refine ⟨_,stack,fun _ a => ?_⟩
          exact parent read hit (children := []) (by simp [Contents,h]) .empty a
        have group {j : graph.Patterns} {x}
            (h : child p = some j) (added : walk.Pending.push z (j,0#usize) = .ok x) :
            Continuation g ((id,i)::fs) (some p) x := by
          refine ⟨_,pushed stack added,fun _ a => ?_⟩
          cases a with
          | next src rem tree later =>
            simp at rem
            subst_vars
            exact parent read hit (by simp [Contents,h,src]) tree later
        unfold RustM3.Layout.inc at put
        simp [graph.Graph.items,fetch,d,read,hit,lift,put] at call
        cases kind : p.kind with
        | Sequence j | List j | Unpack j =>
          simp only [kind] at call
          obtain ⟨_,added,call⟩ := returned call
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
          exact group (by simp [child,kind]) added
        | Bind _ | Number _ | Text _ | Boolean _ =>
          simp only [kind] at call
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
          exact leaf (by simp [child,kind])

theorem read_next {c d : walk.PatternWalk} {o}
    (st : Stack c.work fs) (call : walk.PatternWalk.next c g = .ok (o,d)) :
    Continuation g fs o d.work := by
  unfold walk.PatternWalk.next at call
  obtain ⟨⟨x,w⟩,located,call⟩ := returned call
  unfold walk.PatternWalk.located at located
  obtain ⟨⟨y,u⟩,run,located⟩ := returned located
  obtain ⟨same,work⟩ := Prod.mk.inj (Result.ok_injective located)
  subst x w
  have proof := rewind st run
  rcases y with _|⟨_,_,_⟩ <;>
    (obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call); exact proof)

end RustM4.Patterns
