import Proofs.M4.PatternDepth
import Proofs.M4.Stack

/-! Any finite expansion, including a shared one, can be
traversed completely. No assumption is made about success of a cursor
operation, the order in which the visitor returns heads, or cursor fuel. -/

namespace RustM4.Patterns

open Aeneas.Std katlang_kernel RustM2

abbrev Work := walk.Pending Frame

inductive Agenda (g : graph.Graph) : List Frame → List graph.Pattern → Prop where
  | done : Agenda g [] []
  | next {id : graph.Patterns} {i : Usize} {v : Vec graph.Pattern} {xs seen more rest} :
    g.patterns.val[id.val]? = some v → v.val.drop i.val = xs →
    Expansion g xs seen → Agenda g more rest →
    Agenda g ((id,i)::more) (seen ++ rest)

def Ready (g : graph.Graph) (c : walk.PatternWalk) (ps : List graph.Pattern) : Prop :=
  ∃ fs, Stack c.work fs ∧ Agenda g fs ps ∧ Column g fs

variable {g : graph.Graph} {fs : List Frame} {ps : List graph.Pattern}

theorem start {id : graph.Patterns} {v : Vec graph.Pattern}
    (read : g.patterns.val[id.val]? = some v)
    (expanded : Expansion g v.val ps) :
    ∃ c, walk.PatternWalk.start id = .ok c ∧ Ready g c ps := by
  obtain ⟨s,get,st⟩ := Stack.fresh Frame
  obtain ⟨u,put,stack⟩ := Stack.push st (id,0#usize) (by have := RustM2.room; simp; omega)
  have a : Agenda g [(id,0#usize)] (ps ++ []) :=
    .next read (by simp) expanded .done
  exact ⟨⟨u⟩,by simp [walk.PatternWalk.start,get,put],_,stack,by simpa using a,
    .next (n := ps.length) ⟨_,_,read,expanded,rfl⟩ (by simp) .empty⟩

private theorem items {id : graph.Patterns} {v : Vec graph.Pattern}
    (read : g.patterns.val[id.val]? = some v) :
    graph.Graph.items g id = .ok (alloc.vec.Vec.deref v) := by
  have d : (alloc.vec.Vec.deref g.patterns).val = g.patterns.val := Slice.from_val _ _
  simp [graph.Graph.items,fetch,d,read]

private theorem located {c : walk.PatternWalk} (todo : Agenda g fs ps)
    (s : Stack c.work fs) (depth : Column g fs) :
    ∃ x w, walk.PatternWalk.located_loop c g = .ok (x,w) ∧
      x.map (·.2.2) = ps.head? ∧ Ready g ⟨w⟩ ps.tail := by
  induction todo generalizing c with
  | done =>
    rw [walk.PatternWalk.located_loop,Stack.nil s,bind_ok]
    exact ⟨none,c.work,rfl,rfl,[],s,.done,.empty⟩
  | @next id i v xs seen more rest read remain expanded todo ih =>
    obtain ⟨u,pop,prev⟩ := Stack.pop s
    rw [walk.PatternWalk.located_loop,pop,bind_ok]
    simp [items read,fetch]
    cases expanded with
    | empty =>
      have endAt := List.drop_eq_nil_iff.mp remain
      rw [List.getElem?_eq_none endAt]
      cases depth with
      | next _ _ deeper => exact ih (c := ⟨u⟩) prev deeper
    | @node p siblings children below later kid tree suffix =>
      have lt : i.val < v.val.length := by
        by_contra! h
        rw [List.drop_eq_nil_of_le h] at remain
        contradiction
      have suffixAt := remain
      rw [List.drop_eq_getElem_cons lt] at remain
      obtain ⟨first,after⟩ := List.cons.inj remain
      have atHead : v.val[i.val]? = some p := by simp [lt,first]
      have inc := RustM3.Layout.inc_val i (lt.trans_le v.property)
      have space := depth.fits
      simp only [List.length_cons] at space
      obtain ⟨w,push,st⟩ := Stack.push prev (id,RustM3.Layout.inc i) (by omega)
      have pending : Agenda g ((id,RustM3.Layout.inc i)::more) (later ++ rest) :=
        .next read (by rw [inc,after]) suffix todo
      unfold RustM3.Layout.inc at push
      simp [atHead,lift,push]
      have leaf (h : child p = none) : Ready g ⟨w⟩ ((p::(below++later) ++ rest).tail) := by
        simp only [Contents,h] at kid
        change children = [] at kid
        subst children
        cases tree
        exact ⟨_,st,pending,depth.advance _⟩
      have group (nested : graph.Patterns) (h : child p = some nested) :
          ∃ w', walk.Pending.push w (nested,0#usize) = .ok w' ∧
            Ready g ⟨w'⟩ ((p::(below++later) ++ rest).tail) := by
        simp only [Contents,h] at kid
        obtain ⟨list,get,e⟩ := kid
        subst children
        have nestedPath := depth.descend (j := RustM3.Layout.inc i) read suffixAt get h tree suffix
        have bound := nestedPath.fits
        simp only [List.length_cons] at bound
        obtain ⟨w',put,ready⟩ := Stack.push st (nested,0#usize) (by simp;omega)
        have all : Agenda g ((nested,0#usize)::(id,RustM3.Layout.inc i)::more)
            (below ++ (later ++ rest)) :=
          .next get (by simp) tree pending
        exact ⟨w',put,_,ready,by simpa using all,nestedPath⟩
      cases k : p.kind with
      | Sequence nested | List nested | Unpack nested =>
        obtain ⟨w',put,ok⟩ := group nested (by simp [child,k])
        simp [put]
        simpa using ok
      | Bind _ | Number _ | Text _ | Boolean _ =>
        simpa using leaf (by simp [child,k])

theorem advance {c : walk.PatternWalk} (h : Ready g c ps) :
    ∃ d, walk.PatternWalk.next c g = .ok (ps.head?,d) ∧ Ready g d ps.tail := by
  obtain ⟨_,stack,a,column⟩ := h
  obtain ⟨o,w,run,first,tail⟩ := located (c := c) a stack column
  refine ⟨⟨w⟩,?_,tail⟩
  rw [←first]
  cases o with
  | none => simp [walk.PatternWalk.next,walk.PatternWalk.located,run]
  | some r =>
    obtain ⟨_,_,_⟩ := r
    simp [walk.PatternWalk.next,walk.PatternWalk.located,run]

end RustM4.Patterns
