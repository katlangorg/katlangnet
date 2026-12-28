import Proofs.M4.RoleVisit
import Proofs.M4.Weave
import Proofs.M4.ChildOrder

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature RustM2

variable {g : graph.Graph} {refs : References} {m : Inputs} {xs : List Read} {ts : Jobs}
variable {s : signature.Selection} {clock : budget.Meter} {o : Vec graph.Node} {w : walk.Pending Step}

theorem successor {i j : Usize} (eq : j.val = i.val + 1) :
    core.num.Usize.saturating_add i 1#usize = j := by
  apply UScalar.eq_of_val_eq
  have le : j.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt j.hBounds
  exact (RustM3.Layout.inc_val i (by omega)).trans eq.symm

set_option maxHeartbeats 2000000 in
theorem steps (path : Path g refs m ts xs) (stack : Stack w ts)
    (a : Answers s g refs m) (funds : Funded m s.gates clock)
    (size : g.nodes.val.length ≤ s.system.uses.val.length)
    (room : o.val.length + xs.length ≤ Usize.max) :
    ∃ t v u after, roles.Selection.walk_loop w s g refs.scopes refs.facts refs.map o clock =
        .ok ({s with system := t, gates := u},v,after) ∧
      Weave g refs m s.system xs t ∧ v.val = o.val ++ xs.map Prod.fst ∧ Funded m u after := by
  induction path generalizing w s o clock with
  | done =>
    exact ⟨s.system,o,s.gates,clock,by rw [roles.Selection.walk_loop,stack.nil,bind_ok];rfl,
      .nil,by simp,funds⟩
  | @visit n mode ts xs e ready read links space _ ih =>
    obtain ⟨p,hp,sp⟩ := stack.pop
    obtain ⟨order,record,eq⟩ := RustM2.push o n (by simp at room; omega)
    have here := List.getElem?_eq_getElem (ready.node.trans_le size)
    obtain ⟨q,gates,c,hq,sq,remain⟩ := visit a ready read links here sp space mode funds
    let atN := put s.system n (placed g refs m n e.term mode (s.system.uses.val[n.val]'(ready.node.trans_le size)))
    have update := a.reset atN.uses gates
    obtain ⟨t,v,u,after,run,ok,out,paid⟩ := ih sq update remain
      (by simpa [atN,scanning,put,RustM3.write_val] using size)
      (o := order) (by simp [eq];simp at room;omega)
    refine ⟨t,v,u,after,?_,.step ready read (putSpec refs g m e.term mode here) ok,
      by simp [out,eq],paid⟩
    rw [roles.Selection.walk_loop,hp,bind_ok]
    simpa [record,hq,atN,scanning,put] using run
  | @lastChild n i ts xs cs e read edges endAt _ ih =>
    obtain ⟨p,hp,sp⟩ := stack.pop
    obtain ⟨opt,h,eq⟩ := Ownership.child_order edges i
    rw [endAt,Option.map_eq_none_iff] at eq
    subst opt
    rw [roles.Selection.walk_loop,hp,bind_ok]
    simpa [h,(Admit.expr_iff g _ _).mpr read] using ih sp a funds size room
  | @child j n i ts xs cs addr e read edges atI step space _ ih =>
    obtain ⟨p,hp,sp⟩ := stack.pop
    obtain ⟨opt,h,eq⟩ := Ownership.child_order edges i
    rw [atI] at eq
    obtain ⟨⟨x,position⟩,rfl,rfl⟩ := Option.map_eq_some_iff.mp eq
    have target : (Ownership.address (x,position)).1 = x := by cases position <;> rfl
    obtain ⟨q,hq,sq⟩ := sp.push (.Children n j) (by omega)
    obtain ⟨r,hr,sr⟩ := sq.push (.Visit x .Value) (by simp;omega)
    rw [target] at ih
    rw [roles.Selection.walk_loop,hp,bind_ok]
    simpa [h,(Admit.expr_iff g _ _).mpr read,lift,successor step,hq,hr] using ih sr a funds size room
  | @lastArg r i arg ts xs v rows endAt _ ih =>
    obtain ⟨p,hp,sp⟩ := stack.pop
    rw [roles.Selection.walk_loop,hp,bind_ok]
    simpa [graph.Graph.bundle_items,fetch,rows,endAt] using ih sp a funds size room
  | @arg j k r i arg ts xs v n e rows atI step index here ready space _ ih =>
    obtain ⟨p,hp,sp⟩ := stack.pop
    obtain ⟨q,hq,sq⟩ := sp.push (.Slot r j (nextSlot g refs m arg n e.term k)) (by omega)
    obtain ⟨z,hz,sz⟩ := sq.push (.Visit n (argument arg.kind arg.index.val arg.known arg.guard))
      (by simp;omega)
    obtain ⟨_,pos,role⟩ := code arg.kind arg.index arg.known arg.guard
    let mode := argument arg.kind arg.index.val arg.known arg.guard
    have known : ∃ t c, (if arg.known then do
          let (b,t,c) ← roles.Selection.breaks_positions s g refs n mode clock
          .ok (t,c,decide (¬b = true))
        else .ok (s,clock,false) : Result _) =
          .ok ({s with gates := t},c,arg.known && !spreads g refs m n e.term mode) ∧
          Funded m t c := by
      cases arg.known
      · exact ⟨s.gates,clock,rfl,funds⟩
      obtain ⟨t,c,observed,remains⟩ := a.positions ready here mode funds
      exact ⟨t,c,by simp [observed],remains⟩
    obtain ⟨t,c,predict,remaining⟩ := known
    rw [roles.Selection.walk_loop,hp,bind_ok]
    unfold mode at predict
    unfold nextSlot at hq
    have continueAt := ih sz (a.reset s.system.uses t) remaining size room
    cases refs
    simp at predict
    simpa [graph.Graph.bundle_items,fetch,rows,atI,pos,role,predict,lift,
      successor step,successor index,roles.arguments,hq,hz,scanning] using continueAt

theorem walk {n : graph.Node} {mode : Role} (path : Path g refs m [.Visit n mode] xs)
    (a : Answers s g refs m) (funds : Funded m s.gates clock)
    (size : g.nodes.val.length ≤ s.system.uses.val.length)
    (room : o.val.length + xs.length ≤ Usize.max) :
    ∃ t v u after, roles.Selection.walk s g refs (n,mode) o clock =
        .ok ({s with system := t, gates := u},v,after) ∧
      Weave g refs m s.system xs t ∧ v.val = o.val ++ xs.map Prod.fst ∧ Funded m u after := by
  obtain ⟨w,start,empty⟩ := Stack.fresh Step
  obtain ⟨p,add,stack⟩ := empty.push (.Visit n mode) (by
    cases path with | visit _ _ _ space _ => simp; omega)
  rw [roles.Selection.walk,start,bind_ok]
  simpa [add] using steps path stack a funds size room

end RustM4.Roles
