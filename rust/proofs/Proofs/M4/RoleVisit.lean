import Relations.M4.RolePaths
import Proofs.M4.UseStore
import Proofs.M4.Stack

namespace RustM4.Roles

open Aeneas.Std katlang_kernel «structure» signature

variable {s : signature.Selection} {g : graph.Graph} {n : graph.Node} {refs : References}
variable {u : Use} {m : Inputs} {e : graph.Expression}
variable {w : walk.Pending Step} {ts : Jobs} {clock : budget.Meter}

/-- A callable slot inspects no supply. This includes a callee that
requires arguments in a caller with a closed parameter list. -/
private theorem before_visit (a : Answers s g refs m) (p : Present g refs n)
    (mode : Role) (b : Bool) (funds : Funded m s.gates clock) :
    ∃ t : Gates, ∃ c : budget.Meter, (if b then do
        let callable ← match mode with
          | .Callable => Result.ok true
          | .Value => .ok false
          | .Guarded _ => .ok false
        let (s₁,m₁,miss) ← if callable then Result.ok (s,clock,false) else do
          let (miss,s₂,m₂) ← roles.Selection.blocks s g refs n clock
          .ok (s₂,m₂,miss)
        .ok (s₁,mode,m₁,miss)
      else .ok (s,mode,clock,false) : Result (signature.Selection × Role × budget.Meter × Bool)) =
        .ok ({s with gates := t},mode,c,b && usesValue mode && m.missing n) ∧
        Funded m t c := by
  cases b
  · exact ⟨s.gates,clock,rfl,funds⟩
  obtain ⟨t,c,run,ok⟩ := a.blocked p funds
  cases mode with
  | Callable => exact ⟨s.gates,clock,by simp [usesValue],funds⟩
  | _ => exact ⟨t,c,by simp [usesValue,run],ok⟩

set_option maxHeartbeats 2600000 in
theorem visit (a : Answers s g refs m) (ready : Present g refs n)
    (read : g.nodes.val[n.val]? = some e) (links : Connected g refs e.term)
    (here : s.system.uses.val[n.val]? = some u) (stack : Stack w ts)
    (room : ts.length + 3 ≤ Usize.max) (mode : Role) (funds : Funded m s.gates clock) :
    ∃ z t c, roles.Selection.visit s g refs n mode w clock =
      .ok ({s with system := put s.system n (placed g refs m n e.term mode u), gates := t},z,c) ∧
      Stack z (spawn g refs m n mode e.term ++ ts) ∧ Funded m t c := by
  have get := (Admit.expr_iff g _ _).mpr read
  obtain ⟨t,c,miss,remaining⟩ := before_visit a ready mode (bare e.term) funds
  have mark := a.marked ready
  have first := putAt here
  have next (v : Use) : signature.System.at {s.system with uses := (put s.system n v).uses} n =
      .ok (v,put s.system n) := putAgain here v
  obtain ⟨k,add,more⟩ := Stack.push stack (.Children n 0#usize) (by omega)
  rw [roles.Selection.visit.eq_def,get,bind_ok,form,bind_ok]
  conv =>
    enter [1,z,1,t',1,c',1,1,1]
    tactic =>
      refine Eq.trans (b := Result.ok ({s with gates := t},mode,c,
        bare e.term && usesValue mode && m.missing n)) ?_ rfl
      cases width : bare e.term <;> cases mode <;>
        simp only [width,↓reduceIte,Bool.false_eq_true,bind_ok,uncurry_apply_pair] at miss ⊢ <;> exact miss
  rw [bind_ok,uncurry_apply_pair]
  simp only [first,mark,bind_ok]
  cases kind : e.term <;> simp only [kind,Connected] at links
  all_goals try solve
    | exact ⟨w,t,c,by simp [bare,callable ready,placed],stack,remaining⟩
    | exact ⟨k,t,c,by simp [bare,placed,add],more,remaining⟩
  case Grace r _ _ =>
    obtain ⟨z,p,h⟩ := Stack.push stack (.Visit r mode) (by omega)
    exact ⟨z,t,c,by simp [bare,placed,p],h,remaining⟩
  case Call r xs =>
    obtain ⟨p,hp,sp⟩ := Stack.push stack (.Slot xs 0#usize (args g refs r)) (by omega)
    obtain ⟨z,hz,sz⟩ := Stack.push sp (.Visit r .Callable) (by simp; omega)
    refine ⟨z,t,c,?_,sz,remaining⟩
    simp [args] at hp
    simp [bare,placed,callable links,slot links.body,roles.arguments,hp,hz]
  case Dot r nm site xs f =>
    have val := List.getElem?_eq_getElem links.1.node
    have rule (v : Use) := dot_roles (a.reset (put s.system n v).uses t) remaining
      ready links.1 links.2.1 links.2.2 val
    let choice := edge g refs m n r f xs (g.nodes.val[r.val]'(links.1.node)).term
    let v := {u with
      role := mode, marker := m.marker n,
      callee := if bare e.term then callee g refs n else u.callee,
      blocked := bare e.term && usesValue mode && m.missing n}
    obtain ⟨t',c',decided,after⟩ := rule v
    change roles.Selection.edge {s with system := put s.system n v, gates := t}
      g refs n r (f,xs) c = .ok (choice,_,_) at decided
    unfold v at decided
    rw [kind] at decided
    cases xs with
    | none =>
      obtain ⟨p,hp,sp⟩ := Stack.push stack (.Visit f .Callable) (by omega)
      obtain ⟨z,hz,sz⟩ := Stack.push sp (.Visit r choice.receiver) (by simp; omega)
      refine ⟨z,t',c',?_,?_,after⟩
      · unfold choice at hz decided
        simp only [bare,↓reduceIte,Bool.true_and] at decided
        simp [bare,placed,callable ready,decided,next,hp,hz,val]
      · simpa [spawn,val,rest] using sz
    | some xs =>
      obtain ⟨q,hq,sq⟩ := Stack.push stack (.Slot xs 0#usize choice.args) (by omega)
      obtain ⟨p,hp,sp⟩ := Stack.push sq (.Visit f .Callable) (by simp; omega)
      obtain ⟨z,hz,sz⟩ := Stack.push sp (.Visit r choice.receiver) (by simp; omega)
      refine ⟨z,t',c',?_,?_,after⟩
      · unfold choice at hz hq decided
        simp only [bare,Bool.false_eq_true,↓reduceIte,Bool.false_and] at decided
        simp [bare,placed,decided,next,hq,hp,hz,val]
      · simpa [spawn,val,rest] using sz

end RustM4.Roles
