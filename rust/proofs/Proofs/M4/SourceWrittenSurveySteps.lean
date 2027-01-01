import Proofs.M4.SourceWrittenSurveyAnswers
import Proofs.M4.RoleWalk

/-! Recover the roles used in the visit stack, including the logical
position after each argument and the treatment of a dot receiver. -/

namespace RustM4.Configured.SourceWrittenSurvey.Consumers

open Aeneas.Std katlang_kernel RustM2 Roles signature
open SourceChoosing (Kin)
open SourceAnswering (stack_pushed)
open scoped SourceFinalSurvey

variable {s d : signature.Selection} {g : graph.Graph} {n : graph.Node} {refs : References}
  {m : Inputs} {e : graph.Expression} {w q : walk.Pending Step} {ts : Jobs} {clock u : budget.Meter}

theorem reset (a : Answers s g refs m) (k : Kin s d) : Answers d g refs m := by
  rw [k]
  exact a.reset _ _

set_option maxHeartbeats 1300000 in
private theorem continuation {mode} (a : Answers s g refs m) (ready : Present g refs n)
    (read : g.nodes.val[n.val]? = some e) (links : Connected g refs e.term)
    (stack : Stack w ts) (v : Valid g refs.scopes s.gates)
    (run : roles.Selection.visit s g refs n mode w clock = .ok (d,q,u))
    (clean : u.failure = none) : Stack q (spawn g refs m n mode e.term ++ ts) := by
  unfold roles.Selection.visit at run
  rw [(Admit.expr_iff ..).mpr read,bind_ok,form,bind_ok] at run
  obtain ⟨⟨d1,slot1,m1,blocked⟩,ask,go⟩ := returned run
  have told : d1 = {s with gates := d1.gates} ∧ slot1 = mode ∧
      (m1.failure = none → Valid g refs.scopes d1.gates) := by
    cases b : bare e.term <;> simp only [b,Bool.false_eq_true,↓reduceIte] at ask
    · cases Result.ok_injective ask; exact ⟨rfl,rfl,fun _ => v⟩
    obtain ⟨x,_,ask⟩ := returned ask
    obtain ⟨⟨d2,m2,b2⟩,inner,ask⟩ := returned ask
    cases Result.ok_injective ask
    cases x with
    | true => cases Result.ok_injective inner; exact ⟨rfl,rfl,fun _ => v⟩
    | false =>
      obtain ⟨⟨_,_,_⟩,deep,inner⟩ := returned inner
      cases Result.ok_injective inner
      exact ⟨(survey_step% SourceWrittenSurvey.visit blocks) _ _ _ _ _ _ deep,rfl,
        fun paid => (Gates.blocks _ _ _ _ _ _ deep paid).2 v⟩
  clear run ask
  obtain ⟨same,rfl,valid⟩ := told
  obtain ⟨⟨here,back⟩,at',run⟩ := returned go
  obtain ⟨_,write⟩ := (survey_step% SourceSelecting.visit_sound use_written) n _ at'
  dsimp only at write
  obtain ⟨marker,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  let z := {here with role := slot1, callee := o, marker := marker, blocked := blocked}
  have kin : Kin s {d1 with system := back z} := by
    unfold Kin
    rw [(write z).1,same]
  cases kind : e.term <;> simp only [kind,Connected] at links run
  case Dot receiver _ _ rows fallback =>
    obtain ⟨⟨reply,d2,m2⟩,tell,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨k1,push1,run⟩ := returned run
    obtain ⟨k2,push2,run⟩ := returned run
    obtain ⟨k3,push3,run⟩ := returned run
    cases Result.ok_injective run
    have paid : m1.failure = none := (Gates.edge _ _ _ _ _ _ _ _ tell clean).1
    have val := List.getElem?_eq_getElem links.1.node
    have edgeAt := dot_roles (reset a kin) (valid paid) ready links.1 links.2.1 links.2.2 val tell clean
    cases rows with
    | none =>
      cases Result.ok_injective push1
      simpa [spawn,rest,val,edgeAt] using stack_pushed (stack_pushed stack push2) push3
    | some _ =>
      simpa [spawn,rest,val,edgeAt] using stack_pushed (stack_pushed (stack_pushed stack push1) push2) push3
  case Call function args =>
    simp only [callable links,slot links.body,bind_ok,roles.arguments] at run
    obtain ⟨_,push,run⟩ := returned run
    obtain ⟨_,push2,run⟩ := returned run
    cases Result.ok_injective run
    exact stack_pushed (stack_pushed stack push) push2
  case Grace | Capture | List | Select | Spread | Unary | Binary | Comparison =>
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact stack_pushed stack push
  all_goals
    cases Result.ok_injective run
    exact stack

variable {xs : List Roles.Read} {o z : alloc.vec.Vec graph.Node}

set_option maxHeartbeats 1500000 in
private theorem steps (path : Path g refs m ts xs) (stack : Stack w ts)
    (a : Answers s g refs m) (v : Valid g refs.scopes s.gates)
    (size : s.system.uses.val.length = g.nodes.val.length)
    (run : roles.Selection.walk_loop w s g refs.scopes refs.facts refs.map o clock = .ok (d,z,u))
    (clean : u.failure = none) : Kin s d ∧ Stamps g refs s d xs := by
  induction path generalizing w s o clock with
  | done =>
    rw [roles.Selection.walk_loop.eq_def,stack.nil,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨.refl _,.refl _⟩
  | @visit n mode ts xs e ready read links space _ ih =>
    obtain ⟨p,hp,sp⟩ := stack.pop
    rw [roles.Selection.walk_loop.eq_def,hp,bind_ok] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨d1,p1,m1⟩,call,run⟩ := returned run
    have paid : m1.failure = none := (Gates.walk_loop _ _ _ _ _ _ _ _ _ run clean).1
    have next : Valid g refs.scopes d1.gates := (Gates.visit _ _ _ _ _ _ _ _ call paid).2 v
    have cont := continuation a ready read links sp v call paid
    obtain ⟨kin,⟨x,ok,write⟩,_⟩ := SourceWrittenSurvey.visit read ready sp call g refs m mode
    have one := Stamps.one ok write ready.node size
    obtain ⟨k,marks⟩ := ih cont (reset a kin) next (one.size.trans size) run
    exact ⟨kin.trans k,one.append marks⟩
  | @lastChild n i ts xs cs e read edges endAt _ ih =>
    obtain ⟨p,hp,sp⟩ := stack.pop
    obtain ⟨opt,h,eq⟩ := Ownership.child_order edges i
    rw [endAt,Option.map_eq_none_iff] at eq
    subst opt
    rw [roles.Selection.walk_loop.eq_def,hp,bind_ok] at run
    simp [h,(Admit.expr_iff g _ _).mpr read] at run
    exact ih sp a v size run
  | @child j n i ts xs cs addr e read edges atI step space _ ih =>
    obtain ⟨p,hp,sp⟩ := stack.pop
    obtain ⟨opt,h,eq⟩ := Ownership.child_order edges i
    rw [atI] at eq
    obtain ⟨⟨x,position⟩,rfl,rfl⟩ := Option.map_eq_some_iff.mp eq
    have target : (Ownership.address (x,position)).1 = x := by cases position <;> rfl
    obtain ⟨q,hq,sq⟩ := sp.push (.Children n j) (by omega)
    obtain ⟨r,hr,sr⟩ := sq.push (.Visit x .Value) (by simp;omega)
    rw [target] at ih
    rw [roles.Selection.walk_loop.eq_def,hp,bind_ok] at run
    simp [h,(Admit.expr_iff g _ _).mpr read,lift,successor step,hq,hr] at run
    exact ih sr a v size run
  | @lastArg r i arg ts xs vec rows endAt _ ih =>
    obtain ⟨p,hp,sp⟩ := stack.pop
    rw [roles.Selection.walk_loop.eq_def,hp,bind_ok] at run
    simp [graph.Graph.bundle_items,fetch,rows,endAt] at run
    exact ih sp a v size run
  | @arg j k r i arg ts xs vec n e rows atI step index here ready space _ ih =>
    obtain ⟨p,hp,sp⟩ := stack.pop
    obtain ⟨_,pos,role⟩ := code arg.kind arg.index arg.known arg.guard
    rw [roles.Selection.walk_loop.eq_def,hp,bind_ok] at run
    simp [graph.Graph.bundle_items,fetch,rows,atI,pos,role,lift,
      successor step,successor index,roles.arguments] at run
    obtain ⟨⟨d1,m1,known⟩,ask,run⟩ := returned run
    obtain ⟨_,one,run⟩ := returned run
    obtain ⟨_,two,run⟩ := returned run
    have paid : m1.failure = none := (Gates.walk_loop _ _ _ _ _ _ _ _ _ run clean).1
    have next : d1 = {s with gates := d1.gates} ∧ Valid g refs.scopes d1.gates ∧
        known = (arg.known && !spreads g refs m n e.term
          (argument arg.kind arg.index.val arg.known arg.guard)) := by
      cases know : arg.known with
      | false =>
        simp only [know] at ask
        cases Result.ok_injective ask
        exact ⟨rfl,v,rfl⟩
      | true =>
        simp only [know] at ask
        obtain ⟨⟨_,_,_⟩,deep,ask⟩ := returned ask
        cases Result.ok_injective ask
        refine ⟨slot_cache deep,(Gates.breaks _ _ _ _ _ _ _ deep paid).2 v,?_⟩
        simp [breaks a ready here _ v deep paid]
    obtain ⟨same,ok,predicted⟩ := next
    rw [predicted] at one
    have kin : Kin s d1 := by unfold Kin; rw [same]
    obtain ⟨k1,marks⟩ := ih (stack_pushed (stack_pushed sp one) two)
      (reset a kin) ok (by rw [same]; exact size) run
    rw [same] at marks
    exact ⟨kin.trans k1,marks.size,marks.low,marks.mark,marks.kept⟩

theorem walk {mode : Role} (path : Path g refs m [.Visit n mode] xs)
    (a : Answers s g refs m) (v : Valid g refs.scopes s.gates)
    (size : s.system.uses.val.length = g.nodes.val.length)
    (run : roles.Selection.walk s g refs (n,mode) o clock = .ok (d,z,u))
    (clean : u.failure = none) : Kin s d ∧ Stamps g refs s d xs := by
  obtain ⟨w,start,empty⟩ := Stack.fresh Step
  rw [roles.Selection.walk,start,bind_ok] at run
  obtain ⟨_,add,run⟩ := returned run
  exact steps path (stack_pushed empty add) a v size run clean

end RustM4.Configured.SourceWrittenSurvey.Consumers
