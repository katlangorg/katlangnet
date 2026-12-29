import Proofs.M4.AssignmentFlow

/-! The comma loop grows a freshly allocated vector of binders.
Reserving that vector happens before the right side is parsed. -/

namespace RustM4.ParserRoom.Targets.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

instance (priority := high) {α β γ : Type} :
    View (reader.Reader × raw.Tree × α × β × Stack × γ) :=
  ⟨fun _ v => v.2.1,fun _ v => v.2.2.2.2.1⟩

theorem assignment_target (p : Parser) (text) :
    Stays p.tree p.stack (declarations.assignments.Parser.assignment_target p text) := by
  unfold declarations.assignments.Parser.assignment_target
  repeat' frame_step

private theorem targets (text id) : ∀ r t v d s o,
    Stays t s (declarations.assignments.Parser.assignment_loop r t v d s o text id) := by
  apply declarations.assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Stays t s (loop r t v d s o))
  · frame_admissible
  intro loop ih r t v d s o out run
  dsimp only at run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  · cases Result.ok_injective run;exact Flow.refl _ _
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,read,run⟩ := returned run
  obtain ⟨a,push,run⟩ := returned run
  have before : Flow t s u.tree u.stack := assignment_target _ _ _ read
  have append : Flow u.tree u.stack a u.stack := ⟨push_bind push,.refl _⟩
  exact (before.trans append).trans (ih _ _ _ _ _ _ out run)

private theorem reserve {a b s u} {p q : Parser} {arg : declarations.assignments.Assignment}
    (prior : Flow a s b u) (tree : p.tree = b) (stack : p.stack = u)
    (fresh : a.patterns.val.length ≤ arg.targets.val) (names : Names b arg.targets.val)
    (plan : Parser.body p (.Assignment arg) = .ok q)
    {xs} (old : Machine.Pending s xs) (ok : Guarded a xs) : Protected q := by
  rw [Parser.body] at plan
  obtain ⟨_,push,plan⟩ := returned plan
  cases Result.ok_injective plan
  obtain ⟨ys,state,saved,idle⟩ := prior.stack _ old
  rw [←stack] at state
  rw [←tree] at prior names
  exact ⟨_,pushed state push,(ok.exchange saved idle).reserve prior.tree fresh names⟩

theorem assignment {p q : Parser} {text scope} (h : Protected p)
    (run : declarations.assignments.Parser.assignment p text scope = .ok q) : Protected q := by
  rw [declarations.assignments.Parser.assignment] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨id,b⟩,alloc,run⟩ := returned run
  obtain ⟨⟨_,p1⟩,read,run⟩ := returned run
  obtain ⟨t1,put,run⟩ := returned run
  obtain ⟨⟨r,t,v,c,s,o⟩,loop,run⟩ := returned run
  obtain ⟨first,addr,names⟩ := parameters alloc
  have next : Flow b p.stack p1.tree p1.stack := assignment_target {p with tree := b} _ _ read
  have add : Flow p1.tree p1.stack t1 p1.stack := ⟨push_bind put,.refl _⟩
  have rest : Flow t1 p1.stack t s := targets text id _ _ _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,t2⟩,rows,run⟩ := returned run
  obtain ⟨_,plan,run⟩ := returned run
  have last : Flow b p.stack t2 s :=
    ((next.trans add).trans rest).trans ⟨bundle rows,.refl _⟩
  have prior : Flow p.tree p.stack t2 s := (Flow.trans ⟨first,.refl _⟩ last)
  obtain ⟨xs,state,ok⟩ := h
  have ready := reserve prior (plan := plan) rfl rfl addr.ge (last.tree.names _ names) state ok
  have after := expr _ _ _ run
  exact Flow.carry after ready

end RustM4.ParserRoom.Targets.Pass
