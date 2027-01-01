import Proofs.M4.SourceSelectingAsking

/-! The walk over one row keeps registered guards in the recorded uses. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceScheduledSettlement SourceChoosing Access.Root

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {N : Nat}
  {c d : signature.Selection} {y : signature.System} {r : signature.roles.References}

private theorem push_keeps {α : Type} (p : walk.Pending α) (x : α) :
    Returns (fun q => ∀ z ∈ q.slots.val, z ∈ p.slots.val ∨ z = x) (walk.Pending.push p x) := by
  intro q run
  unfold walk.Pending.push at run
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held] at run
  cases at' : p.slots.val[p.cursor.val]? with
  | none =>
    simp only [at'] at run
    obtain ⟨v,push,run⟩ := returned run
    cases Result.ok_injective run
    intro z mem
    unfold alloc.vec.Vec.push at push
    dsimp only at push
    split at push
    · cases Result.ok_injective push
      simpa [alloc.vec.Vec.deref_mut,RustM3.Slots.untouched] using mem
    · simp at push
  | some old =>
    simp only [at',bind_ok] at run
    cases Result.ok_injective run
    intro z mem
    have mem' : z ∈ (RustM3.write p.slots p.cursor x).val := mem
    rw [RustM3.write_val] at mem'
    exact List.mem_or_eq_of_mem_set mem'

private theorem pop_takes {α : Type} (p : walk.Pending α) :
    Returns (fun q => q.2.slots = p.slots ∧ ∀ x, q.1 = some x → x ∈ p.slots.val) (walk.Pending.pop p) := by
  intro q run
  unfold walk.Pending.pop at run
  split at run
  · cases Result.ok_injective run; exact ⟨rfl,fun x eq => by cases eq⟩
  simp only [lift,deref_val,fetch,bind_ok] at run
  cases Result.ok_injective run
  exact ⟨rfl,fun x eq => List.mem_of_getElem? eq⟩

/-- All steps of a stack are fine. -/
def Laden (N : Nat) (p : walk.Pending signature.roles.Step) : Prop := ∀ x ∈ p.slots.val, Fine N x

theorem Laden.push {p : walk.Pending signature.roles.Step} (h : Laden N p) {x : signature.roles.Step}
    (ok : Fine N x) : Returns (Laden N) (walk.Pending.push p x) := by
  intro q run z mem
  rcases push_keeps p x q run z mem with old | rfl
  · exact h z old
  · exact ok

/-- One use may be written. The other uses and the signatures stay. -/
private theorem use_written (n : graph.Node) : Returns (fun p => y.uses.val[n.val]? = some p.1 ∧
    ∀ u, p.2 u = {y with uses := (p.2 u).uses} ∧ (p.2 u).uses.val = y.uses.val.set n.val u)
    (signature.System.at y n) := by
  intro p run
  unfold signature.System.at at run
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held] at run
  cases at' : y.uses.val[n.val]? with
  | none => simp [at'] at run
  | some x =>
    simp only [at'] at run
    cases Result.ok_injective run
    exact ⟨rfl,fun u => ⟨rfl,RustM3.write_val _ _ _⟩⟩

/-- What the visit of a use leaves. -/
def Visited (N : Nat) (c : signature.Selection) (n : graph.Node) (slot : signature.Role)
    (p : signature.Selection × walk.Pending signature.roles.Step × budget.Meter) : Prop :=
  p.1.system = {c.system with uses := p.1.system.uses} ∧
    (∃ u : signature.Use, u.role = slot ∧ p.1.system.uses.val = c.system.uses.val.set n.val u) ∧ Laden N p.2.1

theorem visit_sound (h : Wired N c.system) (n : graph.Node) {slot : signature.Role} (role : Under N slot)
    {p : walk.Pending signature.roles.Step} (stack : Laden N p) (m : budget.Meter) :
    Returns (Visited N c n slot) (signature.roles.Selection.visit c g r n slot p m) := by
  intro q run
  unfold signature.roles.Selection.visit at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨b,_,run⟩ := returned run
  obtain ⟨⟨d,slot',m',blocked⟩,ask,go⟩ := returned run
  clear run
  have told : d.system = c.system ∧ slot' = slot := by
    cases b with
    | false => cases Result.ok_injective ask; exact ⟨rfl,rfl⟩
    | true =>
      obtain ⟨b,_,ask⟩ := returned ask
      obtain ⟨⟨d',m2,b2⟩,inner,ask⟩ := returned ask
      cases Result.ok_injective ask
      refine ⟨?_,rfl⟩
      cases b with
      | true => cases Result.ok_injective inner; rfl
      | false =>
        obtain ⟨⟨b3,d3,m3⟩,deep,inner⟩ := returned inner
        have same := blocks_asks (c := c) n m _ deep
        cases Result.ok_injective inner
        exact same
  clear ask
  obtain ⟨same,rfl⟩ := told
  obtain ⟨⟨here,back⟩,at',run⟩ := returned go
  obtain ⟨_,write⟩ := use_written n _ at'
  dsimp only at write
  obtain ⟨o,_,run⟩ := returned run
  obtain ⟨o1,_,run⟩ := returned run
  clear go
  have plain : ∀ (u : signature.Use) (k : walk.Pending signature.roles.Step) (q : _ × _ × budget.Meter), u.role = slot' → Laden N k →
      Result.ok (({d with system := back u} : signature.Selection),k,m') = .ok q → Visited N c n slot' q := by
    intro u k q eq full run
    cases Result.ok_injective run
    refine ⟨?_,⟨u,eq,?_⟩,full⟩
    · change back u = _
      rw [(write u).1,same]
    · change (back u).uses.val = _
      rw [(write u).2,same]
  generalize e.term = term at run
  cases term
  case Grace inner _ _ =>
    obtain ⟨k,push,run⟩ := returned run
    exact plain _ _ q (by rfl) (stack.push (x := .Visit inner slot') role _ push) run
  case Call function args =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨kind,_,run⟩ := returned run
    obtain ⟨a,make,run⟩ := returned run
    cases Result.ok_injective make
    obtain ⟨k,push,run⟩ := returned run
    obtain ⟨k2,push2,run⟩ := returned run
    have full := stack.push (x := .Slot args 0#usize ⟨kind,none,true,0#usize⟩) Below.none' _ push
    exact plain _ _ q (by rfl) (full.push (x := .Visit function .Callable) (fun k eq => by cases eq) _ push2) run
  case Dot receiver _ _ args fallback =>
    obtain ⟨⟨edge,d2,m2⟩,tell,run⟩ := returned run
    obtain ⟨kept,low,arg⟩ := edge_tells (c := {d with system := back _}) (N := N) (by
      change Wired N (back _)
      rw [(write _).1,same]
      exact h) n receiver _ m' _ tell
    obtain ⟨⟨here1,back1⟩,at1,run⟩ := returned run
    obtain ⟨read,write1⟩ := use_written n _ at1
    obtain ⟨k1,push1,run⟩ := returned run
    obtain ⟨k2,push2,run⟩ := returned run
    obtain ⟨k3,push3,run⟩ := returned run
    cases Result.ok_injective run
    have full1 : Laden N k1 := by
      cases args with
      | none => cases Result.ok_injective push1; exact stack
      | some list => exact stack.push (x := .Slot list 0#usize edge.args) arg _ push1
    have full2 := full1.push (x := .Visit fallback .Callable) (fun k eq => by cases eq) _ push2
    have full3 := full2.push (x := .Visit receiver edge.receiver) low _ push3
    simp only at kept read write1
    rw [kept] at read write1
    have old : here1.role = slot' := by
      rw [(write _).2] at read
      rw [List.getElem?_set] at read
      simp only [ite_true] at read
      split at read
      · cases read; rfl
      · cases read
    refine ⟨?_,⟨{here1 with miss_guard := edge.guard, decisive := edge.decisive},old,?_⟩,full3⟩
    · change back1 _ = _
      rw [(write1 _).1,(write _).1,same]
    · change (back1 _).uses.val = _
      rw [(write1 _).2,(write _).2,same,List.set_set]
  case Capture | List | Select | Spread | Unary | Binary | Comparison =>
    obtain ⟨k,push,run⟩ := returned run
    exact plain _ _ q (by rfl) (stack.push (x := .Children n 0#usize) trivial _ push) run
  all_goals exact plain _ _ q (by rfl) stack run

/-- The walk keeps the signatures and equations, and the uses of its order have registered guards. -/
structure Toured (N : Nat) (c : signature.Selection) (o : List graph.Node) (d : signature.Selection)
    (l : List graph.Node) : Prop where
  system : d.system = {c.system with uses := d.system.uses}
  roles : (∀ n ∈ o, ∀ u, c.system.uses.val[n.val]? = some u → Under N u.role) →
    ∀ n ∈ l, ∀ u, d.system.uses.val[n.val]? = some u → Under N u.role

theorem Toured.refl (c : signature.Selection) (o : List graph.Node) : Toured N c o c o := ⟨rfl,id⟩

theorem Toured.trans {a b c : signature.Selection} {o l k : List graph.Node} (x : Toured N a o b l)
    (y : Toured N b l c k) : Toured N a o c k :=
  ⟨by rw [y.system,x.system],fun h => y.roles (x.roles h)⟩

theorem Toured.wired {o l : List graph.Node} (x : Toured N c o d l) (h : Wired N c.system) : Wired N d.system := by
  rw [x.system]; exact h

theorem pushed_list {α : Type} {v w : alloc.vec.Vec α} {x : α} (run : alloc.vec.Vec.push v x = .ok w) :
    w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · cases Result.ok_injective run; simp
  · simp at run

set_option maxHeartbeats 400000 in
theorem walk_sound (h : Wired N c.system) : ∀ (p : walk.Pending signature.roles.Step) (d : signature.Selection)
    (o : alloc.vec.Vec graph.Node) (m : budget.Meter), Laden N p → d.system = {c.system with uses := d.system.uses} →
      Returns (fun q => Toured N d o.val q.1 q.2.1.val) (signature.roles.Selection.walk_loop p d g s f t o m) := by
  apply signature.roles.Selection.walk_loop.fixpoint_induct g s f t
    (motive := fun loop => ∀ p d o m, Laden N p → d.system = {c.system with uses := d.system.uses} →
      Returns (fun q => Toured N d o.val q.1 q.2.1.val) (loop p d o m))
  · frame_admissible
  · intro loop ih p d o m full same q run
    obtain ⟨⟨top,p1⟩,pop,run⟩ := returned run
    obtain ⟨slots,mem⟩ := pop_takes p _ pop
    dsimp only at slots mem
    have full1 : Laden N p1 := fun x hx => full x (by rw [slots] at hx; exact hx)
    have wired : Wired N d.system := by rw [same]; exact h
    cases top with
    | none => cases Result.ok_injective run; exact .refl _ _
    | some step =>
      have fine := full step (mem step rfl)
      cases step with
      | Visit n mode =>
        obtain ⟨o1,push,run⟩ := returned run
        obtain ⟨⟨d1,p2,m1⟩,visit,run⟩ := returned run
        have grown := pushed_list push
        obtain ⟨kept,⟨u,role,write⟩,full2⟩ := visit_sound wired n fine full1 m _ visit
        dsimp only at kept write full2
        refine Toured.trans ?_ (ih p2 d1 o1 m1 full2 (by rw [kept,same]) q run)
        refine ⟨kept,fun old k mem v read => ?_⟩
        rw [write,List.getElem?_set] at read
        split at read
        · split at read
          · cases read
            rw [role]
            exact fine
          · cases read
        · rename_i away
          rw [grown,List.mem_append,List.mem_singleton] at mem
          rcases mem with mem | rfl
          · exact old k mem v read
          · exact absurd rfl away
      | Children n i =>
        obtain ⟨e,_,run⟩ := returned run
        obtain ⟨x,_,run⟩ := returned run
        cases x with
        | none => exact ih p1 d o m full1 same q run
        | some x =>
          obtain ⟨child,_⟩ := x
          obtain ⟨i1,_,run⟩ := returned run
          obtain ⟨p2,push,run⟩ := returned run
          obtain ⟨p3,push2,run⟩ := returned run
          exact ih p3 d o m ((full1.push (x := .Children n i1) trivial _ push).push (x := .Visit child .Value)
            (fun k eq => by cases eq) _ push2) same q run
      | Slot list i arg =>
        obtain ⟨l,_,run⟩ := returned run
        obtain ⟨x,_,run⟩ := returned run
        cases x with
        | none => exact ih p1 d o m full1 same q run
        | some n =>
          obtain ⟨b,_,run⟩ := returned run
          obtain ⟨mode,role,run⟩ := returned run
          have low := role_under (show Below N arg.guard from fine) b _ role
          obtain ⟨⟨d1,m1,known⟩,ask,run⟩ := returned run
          have kept : d1.system = d.system := by
            cases know : arg.known with
            | false =>
              simp only [know] at ask
              cases Result.ok_injective ask
              rfl
            | true =>
              simp only [know] at ask
              obtain ⟨⟨b1,d2,m2⟩,deep,ask⟩ := returned ask
              have same := breaks_asks (c := d) n mode m _ deep
              cases Result.ok_injective ask
              exact same
          obtain ⟨i1,_,run⟩ := returned run
          obtain ⟨next,make,run⟩ := returned run
          cases Result.ok_injective make
          obtain ⟨i2,_,run⟩ := returned run
          obtain ⟨p2,push,run⟩ := returned run
          obtain ⟨p3,push2,run⟩ := returned run
          have out := ih p3 d1 o m1 ((full1.push (x := .Slot list i2 ⟨arg.kind,arg.guard,known,i1⟩) fine _ push).push
            (x := .Visit n mode) low _ push2) (by rw [kept]; exact same) q run
          exact ⟨by rw [out.system,kept],fun old => out.roles (by rw [kept]; exact old)⟩

theorem row_sound (h : Wired N c.system) (n : graph.Node) {mode : signature.Role} (low : Under N mode)
    (o : alloc.vec.Vec graph.Node) (m : budget.Meter) :
    Returns (fun q => Toured N c o.val q.1 q.2.1.val)
      (signature.roles.Selection.walk c g ⟨s,f,t⟩ (n,mode) o m) := by
  intro q run
  unfold signature.roles.Selection.walk at run
  obtain ⟨p,new,run⟩ := returned run
  cases Result.ok_injective new
  obtain ⟨p1,push,run⟩ := returned run
  have none' : Laden N (⟨alloc.vec.Vec.new signature.roles.Step,0#usize⟩ : walk.Pending signature.roles.Step) :=
    fun x mem => by simp at mem
  exact walk_sound h p1 c o m (none'.push (x := .Visit n mode) low _ push) rfl q run

end RustM4.Configured.SourceSelecting
