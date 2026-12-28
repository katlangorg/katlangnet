import Proofs.M4.HostEnter

/-! The validation walk gives the verdict of the rules. A part that was
entered before in the same region is not judged again. The induction runs
over the depth below a part: while its children are judged, the part
itself is stored but proved nothing yet, and no child can reach it. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Finishes Surveyed Marked)

/-- One part contains the other. -/
def Kid (d : Network) (p q : Part) : Prop := ∃ e ∈ d.children p, e.part = q

/-- Some occurrence of the part passed, in a context that agrees with the
region wherever the part depends on it. -/
def Good (g : graph.Graph) (R : Regions.Store) (keep : graph.Instance → Bool)
    (slots : List admission.aliases.Level) (q : Part) (r : Usize) : Prop :=
  ∃ f : Frame, f.part = q ∧ Passes g keep f ∧ Placed g R slots q r f.path

def Sound (g : graph.Graph) (d : Network) (R : Regions.Store)
    (keep : graph.Instance → Bool) (h : Nat) (v : Validation) : Prop :=
  ∀ q r, Visited v.visited q r → Tall (Kid d) h q → Good g R keep v.chains.slots.val q r

/-- The walk moved on without a refusal. It stored only parts that pass. -/
structure Calm (g : graph.Graph) (d : Network) (s : admission.order.Order)
    (keep : graph.Instance → Bool) (R : Regions.Store) (v z : Validation)
    (rest : List Job) : Prop where
  run : admission.validation.check_loop g s v = admission.validation.check_loop g s z
  live : Live g keep R z
  stack : Stack z.todo rest
  grows : ∃ more, z.chains.slots.val = v.chains.slots.val ++ more
  kept : ∀ q r, Visited v.visited q r → Visited z.visited q r
  learned : ∀ q r, Visited z.visited q r →
    Visited v.visited q r ∨ Good g R keep z.chains.slots.val q r

variable {g : graph.Graph} {d : Network} {root : Part} {s : admission.order.Order}
  {keep : graph.Instance → Bool} {R : Regions.Store} {w : Nat} {v z : Validation}
  {i : graph.Instance} {p : Path} {n : Option graph.Name} {rest : List Job} {k r : Usize}
  {slots : List admission.aliases.Level} {q : Part}

theorem finishes_tall {xs : List Part} (fin : Finishes d xs) :
    ∀ p ∈ xs, Tall (Kid d) xs.length p := by
  induction fin with
  | start => simp
  | next _ under ih =>
    intro q mem
    rw [List.length_append,List.length_singleton]
    rcases List.mem_append.mp mem with old|last
    · exact (ih q old).more (Nat.le_succ _)
    · cases List.mem_singleton.mp last
      refine .intro ?_
      rintro _ ⟨e,edge,rfl⟩
      exact ih _ (under e edge)

theorem Good.grow {more : List admission.aliases.Level} (h : Good g R keep slots q r) :
    Good g R keep (slots ++ more) q r := by
  obtain ⟨f,eq,pass,placed⟩ := h
  exact ⟨f,eq,pass,placed.grow ⟨_,rfl⟩⟩

theorem Good.passes (wd : World g d root s keep R w) (good : Good g R keep slots q r)
    {title : Option graph.Name} (seen : Seen g keep root ⟨q,p,title⟩)
    (same : Placed g R slots q r p) : Passes g keep ⟨q,p,title⟩ := by
  obtain ⟨f,rfl,pass,placed⟩ := good
  have here := seen.reached wd.table wd.here
  exact pass.move wd.reach ⟨here.2,here.1⟩ p title (placed.agree same)

theorem Calm.sound {h : Nat} (c : Calm g d s keep R v z rest) (ok : Sound g d R keep h v) :
    Sound g d R keep h z := by
  intro q r hit tall
  rcases c.learned q r hit with old|new
  · obtain ⟨more,eq⟩ := c.grows
    rw [eq]
    exact (ok q r old tall).grow
  · exact new

theorem Calm.trans {y : Validation} {rest' : List Job} (a : Calm g d s keep R v z rest')
    (b : Calm g d s keep R z y rest) : Calm g d s keep R v y rest := by
  obtain ⟨more,eq⟩ := a.grows
  obtain ⟨more',eq'⟩ := b.grows
  refine ⟨a.run.trans b.run,b.live,b.stack,⟨more ++ more',by rw [eq',eq,List.append_assoc]⟩,
    fun q r hit => b.kept q r (a.kept q r hit),?_⟩
  intro q r hit
  rcases b.learned q r hit with mid|new
  · rcases a.learned q r mid with old|new
    · exact .inl old
    · rw [eq']
      exact .inr new.grow
  · exact .inr new


/-- The executed loop stopped. Only a clean clock can report a language error. -/
def Halt (g : graph.Graph) (s : admission.order.Order) (v : Validation)
    (P : admission.Verdict → Prop) : Prop :=
  ∃ m out, admission.validation.check_loop g s v = .ok (m,out) ∧ Account g m ∧
    (m.failure = none → ∃ bad, out = some bad ∧ P bad)

variable {P Q : admission.Verdict → Prop}

theorem Halt.move (h : Halt g s z P)
    (run : admission.validation.check_loop g s v = admission.validation.check_loop g s z)
    (carry : ∀ bad, P bad → Q bad) : Halt g s v Q := by
  obtain ⟨m,out,finish,bill,result⟩ := h
  refine ⟨m,out,run.trans finish,bill,fun ok => ?_⟩
  obtain ⟨bad,eq,why⟩ := result ok
  exact ⟨bad,eq,carry bad why⟩

theorem exhausted_loop (paid : Account g v.clock) (stop : v.clock.failure ≠ none) :
    Halt g s v P := by
  rw [Halt,admission.validation.check_loop]
  cases h : v.error with
  | none =>
    obtain ⟨b,t,run,adv,_,clean⟩ := charged v.clock 1#usize
    have no := adv.failed stop
    have bit : b = false := Bool.eq_false_iff.mpr (fun yes => no (clean.mp yes))
    exact ⟨t,none,by simp [core.option.Option.is_none,run,bit],adv.charge paid,
      fun ok => (no ok).elim⟩
  | some bad =>
    exact ⟨v.clock,some bad,by simp [core.option.Option.is_none],paid,
      fun ok => (stop ok).elim⟩

theorem advance_loop (live : Live g keep R v) :
    Halt g s v P ∨ ∃ m, budget.Meter.spend v.clock 1#usize = .ok (true,m) ∧
      Live g keep R {v with clock := m} := by
  obtain ⟨b,m,run,adv,_,clean⟩ := charged v.clock 1#usize
  cases b with
  | false =>
    refine .inl ⟨m,none,?_,adv.charge live.charged,fun ok => (Bool.false_ne_true (clean.mpr ok)).elim⟩
    rw [admission.validation.check_loop]
    simp [live.calm,core.option.Option.is_none,run]
  | true => exact .inr ⟨m,run,live.advance adv (clean.mp rfl) (live.memo.grow adv)⟩

/-- The walk judges one occurrence and what lies below it. -/
def Judged (g : graph.Graph) (d : Network) (root : Part) (s : admission.order.Order)
    (keep : graph.Instance → Bool) (R : Regions.Store) (h : Nat) : Prop :=
  ∀ {q : Part} {path : Path} {title : Option graph.Name} {context : admission.aliases.Scope}
    {label : Option graph.Member} {v : Validation} {rest : List Job},
    Tall (Kid d) h q → Seen g keep root ⟨q,path,title⟩ → Coded v.chains.slots.val context path →
    Tagged g label title → Live g keep R v → Sound g d R keep h v →
    Stack v.todo (.Enter ⟨q,context,label,0#usize⟩ :: rest) → rest.length + h + 1 ≤ Usize.max →
    Halt g s v (Fails g keep ⟨q,path,title⟩) ∨
    ∃ z, Calm g d s keep R v z rest ∧ Saved g d root q path z.chains.slots.val z.visited ∧
      Passes g keep ⟨q,path,title⟩

theorem step_enter {x : Point} {t : walk.Pending Job} (calm : v.error = none)
    {m : Meter} (bill : budget.Meter.spend v.clock 1#usize = .ok (true,m))
    (pop : walk.Pending.pop v.todo = .ok (some (.Enter x),t))
    (run : admission.validation.Validation.enter {v with clock := m,todo := t} g s x = .ok z) :
    admission.validation.check_loop g s v = admission.validation.check_loop g s z := by
  rw [calm] at run
  conv => lhs; rw [admission.validation.check_loop]
  simp [calm,core.option.Option.is_none,bill,pop,run]

theorem step_more {x : Point} {t : walk.Pending Job} (calm : v.error = none)
    {m : Meter} (bill : budget.Meter.spend v.clock 1#usize = .ok (true,m))
    (pop : walk.Pending.pop v.todo = .ok (some (.More x),t))
    (run : admission.validation.Validation.next {v with clock := m,todo := t} g x = .ok z) :
    admission.validation.check_loop g s v = admission.validation.check_loop g s z := by
  rw [calm] at run
  conv => lhs; rw [admission.validation.check_loop]
  simp [calm,core.option.Option.is_none,bill,pop,run]


def Earlier (g : graph.Graph) (keep : graph.Instance → Bool) (cs : List Frame)
    (bad : admission.Verdict) : Prop :=
  ∃ before c after, cs = before ++ c::after ∧ (∀ x ∈ before, Passes g keep x) ∧ Fails g keep c bad

/-- The children of a part, from the next one on. -/
theorem children {h : Nat} (ih : Judged g d root s keep R h) {q : Part} {names : List graph.Name}
    {arcs : List Arc} (kids : Children g true q arcs) (owner : Owner g q names)
    (seen : ∀ c ∈ below p names n arcs, Seen g keep root c)
    (tall : ∀ e ∈ arcs, Tall (Kid d) h e.part) (size : arcs.length ≤ Usize.max)
    (room : rest.length + h + 2 ≤ Usize.max) {y : Point} (part : y.part = q)
    (code : Coded v.chains.slots.val y.context p) (tag : Tagged g y.label n)
    (low : y.index.val ≤ arcs.length) (live : Live g keep R v) (sound : Sound g d R keep h v)
    (stack : Stack v.todo (.More y :: rest)) :
    Halt g s v (Earlier g keep ((below p names n arcs).drop y.index.val)) ∨
    ∃ z, Calm g d s keep R v z rest ∧
      ∀ c ∈ (below p names n arcs).drop y.index.val, Passes g keep c := by
  generalize gap : arcs.length - y.index.val = m
  induction m using Nat.strong_induction_on generalizing v y with
  | ind m loop =>
    subst part
    have total : (below p names n arcs).length = arcs.length := by simp [below]
    rcases advance_loop (s := s) (P := Earlier g keep ((below p names n arcs).drop y.index.val))
      live with stop|⟨clock,bill,ready⟩
    · exact .inl stop
    obtain ⟨t,pop,tail⟩ := Stack.pop stack
    cases edge : arcs[y.index.val]? with
    | none =>
      have last := List.getElem?_eq_none_iff.mp edge
      refine .inr ⟨{v with clock := clock,todo := t},⟨step_more live.calm bill pop (next_end kids edge),ready.todo t,tail,
        ⟨[],by simp⟩,fun _ _ hit => hit,fun _ _ hit => .inl hit⟩,?_⟩
      rw [List.drop_eq_nil_of_le (by omega)]
      simp
    | some e =>
      have lt : y.index.val < arcs.length := (List.getElem?_eq_some_iff.mp edge).choose
      have there := below_get (p := p) (names := names) (n := n) edge
      obtain ⟨l,u,run,tasks,tag'⟩ := next_child (v := {v with clock := clock,todo := t}) kids owner tag edge tail
        (by omega)
      have go := step_more (s := s) live.calm bill pop run
      have split' : (below p names n arcs).drop y.index.val =
          ⟨e.part,p,titled names n e.part y.index.val⟩ ::
            (below p names n arcs).drop (y.index.val + 1) := by
        rw [List.drop_eq_getElem?_toList_append,there]
        rfl
      have next : (core.num.Usize.saturating_add y.index 1#usize).val = y.index.val + 1 := by
        have one : (1#usize : Usize).val = 1 := rfl
        rw [RustM3.add_val _ _ (by omega),one]
      have visit := ih (v := {v with clock := clock,todo := u}) (tall e (List.mem_of_getElem? edge))
        (seen _ (List.mem_of_getElem? there)) code tag' (ready.todo u) sound tasks
        (by simp only [List.length_cons]; omega)
      rw [split']
      rcases visit with early|⟨z,calm,_,pass⟩
      · exact .inl (early.move go (fun _ fails => ⟨[],_,_,rfl,by simp,fails⟩))
      · have calm' : Calm g d s keep R v z (.More {y with
            index := core.num.Usize.saturating_add y.index 1#usize} :: rest) :=
          ⟨go.trans calm.run,calm.live,calm.stack,calm.grows,calm.kept,calm.learned⟩
        rcases loop (arcs.length - (y.index.val + 1)) (by omega) (v := z)
          (y := {y with index := core.num.Usize.saturating_add y.index 1#usize}) rfl
          (code.grow calm.grows) tag (by simp only [next]; omega) calm.live (calm'.sound sound)
          calm.stack (by simp only [next]) with late|⟨x,more,all⟩
        · refine .inl (late.move calm'.run ?_)
          rintro bad ⟨before,c,after,eq,quiet,fails⟩
          refine ⟨⟨e.part,p,titled names n e.part y.index.val⟩::before,c,after,?_,?_,fails⟩
          · simp only [next] at eq
            rw [eq,List.cons_append]
          · intro x mem
            rcases List.mem_cons.mp mem with rfl|mem
            · exact pass
            · exact quiet x mem
        · refine .inr ⟨x,calm'.trans more,?_⟩
          simp only [next] at all
          intro c mem
          rcases List.mem_cons.mp mem with rfl|mem
          · exact pass
          · exact all c mem

theorem visit (wd : World g d root s keep R w) : ∀ h, Judged g d root s keep R h := by
  intro h
  induction h with
  | zero =>
    intro q path title context label v rest tall
    cases tall
  | succ h ih =>
    intro q path title context label v rest tall seen code tag live sound stack room
    by_cases shallow : Tall (Kid d) h q
    · exact ih shallow seen code tag live (fun q r hit t => sound q r hit (t.more (Nat.le_succ h)))
        stack (by omega)
    rcases advance_loop (s := s) (P := Fails g keep ⟨q,path,title⟩) live with stop|⟨clock,bill,ready⟩
    · exact .inl stop
    obtain ⟨t,pop,tail⟩ := Stack.pop stack
    obtain ⟨z,run,out⟩ := enter wd (v := {v with clock := clock,todo := t}) seen code tag (ready.todo t) tail
      (by omega)
    have go := step_enter live.calm bill pop run
    have here := seen.reached wd.table wd.here
    cases out with
    | limit paid stop =>
      left
      unfold Halt
      rw [go]
      exact exhausted_loop paid stop
    | @again r hit placed kept old live' stack' same saved =>
      refine .inr ⟨z,⟨go,live',stack',⟨[],by simp [same]⟩,kept,fun q r new => .inl (old q r new)⟩,saved,?_⟩
      exact (sound q r hit tall).passes wd seen placed
    | @refused bad paid _ err fault =>
      refine .inl ⟨z.clock,some bad,?_,paid,fun _ => ⟨bad,rfl,fun _ => .fault fault⟩⟩
      rw [go,admission.validation.check_loop]
      simp [err,core.option.Option.is_none]
    | @opened r cs fault down waits live' grows kept exact' placed saved =>
      have finish {y : Validation} (more : Calm g d s keep R z y rest)
          (all : ∀ c ∈ cs, Passes g keep c) :
          ∃ z, Calm g d s keep R v z rest ∧ Saved g d root q path z.chains.slots.val z.visited ∧
            Passes g keep ⟨q,path,title⟩ := by
        have pass : Passes g keep ⟨q,path,title⟩ := .intro fault down all
        obtain ⟨a,eq⟩ := grows
        obtain ⟨b,eq'⟩ := more.grows
        refine ⟨y,⟨go.trans more.run,more.live,more.stack,
          ⟨a ++ b,by rw [eq',eq,List.append_assoc]⟩,
          fun q r hit => more.kept q r (kept q r hit),?_⟩,
          saved.grow more.grows more.kept,pass⟩
        intro q' r' hit
        rcases more.learned q' r' hit with mid|new
        · rcases exact' q' r' mid with old|⟨rfl,rfl⟩
          · exact .inl old
          · refine .inr ⟨_,rfl,pass,?_⟩
            rw [eq']
            exact placed.grow ⟨_,rfl⟩
        · exact .inr new
      generalize eqf : (⟨q,path,title⟩ : Frame) = f at down waits
      cases waits with
      | nothing stack' =>
        subst eqf
        exact .inr (finish ⟨rfl,live',stack',⟨[],by simp⟩,fun _ _ hit => hit,fun _ _ hit => .inl hit⟩ (by simp))
      | @children y p' names n' arcs part start code' tag' kids owner stack' =>
        subst eqf
        simp only at part kids owner
        have same := children_same kids (wd.table.read _ here.2)
        have low : ∀ e ∈ arcs, Tall (Kid d) h e.part := by
          intro e mem
          cases tall with
          | intro each => exact each _ ⟨e,same ▸ mem,rfl⟩
        have sound' : Sound g d R keep h z := by
          intro q' r' hit t
          rcases exact' q' r' hit with old|⟨rfl,_⟩
          · obtain ⟨a,eq⟩ := grows
            rw [eq]
            exact (sound q' r' old (t.more (Nat.le_succ h))).grow
          · exact (shallow t).elim
        have zero : y.index.val = 0 := by rw [start]; rfl
        rcases children ih kids owner (fun c mem => seen.under down mem) low
          (same ▸ wd.table.bounded _ here.2) (by omega) part code' tag' (by omega) live' sound' stack'
          with stopped|⟨y',more,all⟩
        · refine .inl (stopped.move go ?_)
          rintro bad ⟨before,c,after,eq,quiet,fails⟩
          rw [zero,List.drop_zero] at eq
          rw [eq] at down
          exact fails_below fault down quiet fails
        · rw [zero,List.drop_zero] at all
          exact .inr (finish more all)

end RustM4.HostRules
