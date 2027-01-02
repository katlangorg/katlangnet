import Proofs.M4.SourceKeepingStates

/-! The metered builder makes the arguments of a call. It fills its own row list and one for every
open pattern. Each list is closed before an expression lends it. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open Access.Root
open SourceRecording hiding made_part made_build

variable {S : graph.Node → Prop} {N : Nat} {O : Nat → Prop} {g g0 h : graph.Graph}
  {m u : overlay.Map} {n z : graph.Node} {r c p o : graph.Rows} {ts : List rewrite.Step}

/-- A returned push had room. -/
private theorem stack_pushed {α : Type} {s t : walk.Pending α} {xs : List α} {x : α}
    (state : Stack s xs) (call : walk.Pending.push s x = .ok t) : Stack t (x::xs) := by
  by_cases room : xs.length < Usize.max
  · obtain ⟨w,run,next⟩ := state.push x room
    cases Result.ok_injective (run.symm.trans call)
    exact next
  exfalso
  have size := RustM3.Slots.size state
  have most := s.slots.property
  have cap : s.cursor.val ≤ Usize.max := by scalar_tac
  have none_ : s.slots.val[s.cursor.val]? = none := List.getElem?_eq_none (by
    have : s.slots.val.length ≤ Usize.max := most
    omega)
  have long : ¬s.slots.val.length < Usize.max := by
    obtain ⟨tail,data⟩ := RustM3.Slots.data state
    have := congrArg List.length data
    simp only [List.length_append,List.length_reverse] at this
    omega
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α)
      s.slots.slice s.cursor =
      .ok (s.slots.val[s.cursor.val]?,s.slots.slice.set_opt s.cursor) := RustM3.update _ _
  unfold walk.Pending.push at call
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,edit,none_,
    RustM3.Slots.untouched] at call
  obtain ⟨v,push,_⟩ := returned call
  have grown := congrArg List.length (Host.pushedAny push)
  have cap : v.val.length ≤ Usize.max := v.property
  simp only [List.length_append,List.length_singleton] at grown
  omega

private theorem stack_popped {α : Type} {s t : walk.Pending α} {xs : List α} {x : Option α}
    (state : Stack s xs) (call : walk.Pending.pop s = .ok (x,t)) :
    (x = none ∧ xs = [] ∧ Stack t []) ∨ ∃ y ys, x = some y ∧ xs = y::ys ∧ Stack t ys := by
  cases xs with
  | nil =>
    cases Result.ok_injective (state.nil.symm.trans call)
    exact .inl ⟨rfl,rfl,state⟩
  | cons y ys =>
    obtain ⟨w,run,next⟩ := state.pop
    cases Result.ok_injective (run.symm.trans call)
    exact .inr ⟨y,ys,rfl,rfl,next⟩

private theorem opened_item {ps i} : Opened o (.Item ps i c :: ts) = Opened o ts := by
  funext r
  simp [Opened]

private theorem opened_close {b} :
    Opened o (.Close c p b :: ts) = fun r => Opened o ts r ∨ r = c.val := by
  funext r
  apply propext
  constructor
  · rintro (eq | ⟨c',p',b',hit,eq⟩)
    · exact .inl (.inl eq)
    · rcases List.mem_cons.mp hit with same | hit
      · cases same
        exact .inr eq
      · exact .inl (.inr ⟨c',p',b',hit,eq⟩)
  · rintro ((eq | ⟨c',p',b',hit,eq⟩) | eq)
    · exact .inl eq
    · exact .inr ⟨c',p',b',.tail _ hit,eq⟩
    · exact .inr ⟨c,p,b,.head _,eq⟩

/-- A group over a closed row list. -/
private theorem made_group {P : Nat → Prop} {b} (state : Sited S N P g m) (row : Row S N P g r)
    (call : rewrite.group g m r b = .ok (n,h,u)) :
    Step S N P g h u ∧ h.rows = g.rows ∧ Good S N P h n := by
  have capture {o} (make : rewrite.generated g m (.Capture r) o = .ok (n,h,u)) :
      Step S N P g h u ∧ h.rows = g.rows ∧ Good S N P h n := by
    have made := made_generated state make
    exact ⟨made.toStep,made.rows,made.good nofun (fine_row row).1⟩
  unfold rewrite.group at call
  split at call
  · have made := made_generated state call
    exact ⟨made.toStep,made.rows,made.good nofun (fine_row row).2⟩
  obtain ⟨s,_,call⟩ := returned call
  obtain ⟨empty,_,call⟩ := returned call
  split at call
  · have made := made_generated state call
    exact ⟨made.toStep,made.rows,made.good nofun (fine_leaf rfl rfl)⟩
  obtain ⟨one,lone,call⟩ := returned call
  cases one with
  | none => exact capture call
  | some x =>
    dsimp only at call
    obtain ⟨e,_,call⟩ := returned call
    obtain ⟨b1,_,call⟩ := returned call
    split at call
    · exact capture call
    · cases Result.ok_injective call
      obtain ⟨v,read,mem⟩ := only_read lone
      obtain ⟨_,w,at_,good⟩ := row
      cases Option.some.inj (read.symm.trans at_)
      exact ⟨.refl state,rfl,good _ mem⟩

private theorem emitted {self out : katlang_kernel.rewrite.Builder} {kind : graph.PatternKind} {own : Bool}
    (work : Stack self.work ts) (F : Fill S N O g0 o ts g m) (here : Opened o ts p.val)
    (outer : ∀ r, O r → r < g0.rows.val.length)
    (call : katlang_kernel.rewrite.Builder.emit self g m kind own p = .ok (out,h,u)) :
    ∃ ts', Stack out.work ts' ∧ Fill S N O g0 o ts' h u := by
  have nested {ps : graph.Patterns} {b : Bool} {c1 : graph.Rows} {g1 : graph.Graph}
      {w1 w2 : walk.Pending rewrite.Step}
      (bundle : graph.Graph.bundle g (alloc.vec.Vec.new graph.Node) = .ok (c1,g1))
      (one : walk.Pending.push self.work (.Close c1 p b) = .ok w1)
      (two : walk.Pending.push w1 (.Item ps 0#usize c1) = .ok w2) :
      ∃ ts', Stack w2 ts' ∧ Fill S N O g0 o ts' g1 m := by
    refine ⟨_,stack_pushed (stack_pushed work one) two,(F.open here outer bundle).item ?_⟩
    rw [opened_close]
    exact .inr rfl
  unfold katlang_kernel.rewrite.Builder.emit at call
  cases kind with
  | Number | Text | Boolean =>
    cases Result.ok_injective call
    exact ⟨ts,work,F⟩
  | Sequence ps | List ps | Unpack ps =>
    dsimp only at call
    obtain ⟨⟨c1,g1⟩,bundle,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨w1,one,call⟩ := returned call
    obtain ⟨w2,two,call⟩ := returned call
    cases Result.ok_injective call
    exact nested bundle one two
  | Bind b =>
    dsimp only at call
    obtain ⟨slot,_,call⟩ := returned call
    obtain ⟨src,_,call⟩ := returned call
    cases src with
    | none =>
      cases Result.ok_injective call
      exact ⟨ts,work,F⟩
    | some src =>
      dsimp only at call
      obtain ⟨⟨x,g1,m1⟩,make,call⟩ := returned call
      simp only [uncurry_apply_pair] at call
      have one := made_generated F.placed make
      have good := one.good nofun (fine_leaf rfl rfl)
      have F1 := F.step one.toStep one.rows
      obtain ⟨b1,_,call⟩ := returned call
      obtain ⟨⟨g2,m2,y⟩,spread,call⟩ := returned call
      simp only [uncurry_apply_pair] at call
      have next : Fill S N O g0 o ts g2 m2 ∧ Good S N (Both O o ts) g2 y := by
        have wrapped {g2 m2 y} {w : overlay.Origin}
            (make : rewrite.generated g1 m1 (.Spread x none) w = .ok (y,g2,m2)) :
            Fill S N O g0 o ts g2 m2 ∧ Good S N (Both O o ts) g2 y := by
          have two := made_generated F1.placed make
          exact ⟨F1.step two.toStep two.rows,two.good nofun (fine_one rfl rfl good)⟩
        split at spread
        · split at spread
          · obtain ⟨⟨a,b,d⟩,make,spread⟩ := returned spread
            cases Result.ok_injective spread
            exact wrapped make
          · obtain ⟨b2,_,spread⟩ := returned spread
            split at spread
            · obtain ⟨⟨a,b,d⟩,make,spread⟩ := returned spread
              cases Result.ok_injective spread
              exact wrapped make
            · cases Result.ok_injective spread
              exact ⟨F1,good⟩
        · cases Result.ok_injective spread
          exact ⟨F1,good⟩
      obtain ⟨g3,put,call⟩ := returned call
      cases Result.ok_injective call
      exact ⟨ts,work,next.1.put here next.2 put⟩

private theorem part_loop {ps : graph.Patterns} {last : Usize}
    (outer : ∀ r, O r → r < g0.rows.val.length) : ∀ (self : katlang_kernel.rewrite.Builder) g m ts,
    Stack self.work ts → Fill S N O g0 o ts g m →
      Returns (fun q => Stack q.2.2.2.1 [] ∧ Fill S N O g0 o [] q.2.2.2.2.2.1 q.2.2.2.2.2.2)
        (katlang_kernel.rewrite.Builder.part_loop self g m ps last) := by
  apply katlang_kernel.rewrite.Builder.part_loop.fixpoint_induct ps last
    (motive := fun loop => ∀ (self : katlang_kernel.rewrite.Builder) g m ts, Stack self.work ts →
      Fill S N O g0 o ts g m →
        Returns (fun q => Stack q.2.2.2.1 [] ∧ Fill S N O g0 o [] q.2.2.2.2.2.1 q.2.2.2.2.2.2)
          (loop self g m))
  · frame_admissible
  intro loop ih self g m ts work F
  dsimp only
  intro q call
  obtain ⟨⟨x,w⟩,pop,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  rcases stack_popped work pop with ⟨rfl,rfl,rest⟩ | ⟨y,ys,rfl,rfl,rest⟩
  · cases Result.ok_injective call
    exact ⟨rest,F⟩
  cases y with
  | Item list i parent =>
    obtain ⟨here,F⟩ := F.rest
    have next {kind : graph.PatternKind} {own : Bool} {w2 : walk.Pending rewrite.Step} {i1 : Usize}
        (push : walk.Pending.push w (.Item list i1 parent) = .ok w2)
        (call : (do
          let (self1,arena1,map1) ←
            katlang_kernel.rewrite.Builder.emit { self with work := w2 } g m kind own parent
          loop self1 arena1 map1) = .ok q) :
        Stack q.2.2.2.1 [] ∧ Fill S N O g0 o [] q.2.2.2.2.2.1 q.2.2.2.2.2.2 := by
      obtain ⟨⟨b1,g1,m1⟩,emit,call⟩ := returned call
      dsimp only at call
      have here' : Opened o (.Item list i1 parent :: ys) parent.val := by
        rw [opened_item]
        exact here
      obtain ⟨ts',work',F'⟩ := emitted (self := { self with work := w2 }) (stack_pushed rest push)
        (F.item here) here' outer emit
      exact ih b1 g1 m1 ts' work' F' q call
    have skip (call : loop { self with work := w } g m = .ok q) :
        Stack q.2.2.2.1 [] ∧ Fill S N O g0 o [] q.2.2.2.2.2.1 q.2.2.2.2.2.2 :=
      ih { self with work := w } g m ys rest F q call
    dsimp only at call
    split at call
    · obtain ⟨s,_,call⟩ := returned call
      obtain ⟨p1,_,call⟩ := returned call
      cases p1 with
      | none => exact skip call
      | some p1 =>
        dsimp only at call
        obtain ⟨i1,_,call⟩ := returned call
        obtain ⟨w2,push,call⟩ := returned call
        split at call
        · exact next push call
        · exact next push call
    · split at call
      · obtain ⟨s,_,call⟩ := returned call
        obtain ⟨p1,_,call⟩ := returned call
        cases p1 with
        | none => exact skip call
        | some p1 =>
          dsimp only at call
          obtain ⟨i1,_,call⟩ := returned call
          obtain ⟨w2,push,call⟩ := returned call
          split at call
          · exact next push call
          · exact next push call
      · exact skip call
  | Close c p b =>
    dsimp only at call
    obtain ⟨here,F,row⟩ := F.close
    obtain ⟨⟨z,g1,m1⟩,group,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨g2,put,call⟩ := returned call
    obtain ⟨step,rows,good⟩ := made_group F.placed row group
    exact ih _ g2 m1 ys rest ((F.step step rows).put here good put) q call

theorem made_part {self out : katlang_kernel.rewrite.Builder} {ps : graph.Patterns} {first last : Usize}
    (P : Sited S N O g m) (work : Stack self.work [])
    (call : katlang_kernel.rewrite.Builder.part self g m ps first last = .ok (r,out,h,u)) :
    Stack out.work [] ∧ Laid S N O g r h u := by
  unfold katlang_kernel.rewrite.Builder.part at call
  obtain ⟨⟨o,g1⟩,bundle,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨w,push,call⟩ := returned call
  obtain ⟨⟨a,b,e,w1,c,g2,m2⟩,loop,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  cases Result.ok_injective call
  obtain ⟨step,num,rows,_⟩ := made_row P bundle
  have all : Both O r [] = fun i => O i ∨ i = r.val := by
    funext i
    simp [Both,Opened]
  have start : Fill S N O g r [] g1 m := by
    refine ⟨step.longer,step.bodies,P.move step.grows ?_ ?_,trivial,?_,?_⟩
    · rw [all]
      rintro i (out | rfl)
      · exact .inl out
      · exact .inr num.ge
    · rw [all]
      have size : g1.rows.val.length = g.rows.val.length + 1 := by simp [rows]
      rintro i (out | rfl)
      · have := P.opened i out
        omega
      · omega
    · rintro i (rfl | ⟨_,_,_,bad,_⟩)
      · exact num.ge
      · cases bad
    · rintro i (rfl | ⟨_,_,_,bad,_⟩)
      · refine ⟨alloc.vec.Vec.new graph.Node,?_,by simp⟩
        rw [rows,num]
        simp
      · cases bad
  obtain ⟨work,F⟩ := part_loop P.opened _ _ _ _ (stack_pushed work push) (start.item (.inl rfl)) _
    loop
  refine ⟨work,F.grows,F.bodies,F.late _ (.inl rfl),all ▸ F.placed,?_⟩
  have := F.items _ (.inl rfl)
  rw [all] at this
  exact this

/-- A finished builder returns a closed row list of good expressions. -/
theorem made_build {self out : katlang_kernel.rewrite.Builder} {ps : graph.Patterns} (P : Sited S N O g m)
    (work : Stack self.work []) (call : katlang_kernel.rewrite.Builder.build self g m ps = .ok (r,out,h,u)) :
    Step S N O g h u ∧ Row S N O h r := by
  unfold katlang_kernel.rewrite.Builder.build at call
  obtain ⟨s,_,call⟩ := returned call
  exact (made_part P work call).2.closed P

end RustM4.Configured.SourceKeeping
