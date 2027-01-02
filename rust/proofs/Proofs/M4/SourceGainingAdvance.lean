import Proofs.M4.SourceGainingTrip
import Proofs.M4.SourceScheduledReportsAdvance

/-! Every step of the detection walk returns and leaves less to do. -/

namespace RustM4.Configured.SourceGaining

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledSettlement SourceScheduledResolution SourceScheduledReports

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g p : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {u : overlay.Map}
  {z : budget.Meter} {i : graph.Instance} {n : graph.Node}
  {Fit : katlang_kernel.«structure».gain.Gains → Prop} {y : katlang_kernel.reports.detection.State}
  {o : reports.Reports} {bs ns : List Nat} {xs : List reports.detection.Step}

private theorem visited (c : Course g p s f u z Fit) (low : i.val < g.bodies.val.length) :
    scope.deferred.Scopes.examined s i ⦃ _ => True ⦄ := by
  unfold scope.deferred.Scopes.examined
  refine via _ (level_runs c.ground low) (fun l _ => ?_)
  choices

private theorem fees_cons (i : Nat) (bs : List Nat) :
    ((i::bs).map (fee g s)).sum = fee g s i + (bs.map (fee g s)).sum := by simp

/-- A fresh body waits with the blocks in its opens. -/
theorem enters (c : Course g p s f u z Fit) {x : scope.Inner}
    (t : Trip g p Fit y.seen y.gains o.imports bs ns) (h : Todo g s bs ns (.Enter x::xs))
    (stack : RustM4.Stack y.work xs) :
    katlang_kernel.reports.detection.State.step y p s f u (.Enter x) o
      ⦃ Later g p s Fit bs ns (efforts g s (.Enter x::xs)) ⦄ := by
  have here : x.body.val < g.bodies.val.length := h.valid _ List.mem_cons_self
  have gone := t.gone h stack
  unfold katlang_kernel.reports.detection.State.step
  dsimp only
  refine via _ (SourceChoosing.before_runs s x.body) (fun b _ => ?_)
  split
  · exact returns rfl gone
  refine via _ (visited c here) (fun b _ => ?_)
  split
  · exact returns rfl gone
  refine via _ (c.block here) (fun b _ => ?_)
  split
  case isFalse => exact returns rfl gone
  obtain ⟨fresh,w,put,yes,no⟩ := t.body c here
  rw [put,bind_ok]
  simp only [uncurry_apply_pair]
  split
  case isFalse miss =>
    rw [no miss]
    exact returns rfl gone
  case isTrue hit =>
  have t1 := yes hit
  have room := (t1.room c).1
  have wide : x.body.val < p.bodies.val.length := c.same.fixed.length ▸ here
  have places := h.places
  refine via _ (import_runs .Detection wide t.filed c.files) (fun o1 filed => ?_)
  have size := length_le (g := g) (s := s) xs
  simp only [breadths_cons] at places
  have one : breadth g s (.Enter x) = 1 := rfl
  have more : cap g s (x.body.val::bs) ns = fee g s x.body.val + cap g s bs ns := by
    unfold cap
    rw [fees_cons]
    omega
  refine via _ (stacked stack (.Check x.body) (by omega)) (fun w1 pile => ?_)
  refine via _ (c.opens_runs here) (fun v ok => ?_)
  obtain ⟨l,read,few,all⟩ := ok
  have pays : fee g s x.body.val = 1 + inner g s x.body.val + l.occurrences.val.length := by
    unfold fee
    rw [read]
    rfl
  refine via _ (entering_runs v (k := {y with work := w1, seen := w}) pile (by
    rw [List.length_cons]; omega)) (fun z ok => ?_)
  obtain ⟨same,pile⟩ := ok
  refine returns rfl ⟨x.body.val::bs,ns,_,?_,?_,pile,.inl (by rw [List.length_cons]; omega)⟩
  · rw [same]
    exact {t1 with filed := filed}
  · refine ⟨fun v hit => ?_,?_⟩
    · rcases List.mem_append.mp hit with new | old
      · obtain ⟨z,mem,rfl⟩ := List.mem_map.mp new
        exact all z mem
      · rcases List.mem_cons.mp old with rfl | old
        · exact here
        · exact h.valid v (List.mem_cons_of_mem _ old)
    · rw [breadths_append,(entering _).1,breadths_cons,more]
      have : breadth g s (.Check x.body) = 1 + inner g s x.body.val := rfl
      have := over_le (v.val.map reports.detection.Step.Enter ++ .Check x.body :: xs)
      omega

/-- A fresh expression waits with at most four steps. -/
theorem visits (c : Course g p s f u z Fit)
    (t : Trip g p Fit y.seen y.gains o.imports bs ns) (h : Todo g s bs ns (.Visit n::xs))
    (stack : RustM4.Stack y.work xs) :
    katlang_kernel.reports.detection.State.step y p s f u (.Visit n) o
      ⦃ Later g p s Fit bs ns (efforts g s (.Visit n::xs)) ⦄ := by
  have here : SourceScheduledResolution.Whole g n := h.valid _ List.mem_cons_self
  have gone := t.gone h stack
  unfold katlang_kernel.reports.detection.State.step
  dsimp only
  obtain ⟨fresh,w,put,yes,no⟩ := t.node c here.written.low
  rw [put,bind_ok]
  simp only [uncurry_apply_pair]
  split
  case isFalse miss =>
    rw [no miss]
    exact returns rfl gone
  case isTrue hit =>
  have t1 := yes hit
  have room := (t1.room c).1
  have places := h.places
  have size := length_le (g := g) (s := s) xs
  simp only [breadths_cons] at places
  have one : breadth g s (.Visit n) = 1 := rfl
  have more : cap g s bs (n.val::ns) = 4 + cap g s bs ns := by
    unfold cap
    rw [List.length_cons]
    omega
  obtain ⟨z,run,same,table,fit,_,ys,pile,all,few⟩ := finishes
    (c.expression (y := {y with seen := w}) t.fit here stack (by omega) o)
  refine returns run ⟨bs,n.val::ns,_,?_,?_,pile,.inl (by rw [List.length_cons]; omega)⟩
  · rw [table,same]
    exact t1.gains fit
  · refine ⟨fun v hit => ?_,?_⟩
    · rcases List.mem_append.mp hit with new | old
      · exact all v new
      · exact h.valid v (List.mem_cons_of_mem _ old)
    · rw [breadths_append,more]
      have := over_le (ys ++ xs)
      omega

/-- The next element of a list waits above the rest of the list. -/
private theorem moves (c : Course g p s f u z Fit) {a b : reports.detection.Step} {m : graph.Node}
    (t : Trip g p Fit y.seen y.gains o.imports bs ns) (h : Todo g s bs ns (a::xs))
    (stack : RustM4.Stack y.work xs) (top : over (a::xs) = 1) (one : breadth g s a = 1)
    (two : breadth g s b = 1) (valid : Valid g b) (inside : SourceScheduledResolution.Whole g m)
    (less : effort g s b + 1 < effort g s a) :
    (do let w ← walk.Pending.push y.work b
        let w1 ← walk.Pending.push w (.Visit m)
        ok (({y with work := w1} : katlang_kernel.reports.detection.State),o))
      ⦃ Later g p s Fit bs ns (efforts g s (a::xs)) ⦄ := by
  have room := (t.room c).1
  have places := h.places
  have size := length_le (g := g) (s := s) xs
  simp only [breadths_cons] at places
  refine via _ (stacked stack b (by omega)) (fun w pile => ?_)
  refine via _ (stacked pile (.Visit m) (by rw [List.length_cons]; omega)) (fun w1 pile => ?_)
  refine returns rfl ⟨bs,ns,_,t,⟨fun v hit => ?_,?_⟩,pile,.inr ⟨rfl,?_⟩⟩
  · simp only [List.mem_cons] at hit
    rcases hit with rfl | rfl | old
    · exact inside
    · exact valid
    · exact h.valid v (List.mem_cons_of_mem _ old)
  · simp only [breadths_cons]
    have : over (.Visit m::b::xs) = 0 := rfl
    have : breadth g s (.Visit m) = 1 := rfl
    omega
  · simp only [efforts_cons]
    have : effort g s (.Visit m) = 1 := rfl
    omega

private theorem raised (i : Usize) (low : i.val < Usize.max) :
    (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
  have : (1#usize : Usize).val = 1 := rfl
  have := RustM3.add_val i 1#usize
  omega

theorem follows (c : Course g p s f u z Fit) {k : Usize}
    (t : Trip g p Fit y.seen y.gains o.imports bs ns) (h : Todo g s bs ns (.Children n k::xs))
    (stack : RustM4.Stack y.work xs) :
    katlang_kernel.reports.detection.State.step y p s f u (.Children n k) o
      ⦃ Later g p s Fit bs ns (efforts g s (.Children n k::xs)) ⦄ := by
  have here : SourceScheduledResolution.Whole g n := h.valid _ List.mem_cons_self
  unfold katlang_kernel.reports.detection.State.step
  dsimp only
  refine via _ (c.expr here.written) (fun e ok => ?_)
  obtain ⟨es,parts⟩ := here.parts ok.1
  refine via _ (SourceChoosing.child_runs (c.children _ parts) k) (fun o1 eq => ?_)
  cases o1 with
  | none => exact returns rfl (t.gone h stack)
  | some q =>
    obtain ⟨m,q⟩ := q
    have at_ := eq.symm
    simp only [Option.map_some] at at_
    obtain ⟨z,mem,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? at_)
    have inside := here.child ok.1 parts mem
    have small : k.val < Usize.max := by
      have := (List.getElem?_eq_some_iff.mp at_).choose
      rw [List.length_map] at this
      exact this.trans (c.few _ parts)
    dsimp only
    simp only [lift,bind_ok]
    refine moves c t h stack rfl rfl rfl here inside ?_
    simp only [effort,raised k small]
    omega

theorem passes (c : Course g p s f u z Fit) {r : graph.Rows} {k : Usize}
    (t : Trip g p Fit y.seen y.gains o.imports bs ns) (h : Todo g s bs ns (.Arguments r k::xs))
    (stack : RustM4.Stack y.work xs) :
    katlang_kernel.reports.detection.State.step y p s f u (.Arguments r k) o
      ⦃ Later g p s Fit bs ns (efforts g s (.Arguments r k::xs)) ⦄ := by
  have here : Valid g (.Arguments r k) := h.valid _ List.mem_cons_self
  obtain ⟨v,row,all⟩ := here
  have read := ahead c.tables row
  unfold katlang_kernel.reports.detection.State.step
  dsimp only
  have items : graph.Graph.bundle_items p r = .ok (alloc.vec.Vec.deref v) := by
    simp [graph.Graph.bundle_items,fetch,deref_val,read]
  rw [items,bind_ok,fetch,bind_ok,deref_val]
  cases at_ : v.val[k.val]? with
  | none => exact returns rfl (t.gone h stack)
  | some m =>
    have small : k.val < Usize.max :=
      (List.getElem?_eq_some_iff.mp at_).choose.trans_le v.property
    dsimp only
    simp only [lift,bind_ok]
    refine moves c t h stack rfl rfl rfl ⟨v,row,all⟩ (all m (List.mem_of_getElem? at_)) ?_
    simp only [effort,raised k small]
    omega

end RustM4.Configured.SourceGaining
