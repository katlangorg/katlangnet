import Proofs.M4.SourceScheduledRewritingBodies
import Proofs.M4.SourceScheduleMarkers

/-! The questions of the alias step. The facts name loaded expressions only,
so each question reads the same expressions in the longer program. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement Access.Root
open SourceScheduledResolution (truly)
open scoped SourceScheduledResolution

variable {b g h k : graph.Graph} {m u v : overlay.Map} {n o : graph.Node}
  {Q : Nat → overlay.Origin → Prop} {x y i r c j z e d : Nat} {s : signature.Selection}
  {sc : scope.Scopes} {f : «structure».Facts} {id : graph.Instance}

theorem expr_over (over : Under b g) (at_ : Written b n) :
    graph.Graph.expr g n ⦃ e => b.nodes.val[n.val]? = some e ∧ Sound b e.term ⦄ := by
  obtain ⟨e,read,sound⟩ := at_.sound
  exact returns ((Admit.expr_iff ..).mpr (over.read read)) ⟨read,sound⟩

theorem property_over (over : Under b g) (q : Ground b sc d) {m : graph.Member}
    (low : m.val < b.members.val.length) :
    graph.Graph.property g m ⦃ p => p.body.val < b.bodies.val.length ⦄ := by
  have same : graph.Graph.property g m = graph.Graph.property b m := by
    unfold graph.Graph.property
    rw [over.stable.members]
  rw [same]
  exact property_runs q low

private theorem plain_loop (over : Under b g) : ∀ h (n : graph.Node), h ≤ 1024 → Tall b h n →
    «structure».plain_loop g n ⦃ m => Tall b h m ⦄ := by
  intro h
  induction h with
  | zero => intro n _ t; cases t
  | succ h ih =>
    intro n le t
    have whole := t
    obtain ⟨e,read,_⟩ := t.sound le
    rw [«structure».plain_loop.eq_def,(Admit.expr_iff ..).mpr (over.read read),bind_ok]
    cases t with
    | intro read' grace _ _ _ _ =>
      cases Option.some.inj (read.symm.trans read')
      cases eq : e.term
      case Grace m a b =>
        obtain ⟨z,run,ok⟩ := finishes (ih m (by omega) (grace m a b eq))
        exact returns run (ok.weaken (Nat.le_succ h))
      all_goals exact returns rfl whole

theorem plain_over (over : Under b g) (at_ : Written b n) :
    «structure».plain g n ⦃ m => Written b m ⦄ := plain_loop over 1024 n le_rfl at_

private theorem head_loop (over : Under b g) (skip : Bool) : ∀ h (n : graph.Node), h ≤ 1024 →
    Tall b h n → «structure».queries.head_loop g skip n ⦃ m => Written b m ⦄ := by
  intro h
  induction h with
  | zero => intro n _ t; cases t
  | succ h ih =>
    intro n le t
    obtain ⟨e,read,_⟩ := t.sound le
    have whole : Written b n := t.weaken le
    rw [«structure».queries.head_loop.eq_def,(Admit.expr_iff ..).mpr (over.read read),bind_ok]
    cases eq : e.term
    case Dot m k x o c =>
      have down := receiver_tall t read eq
      cases o with
      | some _ => ends whole
      | none =>
        cases skip with
        | false => exact ih m (by omega) down
        | true =>
          simp only [↓reduceIte]
          refine via _ (plain_loop over h m (by omega) down) (fun z ok => ?_)
          exact ih z (by omega) ok
    all_goals exact returns rfl whole

theorem path_over (over : Under b g) (at_ : Written b n) :
    «structure».queries.path_head g n ⦃ m => Written b m ⦄ := by
  unfold «structure».queries.path_head «structure».queries.head
  refine via (fun m => Written b m) ?_ (fun m ok => head_loop over true 1024 m le_rfl ok)
  exact plain_over over at_

theorem known_over (over : Under b g) (q : Ground b sc d) (h : Held b f) (at_ : Written b n) :
    «structure».Facts.known f g n ⦃ o => Within b o ⦄ := by
  have selected : ∀ r : «structure».Reference, Refers b r → (do
      let o ← «structure».Resolution.member r.resolution
      match o with
      | none => .ok none
      | some m => do
        let p ← graph.Graph.property g m
        .ok (some p.body)) ⦃ o => Within b o ⦄ := by
    intro r good
    refine via _ (member_of _ good.resolution) (fun o low => ?_)
    cases o with
    | none => ends trivial
    | some m =>
      refine via _ (property_over over q (low m rfl)) (fun p inside => ?_)
      ends inside
  unfold «structure».Facts.known
  refine via _ (reference_runs h at_) (fun r good => ?_)
  refine via _ (expr_over over at_) (fun e sound => ?_)
  replace sound := sound.2
  replace good := good.2
  cases t : e.term <;> rw [t] at sound <;> try ends trivial
  case Read k => exact selected r good
  case Grace m a b =>
    refine via _ (reference_runs h sound) (fun r' good' => ?_)
    exact selected r' good'.2
  case Block i => ends sound
  case Dot m k x o c =>
    cases o with
    | some _ => ends trivial
    | none =>
      have route := good.route
      cases eq : r.route <;> rw [eq] at route <;> try ends trivial
      refine via _ (property_over over q route) (fun p inside => ?_)
      ends inside

private theorem referenced_over (over : Under b g) (inner : Inside g) (h : Held b f)
    (low : id.val < b.bodies.val.length) :
    «structure».queries.Facts.member_reference f g id ⦃ _o => True ⦄ := by
  unfold «structure».queries.Facts.member_reference
  have low' : id.val < g.bodies.val.length := by rw [over.count]; exact low
  rw [(Admit.body_iff ..).mpr (List.getElem?_eq_getElem low'),bind_ok]
  refine via _ (only_runs (inner.bodies _ (List.getElem_mem low')).2.1) (fun o _ => ?_)
  cases o with
  | none => ends trivial
  | some _ =>
    dsimp only
    refine via _ (summary_runs h low) (fun x good => ?_)
    cases row : x.row with
    | none => ends trivial
    | some n =>
      dsimp only
      refine via _ (expr_over over (good.2.row n row)) (fun e sound => ?_)
      replace sound := sound.2
      cases t : e.term <;> rw [t] at sound <;> try ends trivial
      dsimp only
      refine via _ (path_over over sound.1) (fun m at_ => ?_)
      refine via _ (truly (expr_over over at_)) (fun e' _ => ?_)
      cases e'.term <;> try ends trivial
      · dsimp only
        refine via _ (truly (reference_runs h at_)) (fun r _ => ?_)
        cases r.resolution <;> try ends trivial
        all_goals
          dsimp only
          refine via _ (truly (reference_runs h sound.1)) (fun r' _ => ?_)
          split
          · ends trivial
          · cases r'.receiver <;> ends trivial
      · dsimp only
        refine via _ (truly (reference_runs h sound.1)) (fun r' _ => ?_)
        split
        · ends trivial
        · cases r'.receiver <;> ends trivial

private theorem runtime_over (over : Under b g) (inner : Inside g) (h : Held b f)
    (low : id.val < b.bodies.val.length) (n : graph.Node) :
    «structure».queries.Facts.runtime_link f g id n ⦃ l => Linked b l ⦄ := by
  unfold «structure».queries.Facts.runtime_link
  refine via _ (referenced_over over inner h low) (fun o _ => ?_)
  cases o with
  | none => ends trivial
  | some b =>
    dsimp only
    split
    · refine via _ (truly (summary_runs h low)) (fun x _ => ?_)
      cases x.extent <;> ends trivial
    · ends trivial

theorem successor_over (over : Under b g) (inner : Inside g) (q : Ground b sc d) (h : Held b f)
    (low : id.val < b.bodies.val.length) (at_ : Written b n) :
    «structure».queries.Facts.successor f g id n ⦃ l => Linked b l ⦄ := by
  unfold «structure».queries.Facts.successor
  refine via _ (truly (summary_runs h low)) (fun x _ => ?_)
  split
  · refine via _ (truly (expr_over over at_)) (fun e _ => ?_)
    cases e.term <;> try ends trivial
    dsimp only
    split <;> ends trivial
  refine via _ (known_over over q h at_) (fun o low' => ?_)
  cases o with
  | some t => ends low'
  | none =>
    dsimp only
    refine via _ (reference_runs h at_) (fun r good => ?_)
    replace good := good.2
    refine via _ (truly (expr_over over at_)) (fun e _ => ?_)
    refine via (fun _ => True) ?_ (fun b _ => ?_)
    · cases e.term <;> ends trivial
    split
    · have route := good.route
      cases eq : r.route <;> rw [eq] at route <;> try ends trivial
      · refine via _ (property_over over q route) (fun p low'' => ?_)
        ends low''
      · next m w => cases w <;> cases m <;> first | ends trivial | exact runtime_over over inner h low n
      · next m => cases m <;> first | ends trivial | exact runtime_over over inner h low n
    · have found := good.resolution
      cases eq : r.resolution <;> rw [eq] at found <;> try ends trivial
      all_goals
        refine via _ (property_over over q found) (fun p low'' => ?_)
        ends low''

/-! ## Formation -/

private theorem markers (over : Under b g) (inner : Inside g) (q : Ground b sc d) (h : Held b f) :
    Schedule.Markers g f := by
  intro i t read _ _ n row
  have low : i.val < b.bodies.val.length := h.summaries ▸ (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨l,run,ok⟩ := finishes (successor_over over inner q h low
    ((h.summed t (List.mem_of_getElem? read)).row n row))
  refine ⟨l,run,?_⟩
  rintro j rfl
  have at_ : j.val < f.summaries.val.length := h.summaries.symm ▸ ok
  refine ⟨_,List.getElem?_eq_getElem at_,fun b' eq => ?_⟩
  have := (h.summed _ (List.getElem_mem at_)).endpoint
  rw [eq] at this
  exact h.summaries.symm ▸ this

private theorem marked (over : Under b g) (inner : Inside g) (q : Ground b sc d) (h : Held b f)
    (first : «structure».Link) : ∀ (at_ : graph.Instance) (next : «structure».Link)
      (seen : scope.Index Unit), at_.val < b.bodies.val.length → Linked b next →
      Returns (fun p => Ended b p.2) («structure».queries.Facts.recovered_marker_loop f g first at_
        next seen) := by
  apply «structure».queries.Facts.recovered_marker_loop.fixpoint_induct f g first
    (motive := fun loop => ∀ at_ next seen, at_.val < b.bodies.val.length → Linked b next →
      Returns (fun p => Ended b p.2) (loop at_ next seen))
  · frame_admissible
  intro loop ih at_ next seen low link w run
  obtain ⟨⟨fresh,seen'⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse => cases Result.ok_injective run; trivial
  cases next with
  | Pending => cases Result.ok_injective run; trivial
  | Calculation => cases Result.ok_injective run; exact low
  | Runtime _ => cases Result.ok_injective run; exact low
  | Target t =>
    dsimp only at run
    obtain ⟨s1,first1,run⟩ := returned run
    obtain ⟨s1',again,_,good⟩ := finishes (summary_runs h (i := t) link)
    cases Result.ok_injective (first1.symm.trans again)
    have bound := good.endpoint
    cases eq : s1.endpoint with
    | Pending => rw [eq] at run; cases Result.ok_injective run; trivial
    | Refused => rw [eq] at run; cases Result.ok_injective run; trivial
    | Runtime i => rw [eq] at run bound; cases Result.ok_injective run; exact bound
    | Body i =>
      rw [eq] at run bound
      dsimp only at run
      obtain ⟨s2,second,run⟩ := returned run
      obtain ⟨s2',again,_,good'⟩ := finishes (summary_runs h (i := i) bound)
      cases Result.ok_injective (second.symm.trans again)
      split at run
      case isFalse => cases Result.ok_injective run; exact bound
      split at run
      · cases Result.ok_injective run; exact bound
      cases row : s2.row with
      | none => rw [row] at run; cases Result.ok_injective run; exact bound
      | some n =>
        rw [row] at run
        dsimp only at run
        obtain ⟨l,step,run⟩ := returned run
        obtain ⟨l',again,ok⟩ := finishes (successor_over over inner q h (id := i) bound
          (good'.row n row))
        cases Result.ok_injective (step.symm.trans again)
        exact ih i l seen' bound ok w run

private theorem parameter_over (over : Under b g) (h : Held b f) (at_ : Written b n) :
    «structure».queries.Facts.parameter f g n ⦃ _b => True ⦄ := by
  unfold «structure».queries.Facts.parameter
  refine via _ (truly (expr_over over at_)) (fun e _ => ?_)
  refine via (fun _ => True) (by cases e.term <;> ends trivial) (fun c _ => ?_)
  split
  · ends trivial
  refine via _ (truly (reference_runs h at_)) (fun r _ => ?_)
  cases r.resolution <;> ends trivial

private theorem row_over (over : Under b g) (h : Held b f) (at_ : Written b n) (w : Bool) :
    «structure».queries.Facts.runtime_row f g n w ⦃ _b => True ⦄ := by
  unfold «structure».queries.Facts.runtime_row
  refine via _ (path_over over at_) (fun m low => ?_)
  refine via _ (parameter_over over h low) (fun c _ => ?_)
  split
  · ends trivial
  refine via _ (truly (expr_over over at_)) (fun e _ => ?_)
  cases e.term <;> try ends trivial
  dsimp only
  refine via _ (truly (expr_over over low)) (fun e' _ => ?_)
  refine via (fun _ => True) (by cases e'.term <;> ends trivial) (fun c' _ => ?_)
  refine via _ (truly (reference_runs h at_)) (fun r _ => ?_)
  choices

/-- The recorded and the late form of one alias. -/
theorem formation_over (over : Under b g) (inner : Inside g) (q : Ground b sc d) (h : Held b f)
    (low : id.val < b.bodies.val.length) :
    «structure».queries.Facts.formation f g id ⦃ _l e => Ended b e ⦄ := by
  unfold «structure».queries.Facts.formation
  obtain ⟨x,run,read,good⟩ := finishes (summary_runs h low)
  rw [run,bind_ok]
  split
  · exact returns rfl low
  have last : ∀ row, x.row = some row → (do
      let (l,b1) ← match x.link with
        | .Pending => .ok («structure».Link.Pending,true)
        | .Calculation => .ok («structure».Link.Calculation,false)
        | .Runtime _ => .ok (x.link,false)
        | .Target _ => .ok (x.link,false)
      let b2 ← «structure».queries.Facts.runtime_row f g row b1
      if b2 then .ok («structure».Link.Runtime row,«structure».Endpoint.Runtime id)
      else .ok (l,x.endpoint)) ⦃ _l e => Ended b e ⦄ := by
    intro row eq
    refine via (fun _ => True) (by cases x.link <;> ends trivial) (fun p _ => ?_)
    obtain ⟨l,w⟩ := p
    simp only [uncurry_apply_pair]
    refine via _ (row_over over h (good.row row eq) w) (fun c _ => ?_)
    split
    · exact returns rfl low
    · exact returns rfl good.endpoint
  split
  · rename_i held
    split
    · cases row : x.row with
      | none => exact returns rfl good.endpoint
      | some n =>
        dsimp only
        exact returns rfl good.endpoint
    · rename_i none
      cases row : x.row with
      | none => exact returns rfl good.endpoint
      | some n =>
        dsimp only
        obtain ⟨l,e,run⟩ := Schedule.marker_read (markers over inner q h) read held (by simpa using none) row
        refine returns (x := (l,e)) run ?_
        unfold «structure».queries.Facts.recovered_marker at run
        obtain ⟨l1,step,run⟩ := returned run
        obtain ⟨seen,_,run⟩ := returned run
        obtain ⟨l2,again,ok⟩ := finishes (successor_over over inner q h low (good.row n row))
        cases Result.ok_injective (step.symm.trans again)
        exact marked over inner q h l1 id l1 seen low ok _ run
  · cases row : x.row with
    | none => exact returns rfl good.endpoint
    | some n =>
      dsimp only
      split
      · exact returns rfl good.endpoint
      · exact last n row

end RustM4.Configured.SourceScheduledRewriting
