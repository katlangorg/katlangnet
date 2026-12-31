import Proofs.M4.SourceScheduledSettlementEndpoint
import Proofs.M4.SourceScheduledSettlementSteps

/-! Settle the extent, the link, the endpoint and the surface of one lone
row. The four choices record at most three waits. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {c : «structure».solve.Changes} {past : Nat × Nat} {d k cap top : Nat}

theorem known_runs (q : Ground g s d) (h : Held g f) {n : graph.Node} (at_ : Written g n) :
    «structure».Facts.known f g n ⦃ o => Within g o ⦄ := by
  have selected : ∀ r : «structure».Reference, Refers g r → (do
      let o ← «structure».Resolution.member r.resolution
      match o with
      | none => .ok none
      | some m => do
        let p ← graph.Graph.property g m
        .ok (some p.body)) ⦃ o => Within g o ⦄ := by
    intro r good
    step with member_of _ good.resolution as ⟨o,low⟩
    cases o with
    | none => ends trivial
    | some m =>
      step with property_runs q (low m rfl) as ⟨p,inside⟩
      ends inside
  unfold «structure».Facts.known
  step with reference_runs h at_ as ⟨r,_,good⟩
  step with expr_runs at_ as ⟨e,_,sound⟩
  cases t : e.term <;> rw [t] at sound <;> try ends trivial
  case Read k => exact selected r good
  case Grace m a b =>
    step with reference_runs h sound as ⟨r',_,good'⟩
    exact selected r' good'
  case Block i => ends sound
  case Dot m k x o c =>
    cases o with
    | some _ => ends trivial
    | none =>
      have route := good.route
      cases eq : r.route <;> rw [eq] at route <;> try ends trivial
      step with property_runs q route as ⟨p,inside⟩
      ends inside

/-- Where a static path stops, with the step that is still open. -/
def Stopped (g : graph.Graph) (o : Option «structure».Stop) : Prop :=
  ∀ x, o = some x → x.body.val < g.bodies.val.length ∧ ∀ n, x.step = some n → Written g n

private theorem stop_loop (q : Ground g s d) (h : Held g f) : ∀ m (n : graph.Node)
    (o : Option graph.Node), m ≤ 1024 → Tall g m n → (∀ x, o = some x → Written g x) →
    «structure».queries.Facts.stop_loop n f g o ⦃ r => Stopped g r ⦄ := by
  intro m
  induction m with
  | zero => intro n _ _ t; cases t
  | succ m ih =>
    intro n o le t given
    have whole : Written g n := t.weaken le
    rw [«structure».queries.Facts.stop_loop.eq_def]
    step with known_runs q h whole as ⟨r,low⟩
    cases r with
    | some b => ends (by rintro x ⟨⟩; exact ⟨low,given⟩)
    | none =>
      obtain ⟨e,read,_⟩ := whole.sound
      rw [(Admit.expr_iff ..).mpr read,bind_ok]
      cases eq : e.term
      case Dot r k y p c =>
        cases p with
        | some _ => ends (by rintro x ⟨⟩)
        | none =>
          step with plain_tall (by omega) (receiver_tall t read eq) as ⟨a,down⟩
          exact ih a (some n) (by omega) down (by rintro x ⟨⟩; exact whole)
      all_goals ends (by rintro x ⟨⟩)

theorem stop_runs (q : Ground g s d) (h : Held g f) {n : graph.Node} (at_ : Written g n) :
    «structure».queries.Facts.stop f g n ⦃ r => Stopped g r ⦄ := by
  unfold «structure».queries.Facts.stop
  step with plain_runs at_ as ⟨m,ok⟩
  exact stop_loop q h 1024 m none le_rfl ok (by simp)

theorem only_runs {r : graph.Rows} (low : r.val < g.rows.val.length) :
    graph.Graph.only g r ⦃ _o => True ⦄ := by
  obtain ⟨x,run⟩ := SourceScheduledTables.only_halts low
  exact returns run trivial

theorem referenced_runs (q : Ground g s d) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) :
    «structure».queries.Facts.member_reference f g i ⦃ _o => True ⦄ := by
  unfold «structure».queries.Facts.member_reference
  step with body_runs q inside as ⟨a,_,out⟩
  step with only_runs out as ⟨o⟩
  cases o with
  | none => ends trivial
  | some _ =>
    simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte]
    step with summary_runs h inside as ⟨x,_,good⟩
    cases row : x.row with
    | none => ends trivial
    | some n =>
      dsimp only
      step with expr_runs (good.row n row) as ⟨e,_,sound⟩
      cases t : e.term <;> rw [t] at sound <;> try ends trivial
      dsimp only
      step with path_head_runs sound.1 as ⟨m,at_⟩
      step with expr_runs at_ as ⟨e',_,_⟩
      cases e'.term <;> try ends trivial
      · dsimp only
        step with reference_runs h at_ as ⟨r,_,_⟩
        cases r.resolution <;> try ends trivial
        all_goals
          dsimp only
          step with reference_runs h sound.1 as ⟨r',_,_⟩
          split
          · ends trivial
          · cases r'.receiver <;> ends trivial
      · dsimp only
        step with reference_runs h sound.1 as ⟨r',_,_⟩
        split
        · ends trivial
        · cases r'.receiver <;> ends trivial

theorem runtime_runs (q : Ground g s d) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) (n : graph.Node) :
    «structure».queries.Facts.runtime_link f g i n ⦃ l => Linked g l ⦄ := by
  unfold «structure».queries.Facts.runtime_link
  step with referenced_runs q h inside as ⟨o⟩
  cases o with
  | none => ends trivial
  | some b =>
    dsimp only
    split
    · step with summary_runs h inside as ⟨x⟩
      cases x.extent <;> ends trivial
    · ends trivial

theorem successor_runs (q : Ground g s d) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) {n : graph.Node} (at_ : Written g n) :
    «structure».queries.Facts.successor f g i n ⦃ l => Linked g l ⦄ := by
  unfold «structure».queries.Facts.successor
  step with summary_runs h inside as ⟨x⟩
  split
  · step with expr_runs at_ as ⟨e⟩
    cases e.term <;> try ends trivial
    dsimp only
    split <;> ends trivial
  step with known_runs q h at_ as ⟨o,low⟩
  cases o with
  | some t => ends low
  | none =>
    dsimp only
    step with reference_runs h at_ as ⟨r,_,good⟩
    step with expr_runs at_ as ⟨e⟩
    refine via (fun _ => True) ?_ (fun b _ => ?_)
    · cases e.term <;> ends trivial
    split
    · have route := good.route
      cases eq : r.route <;> rw [eq] at route <;> try ends trivial
      · step with property_runs q route as ⟨p,low'⟩
        ends low'
      · next m w => cases w <;> cases m <;> first | ends trivial | exact runtime_runs q h inside n
      · next m => cases m <;> first | ends trivial | exact runtime_runs q h inside n
    · have found := good.resolution
      cases eq : r.resolution <;> rw [eq] at found <;> try ends trivial
      all_goals
        step with property_runs q found as ⟨p,low'⟩
        ends low'

theorem alternatives_runs (q : Ground g s d) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) {n : graph.Node} (at_ : Written g n)
    (fuel : Fuel g past cap top f c (k+1)) :
    «structure».queries.Facts.cycle_alternatives f g i n c ⦃ e z => Ended g e ∧
      Fuel g past cap top f z k ⦄ := by
  have all := fuel.weaken (Nat.le_succ k)
  unfold «structure».queries.Facts.cycle_alternatives
  step with successor_runs q h inside at_ as ⟨l,ok⟩
  cases l <;> try ends ⟨trivial,all⟩
  · ends ⟨inside,all⟩
  · ends ⟨inside,all⟩
  · next t =>
    step with summary_runs h ok as ⟨x⟩
    cases x.endpoint <;> try ends ⟨trivial,all⟩
    · dsimp only
      step with wait_runs fuel ok as ⟨z,left⟩
      ends ⟨trivial,left⟩
    all_goals ends ⟨inside,all⟩

theorem destination_runs (q : Ground g s d) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) {n : graph.Node} (at_ : Written g n) (form : Bool)
    (fuel : Fuel g past cap top f c (k+1)) :
    «structure».queries.Facts.destination f g i n form c ⦃ e z => Ended g e ∧
      Fuel g past cap top f z k ⦄ := by
  have all := fuel.weaken (Nat.le_succ k)
  unfold «structure».queries.Facts.destination
  step with summary_runs h inside as ⟨x,_,good⟩
  have link := good.link
  cases form
  · simp only [Bool.false_eq_true,↓reduceIte]
    cases eq : x.link <;> rw [eq] at link <;> try ends ⟨inside,all⟩
    · exact alternatives_runs q h inside at_ fuel
    · step with summary_runs h link as ⟨y,_,good'⟩
      have last := good'.endpoint
      cases eq' : y.endpoint <;> rw [eq'] at last <;> try ends ⟨last,all⟩
      · dsimp only
        step with wait_runs fuel link as ⟨z,left⟩
        ends ⟨trivial,left⟩
  · simp only [↓reduceIte]
    split
    · ends ⟨inside,all⟩
    cases x.guard <;> try ends ⟨trivial,all⟩
    dsimp only
    cases eq : x.link <;> rw [eq] at link <;> try ends ⟨inside,all⟩
    · ends ⟨trivial,all⟩
    · dsimp only
      step with summary_runs h link as ⟨y,_,good'⟩
      have last := good'.endpoint
      cases eq' : y.endpoint <;> rw [eq'] at last <;> try ends ⟨last,all⟩
      · dsimp only
        step with wait_runs fuel link as ⟨z,left⟩
        ends ⟨trivial,left⟩
      · ends ⟨link,all⟩

theorem extent_runs (q : Ground g s d) (h : Held g f) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) {n : graph.Node} (at_ : Written g n)
    (fuel : Fuel g past cap top f c (k+1)) :
    «structure».queries.Facts.extent f g i n c ⦃ _e z => Fuel g past cap top f z k ⦄ := by
  have all := fuel.weaken (Nat.le_succ k)
  unfold «structure».queries.Facts.extent
  step with stop_runs q h at_ as ⟨o,ok⟩
  cases o with
  | none =>
    dsimp only
    step with path_head_runs at_ as ⟨m,low⟩
    step with reference_runs h low as ⟨r⟩
    refine via (fun _ => True) ?_ (fun b _ => ?_)
    · cases r.resolution <;> ends trivial
    split <;> ends all
  | some x =>
    obtain ⟨low,step_⟩ := ok x rfl
    dsimp only
    step with summary_runs h inside as ⟨y⟩
    split
    · ends all
    split
    · step with summary_runs h low as ⟨z⟩
      cases z.extent <;> try ends all
      · dsimp only
        step with wait_runs fuel low as ⟨w,left⟩
        ends left
      · dsimp only
        cases e : x.step with
        | none => ends all
        | some m =>
          dsimp only
          step with reference_runs h (step_ m e) as ⟨r⟩
          refine via (fun _ => True) ?_ (fun b _ => ?_)
          · cases r.route <;> ends trivial
          split <;> ends all
    · ends all

/-- One lone row, from its extent to its surface. -/
theorem transport_runs (q : Ground g s d) (h : Kept g past cap top (k+3) f c) {i : graph.Instance}
    (inside : i.val < g.bodies.val.length) (form : Bool) :
    «structure».queries.Facts.transport f g i form c ⦃ u z => Kept g past cap top k u z ⦄ := by
  unfold «structure».queries.Facts.transport
  step with summary_runs h.1 inside as ⟨x,_,good⟩
  cases row : x.row with
  | none => ends (h.weaken (by omega))
  | some n =>
    have at_ := good.row n row
    dsimp only
    refine via (fun _ => True) ?_ (fun b _ => via (fun r => Kept g past cap top (k+2) r.1 r.2) ?_ ?_)
    · cases x.extent <;> ends trivial
    · split
      · step with extent_runs q h.1 inside at_ h.2 as ⟨e,z,left⟩
        refine via (fun _ => True) ?_ (fun b _ => ?_)
        · cases e <;> ends trivial
        split
        · ends ⟨h.1,left⟩
        · step with edit_runs h.1 inside as ⟨y,back,_,ok,put⟩
          obtain ⟨one,same⟩ := put {y with extent := e} {ok with}
          ends ⟨one,(left.move same).keep rfl ⟨rfl,rfl⟩⟩
      · ends (h.weaken (by omega))
    rintro ⟨u,z⟩ kept
    dsimp only at kept ⊢
    step with summary_runs kept.1 inside as ⟨x,_,_⟩
    refine via (fun _ => True) ?_ (fun b _ => via (fun r => Kept g past cap top (k+2) r.1 r.2) ?_ ?_)
    · cases x.link <;> ends trivial
    · split
      · refine via (fun l => Linked g l) ?_ (fun l low => ?_)
        · split
          · ends trivial
          · split
            · exact successor_runs q kept.1 inside at_
            · ends trivial
        refine via (fun _ => True) ?_ (fun b _ => ?_)
        · cases l <;> ends trivial
        split
        · ends kept
        · step with edit_runs kept.1 inside as ⟨y,back,_,ok,put⟩
          obtain ⟨one,same⟩ := put {y with link := l} {ok with link := low}
          ends ⟨one,(kept.2.move same).keep rfl ⟨rfl,rfl⟩⟩
      · ends kept
    rintro ⟨u,z⟩ kept
    dsimp only at kept ⊢
    step with summary_runs kept.1 inside as ⟨x,_,_⟩
    refine via (fun _ => True) ?_ (fun b _ => via (fun r => Kept g past cap top (k+1) r.1 r.2) ?_ ?_)
    · cases x.endpoint <;> ends trivial
    · split
      · step with destination_runs q kept.1 inside at_ form kept.2 as ⟨e,z,low,left⟩
        refine via (fun _ => True) ?_ (fun b _ => ?_)
        · cases e <;> ends trivial
        split
        · ends ⟨kept.1,left⟩
        · step with endpoint_runs q ⟨kept.1,left⟩ inside at_ low as ⟨u,ok⟩
          ends ⟨ok.1,ok.2.keep rfl ⟨rfl,rfl⟩⟩
      · ends (kept.weaken (by omega))
    rintro ⟨u,z⟩ kept
    dsimp only at kept ⊢
    step with summary_runs kept.1 inside as ⟨x,_,_⟩
    refine via (fun _ => True) ?_ (fun b _ => ?_)
    · cases x.surface <;> ends trivial
    split
    · step with structural_runs kept.1 inside kept.2 as ⟨v,z,low,left⟩
      refine via (fun _ => True) ?_ (fun b _ => ?_)
      · cases v <;> ends trivial
      split
      · ends ⟨kept.1,left⟩
      · step with edit_runs kept.1 inside as ⟨y,back,_,ok,put⟩
        obtain ⟨one,same⟩ := put {y with surface := v} {ok with surface := low}
        ends ⟨one,(left.move same).keep rfl ⟨rfl,rfl⟩⟩
    · ends (kept.weaken (by omega))

end RustM4.Configured.SourceScheduledSettlement
