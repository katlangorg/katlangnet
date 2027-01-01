import Proofs.M4.SourceScheduledReportsStage
import Proofs.M4.SourceReplayingBegin

/-! The selection stage of a real program. It returns for every meter, and the later stages can read the
program and the selection that it leaves. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceSelecting
open SourceSealing SourceSettling
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (Elected detected_of)
open SourceScheduledReports (Choice Walkable)
open SourceAdmission.SourceBranches.Expansion.ParserJobs (source_parser_actions)

local infixl:65 (priority := high) " + " => HAdd.hAdd

/-- The stage with the planned functions. The text is that of `Schedule.Chosen`. -/
structure Decided (l : Loaded) (a : Analysis) (s : scope.Scopes) (f : «structure».Facts)
    (k : «structure».solve.Layers) (m : budget.Meter) (g : graph.Graph) (t : overlay.Map)
    (h : graph.Graph) (c : signature.Selection) (n : budget.Meter) : Prop
    extends Schedule.Mapped l a s f k m g t where
  chosen : (a.structural = none → planned.signature.complete g s f t a.selection m = .ok (h,c,n)) ∧
    (a.structural ≠ none → h = g ∧ c = a.selection ∧ n = m)

/-- The facts from other parts of the proof on which the assembly stands. -/
structure Assured : Prop where
  narrow : NarrowRoom
  few : FallbackRoom
  supplied : Supplied
  conclude : Concluding
  demand : Demanding
  beginning : Beginning
  keeping : Keeping
  grouping : Grouping

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts} {k : «structure».solve.Layers}
  {m n b z : budget.Meter} {g h p : graph.Graph} {t : overlay.Map} {c d : signature.Selection}

/-- An active source starts with an empty selection and without a structural refusal. -/
theorem starts_empty (input : Schedule.Input l) {old} (start : katlang_kernel.begin l = .ok (a,old,l.root)) :
    signature.Selection.empty = .ok a.selection ∧ a.structural = none := by
  obtain ⟨single,_,live⟩ := (source_parser_actions).documents
  obtain ⟨_,_,_,_,_,_,_,_,fit,legal,parse,root,load,image,_,active⟩ := input
  obtain ⟨_,_,_,_,opened',again,_⟩ :=
    SourceScheduledEntry.opened single.single live fit legal parse (by simp [root]) load image active
  cases Result.ok_injective (again.symm.trans start)
  exact ⟨opened'.choices,opened'.check⟩

theorem Decided.selects (state : Decided l a s f k m g t h c n) : signature.Selection.empty = .ok a.selection ∧
    planned.signature.complete g s f t a.selection m = .ok (h,c,n) := by
  obtain ⟨_,start⟩ := state.start
  obtain ⟨empty,sound⟩ := starts_empty state.input start
  exact ⟨empty,state.chosen.1 sound⟩

/-- The program that the selection reads names stored lists, rows and bodies. -/
theorem mapped_firm (q : Assured) (state : Schedule.Mapped l a s f k m g t) : Firm g := by
  by_cases clean : m.failure = none
  · exact (detected_inside q.narrow q.few state clean).bodies
  · obtain ⟨settled,x,_,_,rest⟩ := state
    obtain ⟨_,rfl⟩ := rest clean
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩,⟨_,start⟩,_⟩ := settled
    rw [(begin_fields start).1]
    exact edges.entries

/-- A failed meter skips the whole operation. -/
theorem failed_runs (bodies : Firm g) (start : signature.Selection.empty = .ok c) (bad : m.failure ≠ none) :
    planned.signature.complete g s f t c m ⦃ h d u => h = g ∧ u = m ∧ d.finished = false ∧ d.interrupted = none ⦄ := by
  have rest : Rested g t (fun _ => True) (fun _ => 0) c 0 0 := source_selection_rested start
  obtain ⟨c1,one,_⟩ := finishes (reopen_runs rest bodies)
  obtain ⟨_,_,_,idle,free⟩ := reopened_fields one
  unfold planned.signature.complete
  rw [one,bind_ok]
  cases f.settled with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    exact returns rfl ⟨rfl,rfl,idle,free⟩
  | true =>
    have stop : core.option.Option.is_some m.failure = true := by
      cases failed : m.failure with
      | none => exact absurd failed bad
      | some _ => rfl
    simp only [ite_true,stop]
    exact returns rfl ⟨rfl,rfl,idle,free⟩

/-- **The selection returns.** -/
theorem source_choice_runs (q : Assured) (state : Schedule.Mapped l a s f k m g t) :
    ∃ y, planned.signature.complete g s f t a.selection m = .ok y := by
  obtain ⟨_,start⟩ := state.start
  obtain ⟨empty,_⟩ := starts_empty state.input start
  by_cases clean : m.failure = none
  · obtain ⟨_,_,x⟩ := awaited q.narrow q.few q.supplied state clean
    obtain ⟨y,run,_⟩ := finishes (source_operation_runs q.conclude q.demand q.beginning q.keeping q.grouping x empty)
    exact ⟨y,run⟩
  · obtain ⟨y,run,_⟩ := finishes (failed_runs (s := s) (f := f) (t := t) (mapped_firm q state) empty clean)
    exact ⟨y,run⟩

/-- What a clean settlement gives the selection, and what the selection leaves. -/
theorem decided_clean (q : Assured) (state : Decided l a s f k m g t h c n) (clean : m.failure = none) :
    ∃ W D, Awaited g s f t (Placed s) W D 1342177280 m ∧ Operated g s f t (Placed s) W D 1342177280 m h c n := by
  obtain ⟨empty,run⟩ := state.selects
  obtain ⟨W,D,x⟩ := awaited q.narrow q.few q.supplied state.toMapped clean
  obtain ⟨⟨h',c',n'⟩,again,done⟩ := finishes (source_operation_runs q.conclude q.demand q.beginning q.keeping q.grouping
    x empty)
  cases Result.ok_injective (again.symm.trans run)
  exact ⟨W,D,x,done⟩

/-- After a failed settlement the selection read nothing. -/
theorem decided_failed (q : Assured) (state : Decided l a s f k m g t h c n) (bad : m.failure ≠ none) :
    h = g ∧ n = m ∧ c.finished = false ∧ c.interrupted = none := by
  obtain ⟨empty,run⟩ := state.selects
  obtain ⟨⟨h',c',n'⟩,again,done⟩ := finishes (failed_runs (s := s) (f := f) (t := t) (mapped_firm q state.toMapped)
    empty bad)
  cases Result.ok_injective (again.symm.trans run)
  exact done

/-! ### The program after the selection -/

/-- A selection adds parameter lists to the detected program `g`, and nothing else. A replay can
leave longer walks than the detection. -/
structure Widened (g h : graph.Graph) : Prop where
  program : h = {g with patterns := h.patterns}
  patterns : g.patterns.val <+: h.patterns.val
  few : h.patterns.val.length ≤ 671088650
  finite : ∀ v ∈ h.patterns.val, ∃ ys, Patterns.Expansion h v.val ys ∧ ys.length ≤ 1073741822
  stored : ∀ ps ∈ h.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern h p

theorem Operated.widened {R : graph.Node → Prop} {W D : graph.Instance → Nat} {T : Nat}
    (x : Operated g s f t R W D T m h c n) : Widened g h := by
  obtain ⟨ns,home⟩ := x.home
  refine ⟨x.adds.program,x.adds.patterns,x.most,home.shelf.finite,fun v mem p hit => ?_⟩
  obtain ⟨ys,full,_⟩ := home.shelf.finite v mem
  obtain ⟨names,place⟩ := home.names v mem p hit
  have kid := SourceScheduledRewriting.expansion_all full p (SourceScheduledRewriting.expansion_mem full p hit)
  refine ⟨?_,place⟩
  cases kind : p.kind <;> dsimp only
  · exact home.words _ (names _ (by simp [spelled,kind])).1
  all_goals first
    | exact home.words _ (names _ (by simp [spelled,kind])).1
    | exact kid _ (by simp [Patterns.child,kind])

/-- The detected program, when the selection was skipped. -/
theorem decided_widened (q : Assured) (state : Decided l a s f k m g t h c n) (clean : m.failure = none) :
    Widened g h := by
  obtain ⟨_,_,_,x⟩ := decided_clean q state clean
  exact x.widened

/-- On 64 bits the rewrite has room for its new nodes. -/
theorem Widened.arena (x : Widened g h) (wide : Usize.max ≠ 4294967295) (base : Schedule.Arena g)
    (cells : Host.Storage.cells g ≤ 9223372034707292160) : Schedule.Arena h := by
  have big := SourceScheduledRewriting.wide_max wide
  obtain ⟨ps,rfl⟩ : ∃ ps, h = {g with patterns := ps} := ⟨_,x.program⟩
  have few := x.few
  have grow := x.patterns.length_le
  refine ⟨?_,?_,base.chains,?_,fun e mem => ?_,base.rows,base.operands,x.stored⟩
  · have one : Host.Storage.cells g = g.bodies.val.length + g.levels.val.length + g.nodes.val.length +
      2*g.rows.val.length + 2*g.patterns.val.length := rfl
    have two : Host.Storage.cells {g with patterns := ps} = g.bodies.val.length + g.levels.val.length +
      g.nodes.val.length + 2*g.rows.val.length + 2*ps.val.length := rfl
    change ps.val.length ≤ _ at few
    omega
  · intro v mem
    obtain ⟨ys,full,short⟩ := x.finite v mem
    have := SourceScheduledRewriting.expansion_long full
    omega
  · intro y mem
    obtain ⟨one,two,three,four,five,six⟩ := base.bodies y mem
    exact ⟨one,two,lt_of_lt_of_le three grow,four,five,fun z hit =>
      ⟨(six z hit).1,lt_of_lt_of_le (six z hit).2 grow⟩⟩
  · have entry := base.terms e mem
    generalize e.term = u at entry ⊢
    cases entry with
    | hole => exact .hole
    | grace ok => exact .grace ok
    | ordinary ok => exact .ordinary ok

/-! ### The selection after the stage -/

private theorem seat (i : Nat) (small : i ≤ Usize.max) : ∃ j : Usize, j.val = i :=
  ⟨Usize.ofNatCore i (by
    have := Nat.two_pow_pos System.Platform.numBits
    simp [Usize.max,Usize.numBits] at small ⊢
    omega),rfl⟩

/-- The lists kept for the bodies from `i` on, against one bound for each body. -/
private theorem rows_sum {W : graph.Instance → Nat} {y : signature.System} (bound : ∀ (i : graph.Instance) v,
    y.rows.val[i.val]? = some v → v.val.length ≤ 4 * W i) : ∀ (vs : List (alloc.vec.Vec graph.Node)) (i : Nat),
    y.rows.val.drop i = vs → ∃ ids : List graph.Instance, ids.Nodup ∧ (∀ j ∈ ids, i ≤ j.val) ∧
      (vs.map fun v => v.val.length).sum ≤ 4 * (ids.map W).sum := by
  intro vs
  induction vs with
  | nil => exact fun _ _ => ⟨[],by simp,by simp,by simp⟩
  | cons v vs ih =>
    intro i rest
    obtain ⟨ids,once,above,sum⟩ := ih (i+1) (by rw [List.drop_add_one_eq_tail_drop,rest]; rfl)
    have read : y.rows.val[i]? = some v := by
      have := congrArg List.head? rest
      rwa [List.head?_drop] at this
    have low : i < y.rows.val.length := (List.getElem?_eq_some_iff.mp read).choose
    obtain ⟨j,at_⟩ : ∃ j : graph.Instance, j.val = i := seat i (by scalar_tac)
    refine ⟨j::ids,List.nodup_cons.mpr ⟨fun mem => ?_,once⟩,?_,?_⟩
    · have := above j mem
      omega
    · intro z mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact le_of_eq at_.symm
      · exact Nat.le_of_succ_le (above z mem)
    · have one := bound j v (by rw [at_]; exact read)
      simp only [List.map_cons,List.sum_cons]
      omega

/-- What the rewrite reads of a selection. -/
theorem Lasting.elected {R : graph.Node → Prop} {W : graph.Instance → Nat} (x : Lasting h s t R W c)
    (total : ∀ xs : List graph.Instance, xs.Nodup → (xs.map W).sum ≤ 134217728) : Elected h c := by
  have fit := x.good.system
  obtain ⟨_,full⟩ := x.bundles
  refine ⟨x.once,fun i mem => (x.order i mem).1,fit.uses,fit.signatures,fit.rows,?_,?_,fit.callees,
    fun u mem d ask => (x.neat u mem).2 d ask,fun k' known => fit.known _ known,fun ps known => fit.known _ known,
    fun y mem => (x.good.answers y mem).2,fun y mem => ⟨(x.plans y mem).1,(x.plans y mem).2.1⟩,x.forms,
    full.keys,full.size.symm⟩
  · intro v mem n' hit
    obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨j,at_⟩ : ∃ j : graph.Instance, j.val = i := seat i (by scalar_tac)
    obtain ⟨_,tree⟩ := (x.filed j _ (by rw [at_]; exact List.getElem?_eq_getElem low)).1 n' hit
    exact tree.kept.1
  · obtain ⟨ids,once,_,sum⟩ := rows_sum (fun i v read => (x.filed i v read).2) c.system.rows.val 0 (by simp)
    have := total ids once
    omega

/-- What the reports read of a selection. -/
theorem Lasting.choice {R : graph.Node → Prop} {W : graph.Instance → Nat} (x : Lasting h s t R W c) : Choice h c := by
  have fit := x.good.system
  exact ⟨x.once,fun i mem => (x.order i mem).1,fit.uses,fit.signatures,fit.rows,fun k' known => fit.known _ known,
    fun e mem => (fit.owners e mem).1,fit.callees,fun u mem i mark => (x.neat u mem).1 i mark,
    fun y mem k' hit => (x.refusals.2 y mem).1 k' (List.mem_append_left _ hit),
    fun y mem d hit => ⟨((x.plans y mem).2.2 d hit).1,((x.plans y mem).2.2 d hit).2.2⟩⟩

/-! ### The stage -/

/-- What the rewrite needs of a selection that the planned functions made. -/
structure Electing : Prop where
  widened : ∀ l a s f k m g t h c n, Decided l a s f k m g t h c n → m.failure = none → Widened g h
  elected : ∀ l a s f k m g t h c n, Decided l a s f k m g t h c n → c.finished = true → Elected h c
  ordered : ∀ l a s f k m g t h c n, Decided l a s f k m g t h c n → c.finished = true →
    ∀ i ∈ c.system.order.val, i ∈ s.order.val

/-- A selection that ended ran after a clean settlement. -/
theorem decided_finished (q : Assured) (state : Decided l a s f k m g t h c n) (done : c.finished = true) :
    m.failure = none ∧ n.failure = none ∧ c.interrupted = none ∧ h.patterns.val.length ≤ 134217728 ∧
      ∃ W D, Awaited g s f t (Placed s) W D 1342177280 m ∧ Lasting h s t (Placed s) W c := by
  by_cases clean : m.failure = none
  · obtain ⟨W,D,x,y⟩ := decided_clean q state clean
    obtain ⟨_,good,whole,lasting⟩ := y.finished done
    exact ⟨clean,good,whole,y.few good,W,D,x,lasting⟩
  · obtain ⟨_,_,idle,_⟩ := decided_failed q state clean
    rw [done] at idle
    cases idle

/-- A selection that stopped at a clause that waits. -/
theorem decided_stopped (q : Assured) (state : Decided l a s f k m g t h c n) (stop : c.interrupted ≠ none) :
    m.failure = none ∧ n.failure ≠ none ∧ c.finished = false ∧ Adds g h ∧ Later m n ∧
      ∃ W D, Awaited g s f t (Placed s) W D 1342177280 m ∧ Waiting h s f t (Placed s) W D 1342177280 c := by
  by_cases clean : m.failure = none
  · obtain ⟨W,D,x,y⟩ := decided_clean q state clean
    obtain ⟨_,bad,idle,waiting⟩ := y.stopped stop
    exact ⟨clean,bad,idle,y.adds,y.later,W,D,x,waiting⟩
  · exact absurd (decided_failed q state clean).2.2.2 stop

theorem source_choice_elects (q : Assured) : Electing where
  widened := fun _ _ _ _ _ _ _ _ _ _ _ state clean => decided_widened q state clean
  elected := fun _ _ _ _ _ _ _ _ _ _ _ state done => by
    obtain ⟨_,_,_,_,_,_,x,y⟩ := decided_finished q state done
    exact y.elected x.planted.total
  ordered := fun _ _ _ _ _ _ _ _ _ _ _ state done i mem => by
    obtain ⟨_,_,_,_,_,_,_,y⟩ := decided_finished q state done
    exact (y.order i mem).2

private theorem walkable {R : graph.Node → Prop} {W D : graph.Instance → Nat} {T : Nat}
    (x : Awaited g s f t R W D T m) (more : Adds g h) : Walkable h s f t :=
  ⟨R,D,T,x.world.adds more,furnished_adds more x.furnished,x.steps⟩

/-- **What the reports read of the selection.** -/
theorem choices (q : Assured) (state : Decided l a s f k m g t h c n) (way : c.finished = true ∨ c.interrupted ≠ none) :
    m.failure = none ∧ (c.interrupted ≠ none → c.finished = false) ∧ Choice h c ∧ Walkable h s f t := by
  rcases way with done | stop
  · obtain ⟨clean,_,whole,_,W,D,x,y⟩ := decided_finished q state done
    have more : Adds g h := ⟨(decided_widened q state clean).program,(decided_widened q state clean).patterns⟩
    exact ⟨clean,fun no => absurd whole no,y.choice,walkable x more⟩
  · obtain ⟨clean,_,idle,more,_,W,D,x,y⟩ := decided_stopped q state stop
    exact ⟨clean,fun _ => idle,y.lasting.choice,walkable x more⟩

/-- **The recovery of an interrupted selection.** It returns on its own meter. When that meter stays
clean, the later stages can read the program and the selection that it leaves. -/
theorem source_choice_recovers (q : Assured) (state : Decided l a s f k m g t h c n) (stop : c.interrupted ≠ none)
    (apart : budget.Meter.apart n = .ok b) : planned.signature.prepare_rewrite h s f t c b ⦃ p d z =>
      Widened g p ∧ (z.failure = none → Choice p d ∧ Walkable p s f t ∧ Elected p d ∧
        ∀ i ∈ d.system.order.val, i ∈ s.order.val) ⦄ := by
  obtain ⟨clean,bad,_,more,later,W,D,x,y⟩ := decided_stopped q state stop
  unfold budget.Meter.apart at apart
  have fresh := Result.ok_injective apart
  have limit : b.max_storage.val ≤ 16777216 := by rw [←fresh]; dsimp only; rw [later.max_storage]; exact x.limit
  have work : 7 * b.max_work.val < Usize.max := by rw [←fresh]; dsimp only; rw [later.max_work]; exact x.work
  obtain ⟨ns,Q,ready⟩ := y.poised q.grouping b limit work
  refine WP.spec_mono (prepare_runs q.conclude q.demand ready) ?_
  rintro ⟨p,d,z⟩ r
  change Rendered h t (Placed s) W _ _ _ _ _ _ _ _ _ ns c b p d z at r
  have most := r.most
  have size := y.size
  have all : Operated g s f t (Placed s) W D 1342177280 m p {d with finished := false, interrupted := none} n :=
    ⟨more.trans r.adds,later,⟨ns,r.home⟩,by omega,(fun good => absurd good bad),(fun no => by cases no),
      fun no => absurd rfl no⟩
  refine ⟨all.widened,fun good => ?_⟩
  have lasting := r.lasting y good le_rfl le_rfl
  exact ⟨lasting.choice,walkable x (more.trans r.adds),lasting.elected x.planted.total,
    fun i mem => (lasting.order i mem).2⟩

/-- The kept nodes of a finished selection have trees for every set of sources that it can start from. -/
theorem source_choice_rows (q : Assured) (state : Decided l a s f k m g t h c n) (clean : m.failure = none)
    (done : c.finished = true) {R : graph.Node → Prop} {W D : graph.Instance → Nat} {T : Nat}
    (world : World g s f t R) (planted : Planted g s t R W) (furnished : Furnished g s t R D T)
    (steps : T + 1 < Usize.max) : ∀ v ∈ c.system.rows.val, Stored h t R v := by
  obtain ⟨empty,run⟩ := state.selects
  obtain ⟨_,_,x⟩ := awaited q.narrow q.few q.supplied state.toMapped clean
  have y : Awaited g s f t R W D T m := {x with world, planted, furnished, steps}
  obtain ⟨⟨h',c',n'⟩,again,z⟩ := finishes (source_operation_runs q.conclude q.demand q.beginning q.keeping q.grouping
    y empty)
  cases Result.ok_injective (again.symm.trans run)
  obtain ⟨_,_,_,lasting⟩ := z.finished done
  intro v mem
  obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨j,at_⟩ : ∃ j : graph.Instance, j.val = i := seat i (by scalar_tac)
  exact (lasting.filed j _ (by rw [at_]; exact List.getElem?_eq_getElem low)).1

/-- The list of a body and the list that a plan chose have short walks. -/
theorem source_choice_lists (q : Assured) (state : Decided l a s f k m g t h c n) (clean : m.failure = none)
    (ps : graph.Patterns) (way : (∃ x ∈ g.bodies.val, x.parameters = ps) ∨
      c.finished = true ∧ ∃ x ∈ c.plans.val, x.parameters = ps) :
    ∃ v ys, h.patterns.val[ps.val]? = some v ∧ Patterns.Expansion h v.val ys ∧ ys.length ≤ 402653184 := by
  have wide := decided_widened q state clean
  have more : Adds g h := ⟨wide.program,wide.patterns⟩
  rcases way with ⟨y,mem,rfl⟩ | ⟨done,y,mem,rfl⟩
  · obtain ⟨_,_,x⟩ := awaited q.narrow q.few q.supplied state.toMapped clean
    have low := (x.bodies y mem).2.2.1
    have read := List.getElem?_eq_getElem low
    obtain ⟨ys,full,few⟩ := x.shelf.finite _ (List.getElem_mem low)
    exact ⟨_,ys,more.kept read,more.expansion full,by omega⟩
  · obtain ⟨_,_,_,_,_,_,_,z⟩ := decided_finished q state done
    have low := (z.plans y mem).2.1
    have read := List.getElem?_eq_getElem low
    obtain ⟨ys,full,_⟩ := wide.finite _ (List.getElem_mem low)
    exact ⟨_,ys,read,full,z.short y mem _ ys read full⟩

theorem keys_few (B : Nat) : ∀ L : List signature.Refusal, (∀ x ∈ L, x.equations.val.length ≤ B) →
    (L.flatMap fun x => x.equations.val).length ≤ L.length * B := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons x L ih =>
    intro all
    have one := all x (by simp)
    have rest := ih fun z mem => all z (by simp [mem])
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

/-- The diagnostics of a unit name few equations. -/
theorem source_choice_refusals (q : Assured) (wide : Usize.max ≠ 4294967295) (state : Decided l a s f k m g t h c n)
    (done : c.finished = true) (j : Usize) : Schedule.Refusals c j := by
  obtain ⟨_,_,_,_,_,_,_,x⟩ := decided_finished q state done
  have big := SourceScheduledRewriting.wide_max wide
  have count := x.count
  obtain ⟨few,named⟩ := x.refusals
  unfold Schedule.Refusals Schedule.refusal_keys
  split
  · rename_i first stop _
    change (∀ k ∈ ((c.refusals.val.drop first.val).take (stop.val - first.val)).flatMap
      (fun x => x.equations.val),_) ∧ (((c.refusals.val.drop first.val).take (stop.val - first.val)).flatMap
      (fun x => x.equations.val)).length ≤ Usize.max
    have sub : ((c.refusals.val.drop first.val).take (stop.val - first.val)).Sublist c.refusals.val :=
      (List.take_sublist _ _).trans (List.drop_sublist _ _)
    have short := keys_few c.system.equations.val.length _ fun x mem => (named x (sub.subset mem)).2
    have size := sub.length_le
    refine ⟨fun k mem => ?_,?_⟩
    · obtain ⟨y,inside,hit⟩ := List.mem_flatMap.mp mem
      exact (named y (sub.subset inside)).1 k (List.mem_append_left _ hit)
    · have room : ((c.refusals.val.drop first.val).take (stop.val - first.val)).length *
          c.system.equations.val.length ≤ 4194304 * 2097152 := Nat.mul_le_mul (by omega) count
      omega
  · simp

end RustM4.Configured.SourceReplaying
