import Proofs.M4.SourceScheduledRewritingRounds
import Proofs.M4.SourceScheduledResolution

/-! A clean settlement keeps the lists of every level as the builder wrote
them, and its facts name stored places of the loaded program only. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel Ownership Access.Root
open SourceAdmission.SourceBranches SourceScheduledSettlement SourceScheduledResolution
open katlang_kernel.«structure» (Facts)

variable {g : graph.Graph} {z s u : scope.Scopes} {f : «structure».Facts}

/-- What a clean settlement leaves for the later passes. -/
structure Ended (g : graph.Graph) (z s : scope.Scopes) (f : «structure».Facts) : Prop where
  ground : Ground g s 302
  held : Held g f
  traced : Traced g f
  wide : ∀ (i : graph.Instance) x, f.summaries.val[i.val]? = some x →
    x.inputs.val.length ≤ 2*span z i
  order : s.order = z.order
  sites : s.sites = z.sites
  captures : s.captures = z.captures
  count : s.levels.val.length = z.levels.val.length
  lists : ∀ (i : Nat) l, s.levels.val[i]? = some l → ∃ o, z.levels.val[i]? = some o ∧
    l.occurrences = o.occurrences ∧ l.written = o.written ∧ l.ingress = o.ingress ∧
      l.signature = o.signature
  all : SourceReachedSettlement.total z z.order.val ≤ 4194304
  small : ∀ i ∈ z.order.val, span z i ≤ 4194304
  room : g.bodies.val.length < Usize.max

private theorem saved_layers {l : Loaded} {m reason a old}
    (made : «structure».solve.Layers.new l.prelude = .ok l.deferred.layers)
    (opened : Absent.Opened l m reason a old) : a.deferred.layers = ⟨a.facts,a.facts⟩ := by
  rw [«structure».solve.Layers.new,opened.facts,bind_ok] at made
  rw [opened.saved]
  exact (Result.ok_injective made).symm

/-- The whole solver keeps the names of the first extension. -/
private theorem solved {x v : «structure».Facts} {m b : budget.Meter} {k}
    (extend : Facts.extend x g z = .ok v) (first : Traced g v)
    (run : «structure».solve.run g z v ⟨x,x⟩ m = .ok (s,f,k,b)) : Traced g f := by
  unfold «structure».solve.run at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨entered,_⟩,_,run⟩ := returned run
  cases entered with
  | false => cases Result.ok_injective run; exact first
  | true =>
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨paid,_⟩,_,run⟩ := returned run
  cases paid with
  | false => cases Result.ok_injective run; exact first
  | true =>
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,one,run⟩ := returned run
  cases Result.ok_injective (one.symm.trans extend)
  obtain ⟨_,two,run⟩ := returned run
  cases Result.ok_injective (two.symm.trans extend)
  obtain ⟨⟨_,_,_,_⟩,loop,run⟩ := returned run
  have calm := looped g _ _ _ _ _ _ ⟨first,first,first⟩ _ loop
  simp only [uncurry_apply_pair] at run
  split at run
  · obtain ⟨⟨_,_,_⟩,done,run⟩ := returned run
    cases Result.ok_injective run
    exact finished calm.here done
  cases Result.ok_injective run
  exact calm.here

private theorem lowers (g : graph.Graph) (s : scope.Scopes) :
    ∀ it x, Traced g x → Returns (Traced g) («structure».order.Facts.order_loop it x g s) := by
  apply «structure».order.Facts.order_loop.fixpoint_induct g s
    (motive := fun loop => ∀ it x, Traced g x → Returns (Traced g) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih j x h _ run
    | some _ =>
      obtain ⟨⟨_,_⟩,at_,run⟩ := returned run
      exact ih j _ (h.refer at_ _) _ run

private theorem arranged {i} {t : «structure».Facts} (h : Traced g f)
    (run : «structure».order.Facts.order f g s i = .ok t) : Traced g t := by
  unfold «structure».order.Facts.order at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,loop,run⟩ := returned run
  have h := lowers g s _ _ h _ loop
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,write,run⟩ := returned run
  have h := h.edit write {y with detected := v}
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · unfold «structure».inputs.Facts.reorder_inputs at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨y,_⟩,keep,run⟩ := returned run
    have same : Traced g y := by
      split at keep
      · obtain ⟨_,_,keep⟩ := returned keep
        cases Result.ok_injective keep
        exact h
      cases Result.ok_injective keep
      exact h
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨y,_⟩,last,run⟩ := returned run
    cases Result.ok_injective run
    exact same.edit last _
  cases Result.ok_injective run
  exact h

private theorem marks_inner (g : graph.Graph) : ∀ it x, Traced g x →
    Returns (Traced g) («structure».order.Facts.order_inputs_loop0_loop0 it x g) := by
  apply «structure».order.Facts.order_inputs_loop0_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Traced g x → Returns (Traced g) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih j {x with spreads := true} h _ run
    exact ih j x h _ run

private theorem marks_outer (g : graph.Graph) : ∀ it x, Traced g x →
    Returns (Traced g) («structure».order.Facts.order_inputs_loop0 it x g) := by
  apply «structure».order.Facts.order_inputs_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, Traced g x → Returns (Traced g) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,inner,run⟩ := returned run
    exact ih j _ (marks_inner g _ _ h _ inner) _ run

private theorem bodies (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) :
    ∀ it x, Traced g x → Returns (Traced g) («structure».order.Facts.order_inputs_loop1 it x g
      v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) := by
  apply «structure».order.Facts.order_inputs_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4
    i5 v5 v6 (motive := fun loop => ∀ it x, Traced g x → Returns (Traced g) (loop it x))
  · frame_admissible
  intro loop ih it x h p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,one,run⟩ := returned run
    exact ih j _ (arranged h one) _ run

private theorem ordered {t : «structure».Facts} (h : Traced g f)
    (run : «structure».order.Facts.order_inputs f g s = .ok (t,u)) : Traced g t := by
  unfold «structure».order.Facts.order_inputs at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,one,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,two,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  exact bodies g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (marks_outer g _ _ h _ one) _ two

private theorem tabled_trans (h : Tabled z s) (k : Tabled s u) : Tabled z u := by
  unfold Tabled at *
  rw [k,h]

private theorem tabled_keeps (h : Tabled z s) {P : scope.Scopes → Prop}
    (all : ∀ x y, P {z with inferred := x, excluded := y}) : P s := by
  rw [h]
  exact all _ _

private theorem tabled_deep (h : Tabled z s) (d : Deep g z) : Deep g s :=
  tabled_keeps h fun _ _ => ⟨d.uses,d.above,d.entrances,d.properties⟩

private theorem tabled_stored {p} (h : Tabled z s) (d : Stored g z p) : Stored g s p :=
  tabled_keeps h (P := fun s => Stored g s p) fun _ _ => ⟨d.links,d.owners,d.directive,d.rows⟩

private theorem tabled_fitting (h : Tabled z s) (d : Fitting g z) : Fitting g s :=
  tabled_keeps h fun x y => by
    obtain ⟨left,right,marks,small⟩ := d
    refine ⟨left,right,fun n => ?_,small⟩
    have := marks n
    generalize left n = a at this ⊢
    generalize right n = b at this ⊢
    induction this with
    | ends stop => exact .ends (s := {z with inferred := x, excluded := y}) stop
    | next read above stored mark _ ih =>
      exact .next (s := {z with inferred := x, excluded := y}) read above stored mark ih

/-- The ordered inputs of a body are bounded by its recorded expressions. -/
private theorem inputs_sorted {p} (h : Parted g z p s f) (deep : Deep g z) (fit : Fitting g z) :
    ∃ t u, «structure».order.Facts.order_inputs f g s = .ok (t,u) ∧ Tabled z u ∧
      Ground g u 302 ∧ Ordered g s p t ∧ ∀ i, span s i = span z i := by
  have large : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  obtain ⟨⟨r,n,left,same,room⟩,all,small,native,_⟩ := h
  have one : Tabled r s := left.noted.same
  have both : Tabled z s := tabled_trans same one
  have order : s.order = z.order := by rw [both]
  have cells : ∀ i, span s i = span z i := fun i => by rw [both]; rfl
  have first : ∀ i, span r i = span z i := fun i => by rw [same]; rfl
  have sum : SourceReachedSettlement.total s s.order.val =
      SourceReachedSettlement.total z z.order.val := by
    rw [order]
    unfold SourceReachedSettlement.total
    rw [List.map_congr_left (fun i _ => cells i)]
  have sum' : SourceReachedSettlement.total r r.order.val =
      SourceReachedSettlement.total z z.order.val := by
    rw [show r.order = z.order by rw [same]]
    unfold SourceReachedSettlement.total
    rw [List.map_congr_left (fun i _ => first i)]
  have few := left.few
  have chosen := left.noted.chosen
  obtain ⟨t,u,k,run,ok,noted⟩ := order_inputs_runs left.ground (tabled_deep both deep)
    (tabled_fitting both fit) (p := p) (fun i hit => by
      rw [cells]
      have := small i (order ▸ hit)
      omega)
    ⟨left.held,native,fun i x hit => by
      rw [cells,← first]
      have := (left.brief i x hit).1
      omega⟩ (by rw [sum]; omega)
  exact ⟨t,u,run,tabled_trans both noted.same,left.ground.noted noted,ok,cells⟩

/-- The passes after the solver leave the lists of every level. -/
theorem ended (narrow : NarrowRoom) (few : FallbackRoom) {l : Loaded} {a : Analysis}
    {k : «structure».solve.Layers} {m : budget.Meter} (state : Schedule.Settled l a s f k m)
    (clean : m.failure = none) : Ended a.program a.scopes s f := by
  have actions := Expansion.ParserJobs.source_parser_actions
  obtain ⟨input,⟨old,start⟩,call⟩ := state
  unfold «structure».settle at call
  obtain ⟨v,extend,call⟩ := returned call
  obtain ⟨⟨s1,f1,k1,b⟩,run,call⟩ := returned call
  change (if core.option.Option.is_none b.failure then (do
    let (fresh,next) ← «structure».order.Facts.order_inputs f1 a.program s1
    let empty ← alloc.vec.Vec.is_empty next.regions
    if empty then .ok (next,fresh,k1,b)
    else do
      let z ← «structure».deferred.Facts.opened_verdicts fresh a.program next
      .ok (z,fresh,k1,b))
    else .ok (s1,f1,k1,b)) = Result.ok (s,f,k,m) at call
  split at call
  case isFalse failed =>
    cases Result.ok_injective call
    exact absurd (by simp [clean]) failed
  rename_i quiet
  have parted := solver_parts actions input start (open_targets l input a old start) extend
    (narrow l input a old start v extend) run (by simpa using quiet)
  obtain ⟨deep,stored⟩ := opening_deep actions input start
  have first := (opening_state actions input start (SourceReachedSettlement.input_reads input)
    extend).held
  have blank := (unnamed (opened start).2.1 extend).1
  have traced : Traced a.program v := fun x hit =>
    ⟨(first.summed x hit).row,fun n eq => by rw [blank x hit] at eq; cases eq⟩
  have layers : a.deferred.layers = ⟨a.facts,a.facts⟩ := by
    obtain ⟨single,_,live⟩ := actions.documents
    obtain ⟨_,_,_,_,_,_,_,_,fit,legal,parse,root,load,image,_,active⟩ := input
    obtain ⟨_,_,_,_,opened',again,_⟩ :=
      SourceScheduledEntry.opened single.single live fit legal parse (by simp [root]) load image active
    cases Result.ok_injective (again.symm.trans start)
    exact saved_layers (Idle.settings load).2 opened'
  rw [layers] at run
  have here := solved extend traced run
  have fit : Fitting a.program a.scopes := by
    obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
    cases Result.ok_injective (call.symm.trans start)
    have ledger := SourceReachedSettlement.Marks.input_ledger actions input
    have kept := SourceReachedSettlement.Marks.recorded first.owners
    rw [← (opened start).1] at ledger kept
    exact fitting ledger kept parted.small (fun small => few small l input a old start)
  obtain ⟨t,u,order,tabled,ground,sorted,cells⟩ := inputs_sorted parted deep fit
  have named := ordered here order
  have wide : ∀ (i : graph.Instance) x, t.summaries.val[i.val]? = some x →
      x.inputs.val.length ≤ 2*span a.scopes i := fun i x hit => cells i ▸ sorted.wide i x hit
  have levels : u.levels = a.scopes.levels := by rw [tabled]
  have base : Ended a.program a.scopes u t := by
    refine ⟨ground,sorted.held,named,wide,by rw [tabled],by rw [tabled],by rw [tabled],
      by rw [levels],fun i l hit => ⟨l,levels ▸ hit,rfl,rfl,rfl,rfl⟩,parted.all,parted.small,
      parted.room⟩
  obtain ⟨⟨_,_⟩,one,call⟩ := returned call
  cases Result.ok_injective (one.symm.trans order)
  obtain ⟨empty,_,call⟩ := returned call
  cases empty with
  | true =>
    cases Result.ok_injective call
    exact base
  | false =>
    obtain ⟨w,two,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨_,again,flags⟩ := finishes (opened_verdicts_runs (d := 302) (p := l.prelude) (f := f)
      (s := u) (g := a.program) fun i hit => ⟨ground,by omega,tabled_deep tabled deep,
        tabled_stored tabled stored,sorted.held,sorted.native,parted.room,ground.listed i hit⟩)
    cases Result.ok_injective (two.symm.trans again)
    refine ⟨flags.ground ground,sorted.held,named,wide,?_,?_,?_,flags.size.trans base.count,?_,
      parted.all,parted.small,parted.room⟩
    · rw [flags.same]; exact base.order
    · rw [flags.same]; exact base.sites
    · rw [flags.same]; exact base.captures
    intro i l hit
    obtain ⟨o,read,same⟩ := flags.rows i l hit
    obtain ⟨b,first,one,two,three⟩ := base.lists i o read
    rw [same]
    exact ⟨b,first,one,two,three⟩

end RustM4.Configured.SourceScheduledRewriting
