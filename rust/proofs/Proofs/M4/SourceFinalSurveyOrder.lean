import Proofs.M4.SourceFinalSurveyVotes
import Proofs.M4.SourceFinalSurveyParts

/-! The returned ordering passes. Reuse the bounds for ordinary rows and
publication. The successful tally gives the bounds on the selected inputs,
including votes through a shared fallback. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledResolution
open SourceScheduledRewriting (Traced)
open SourceReachedSettlement (total)
open katlang_kernel.«structure» (Facts)

variable {g : graph.Graph} {s z u : scope.Scopes} {f t : «structure».Facts} {d : Nat}
  {i : graph.Instance} {p : prelude.Prelude}

open Lean Elab Term Meta in
/-- Reuse an existing part of a larger proof by name. Check that the proof
still calls exactly one lemma of that name, then use that lemma directly. -/
scoped elab "survey_step% " owner:ident part:ident : term => do
  let src ← realizeGlobalConstNoOverloadWithInfo owner
  let some proof := (← getConstInfo src).value? true
    | throwError "expected a proof for {src}"
  let #[decl] := proof.getUsedConstants.filter (fun n => isPrivateName n && n.getPrefix ++ part.getId == n)
    | throwError "expected one {part} in {src}"
  mkConstWithFreshMVarLevels decl

private theorem reordered (q : Ground g s d) (h : Ordered g s p f) (listed : i ∈ s.order.val)
    {x : «structure».Summary} (read : f.summaries.val[i.val]? = some x) {l : scope.Level}
    (level : s.levels.val[i.val]? = some l) (list : Listing g l.occurrences.val x.detected.val)
    (call : «structure».inputs.Facts.reorder_inputs f g s i = .ok t) : Ordered g s p t := by
  have low := q.listed i listed
  have size : span s i = l.occurrences.val.length := by simp only [span,level]
  unfold «structure».inputs.Facts.reorder_inputs at call
  obtain ⟨y,hit,again,_⟩ := finishes (summary_runs h.held low)
  cases Option.some.inj (read.symm.trans again)
  rw [hit,bind_ok] at call
  obtain ⟨v,result,call⟩ := returned call
  obtain ⟨ok,placed⟩ := tally_kept q h.held (fun n mem => (list.whole n mem).written) result
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨f',_⟩,survey,call⟩ := returned call
  have same : f' = f := by
    split at survey
    · obtain ⟨_,_,survey⟩ := returned survey
      cases Result.ok_injective survey; rfl
    cases Result.ok_injective survey; rfl
  subst f'
  obtain ⟨w,move,call⟩ := returned call
  have bound : Tally g w x.detected.val.length Usize.max Usize.max := by
    split at move
    · obtain ⟨_,perm,kept⟩ := finishes (reorder_runs ok placed)
      cases Result.ok_injective (perm.symm.trans move)
      exact kept
    cases Result.ok_injective move
    exact ok
  obtain ⟨_,pick,inputs,length⟩ := finishes (chosen_runs bound)
  obtain ⟨_,_,sums,edit⟩ := edit_known h.held low
  simp only [pick,bind_ok,edit,uncurry_apply_pair] at call
  cases Result.ok_injective call
  exact (survey_step% ordered_body write) h {sums with inputs} (length.trans (by
    have := list.few
    omega))

private theorem body (q : Ground g s d) (deep : Deep g s) (h : Ordered g s p f)
    (listed : i ∈ s.order.val) (room : 2*span s i ≤ Usize.max)
    (run : «structure».order.Facts.order f g s i = .ok t) : Ordered g s p t := by
  have low := q.listed i listed
  unfold «structure».order.Facts.order at run
  obtain ⟨l,atL,level,_⟩ := finishes (level_runs q low)
  obtain ⟨it,iter,pending⟩ := finishes (iter_runs l.occurrences)
  obtain ⟨u,walk,next⟩ := finishes ((survey_step% ordered_body order_loop) q deep _ it f
    pending (deep.uses l (List.mem_of_getElem? level)) h)
  obtain ⟨us,order,l',level',list⟩ := finishes (arranged_runs q deep next.held low room false)
  cases Option.some.inj (level.symm.trans level')
  obtain ⟨y,read,sums,edit⟩ := edit_known next.held low
  simp only [atL,iter,walk,order,edit,bind_ok,uncurry_apply_pair] at run
  have done : Ordered g s p {u with summaries := RustM3.write u.summaries i {y with detected := us}} :=
    (survey_step% ordered_body write) next {sums with} (next.wide i y read)
  have known : (RustM3.write u.summaries i {y with detected := us}).val[i.val]? =
      some {y with detected := us} := by
    have : i.val < u.summaries.val.length := next.held.summaries ▸ low
    simp [RustM3.write_val,this]
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · exact reordered q done listed known level list run
  · cases Result.ok_injective run; exact done

private theorem bodies_loop (q : Ground g s d) (deep : Deep g s)
    (room : ∀ i ∈ s.order.val, 2*span s i ≤ Usize.max) :
    ∀ (xs : List graph.Instance) (it : Iter graph.Instance) (f : «structure».Facts), Rest it xs →
      (∀ i ∈ xs, i ∈ s.order.val) → Ordered g s p f →
      «structure».order.Facts.order_inputs_loop1 it f g s.levels s.order s.earlier s.start
        s.regions s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed
        s.module_reads = .ok t → Ordered g s p t := by
  intro xs
  induction xs with
  | nil =>
    intro it f pending _ h run
    rw [«structure».order.Facts.order_inputs_loop1.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact h
  | cons i xs ih =>
    intro it f pending inside h run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have listed := inside i List.mem_cons_self
    rw [«structure».order.Facts.order_inputs_loop1.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨u,one,run⟩ := returned run
    have ok := body q deep h listed (room i listed) one
    exact ih next u later (fun j hit => inside j (List.mem_cons_of_mem _ hit)) ok run

private theorem ordered_inputs (q : Ground g s d) (deep : Deep g s)
    (room : ∀ i ∈ s.order.val, 2*span s i ≤ Usize.max) (h : Ordered g s p f)
    (space : s.inferred.entries.val.length + 2*total s s.order.val ≤ Usize.max)
    (run : «structure».order.Facts.order_inputs f g s = .ok (t,u)) :
    Ordered g s p t ∧ ∃ k, Noted s u k := by
  obtain ⟨it,iter,pending⟩ := finishes (iter_runs s.order)
  obtain ⟨w,step,first⟩ := finishes ((survey_step% order_inputs_runs spread_loop)
    q deep _ it f pending q.listed h)
  unfold «structure».order.Facts.order_inputs at run
  simp only [iter,bind_ok,step] at run
  obtain ⟨y,walk,run⟩ := returned run
  have yes := bodies_loop q deep room _ it w pending (fun _ hit => hit) first walk
  obtain ⟨_,result,final,k,noted,rfl⟩ := finishes ((survey_step% order_inputs_runs publish_all)
    q yes _ s 0#usize 0 (Nat.le_add_left _ _) (.start q 0) (by simpa using space))
  rw [result,bind_ok] at run
  cases Result.ok_injective run
  exact ⟨yes,k,noted⟩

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

/-- The ordered inputs of a body are bounded by its recorded expressions. -/
private theorem inputs_sorted {p} (h : Parted g z p s f) (deep : Deep g z)
    (run : «structure».order.Facts.order_inputs f g s = .ok (t,u)) :
    Tabled z u ∧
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
  obtain ⟨ok,k,noted⟩ := ordered_inputs left.ground (tabled_deep both deep)
    (p := p) (fun i hit => by
      rw [cells]
      have := small i (order ▸ hit)
      omega)
    ⟨left.held,native,fun i x hit => by
      rw [cells,← first]
      have := (left.brief i x hit).1
      omega⟩ (by rw [sum]; omega) run
  exact ⟨tabled_trans both noted.same,left.ground.noted noted,ok,cells⟩

open SourceAdmission.SourceBranches
open SourceSettling (Slim ordered_offers)

/-- A clean settlement leaves all the tables for detection, including
the answer bounds and prelude used by the selecting pass. -/
theorem settled {l : Loaded} {a : Analysis}
    {k : «structure».solve.Layers} {m : budget.Meter} (state : Schedule.Settled l a s f k m)
    (clean : m.failure = none) : SourceScheduledRewriting.Ended a.program a.scopes s f ∧
      Slim f ∧ f.prelude = l.prelude := by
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
  obtain ⟨parted,slim,here⟩ := solver_result actions input start (open_targets l input a old start)
    extend run (by simpa using quiet)
  obtain ⟨deep,stored⟩ := opening_deep actions input start
  obtain ⟨⟨t,u⟩,order,call⟩ := returned call
  obtain ⟨tabled,ground,sorted,cells⟩ := inputs_sorted parted deep order
  have named := (survey_step% SourceScheduledRewriting.ended ordered) here order
  have thin : Slim t := by
    unfold Slim at slim ⊢
    rw [(ordered_offers order).1]
    exact slim
  have wide : ∀ (i : graph.Instance) x, t.summaries.val[i.val]? = some x →
      x.inputs.val.length ≤ 2*span a.scopes i := fun i x hit => cells i ▸ sorted.wide i x hit
  have levels : u.levels = a.scopes.levels := by rw [tabled]
  have base : SourceScheduledRewriting.Ended a.program a.scopes u t := by
    refine ⟨ground,sorted.held,named,wide,by rw [tabled],by rw [tabled],by rw [tabled],
      by rw [levels],fun i l hit => ⟨l,levels ▸ hit,rfl,rfl,rfl,rfl⟩,parted.all,parted.small,
      parted.room⟩
  obtain ⟨empty,_,call⟩ := returned call
  cases empty with
  | true =>
    cases Result.ok_injective call
    exact ⟨base,thin,sorted.native⟩
  | false =>
    obtain ⟨w,two,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨_,again,flags⟩ := finishes (opened_verdicts_runs (d := 302) (p := l.prelude) (f := f)
      (s := u) (g := a.program) fun i hit => ⟨ground,by omega,tabled_deep tabled deep,
        tabled_stored tabled stored,sorted.held,sorted.native,parted.room,ground.listed i hit⟩)
    cases Result.ok_injective (two.symm.trans again)
    refine ⟨?_,thin,sorted.native⟩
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

end RustM4.Configured.SourceFinalSurvey
