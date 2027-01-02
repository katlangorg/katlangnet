import Proofs.M4.SourceScheduledReadingsDeclares

/-! The reader of clauses. Changes spread from part to reader, and every
part spreads once. The three walks over the order pay with what each body
writes: its holders and its open targets. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks hiding Stored
open exposure.clause (Clause Piece Part)
open exposure.crossing (Crossings)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {a : exposure.Exposure} {c d : Clause} {P e r k m M : Nat} {i j : Usize} {id : graph.Instance}
  {n : graph.Node}

private def fields (c : Clause) := (c.changes,c.readers,c.pieces,c.targets,c.lists,c.provided,
  c.modules,c.inside,c.under,c.seen,c.work,c.paths)

private theorem spread_loop (q : Part) : ∀ (N : Nat) (i : Usize) (c : Clause) (n : Nat),
    ((c.readers.val[q.val]?.map fun l => l.val.length).getD 0) - i.val < N → Clear g P e r k c →
      Waits c n → Clause.propagate_loop0_loop0 c q i ⦃ x => ∃ d, Clear g P e r k d ∧
        x = fields d ∧ ∃ m, Waits d m ∧ m + 2 * still d ≤ n + 2 * still c ⦄ := by
  intro N
  induction N with
  | zero => intro i c n bad; omega
  | succ N ih =>
    intro i c n fuel ok waits
    rw [Clause.propagate_loop0_loop0.eq_def]
    dsimp only
    go get_runs _ _ as o same
    cases o with
    | none => exact returns rfl ⟨c,ok,rfl,n,waits,le_rfl⟩
    | some list =>
      dsimp only
      go get_runs _ _ as o1 same1
      cases o1 with
      | none => exact returns rfl ⟨c,ok,rfl,n,waits,le_rfl⟩
      | some y =>
        dsimp only
        go change_runs ok y as d ⟨fine,_,keep,more⟩
        obtain ⟨m,waits',less⟩ := more n waits
        simp only [lift,bind_ok]
        rw [deref_val] at same same1
        have low : i.val < list.val.length := (List.getElem?_eq_some_iff.mp same1.symm).1
        have top : list.val.length ≤ Usize.max := by scalar_tac
        have next : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := by
          rw [RustM3.add_val _ _ (by rw [show (1#usize : Usize).val = 1 from rfl]; omega)]
          rfl
        rw [← same] at fuel
        obtain ⟨x,run,d',one,two,m',three,less'⟩ := finishes (ih
          (core.num.Usize.saturating_add i 1#usize) d m (by
            rw [keep,← same,next]
            simp only [Option.map_some,Option.getD_some] at fuel ⊢
            omega) fine waits')
        exact returns run ⟨d',one,two,m',three,by omega⟩

private theorem outer_loop : ∀ (N : Nat) (c : Clause) (n : Nat), n + 2 * still c < N → Clear g P e r k c →
    Waits c n → Clause.propagate_loop0 c ⦃ x => ∃ d : Clause, Aligned d.pieces ∧ x = fields d ⦄ := by
  intro N
  induction N with
  | zero => intro c n bad; omega
  | succ N ih =>
    intro c n fuel ok waits
    rw [Clause.propagate_loop0.eq_def]
    go waits.pile.pop_runs as ⟨o,p⟩ ⟨_,each⟩
    simp only [uncurry_apply_pair]
    cases o with
    | none => exact returns rfl ⟨{c with work := p},ok.pieces.aligned,rfl⟩
    | some q =>
      obtain ⟨_,l,same,rest⟩ := each q rfl
      have few := waits.few
      have one : Waits {c with work := p} l := ⟨rest,by simp only [still] at few ⊢; omega⟩
      have two : Clear g P e r k {c with work := p} := {ok with work := ⟨l,one.pile,one.few⟩}
      dsimp only
      go spread_loop q _ 0#usize {c with work := p} l (Nat.lt_succ_self _) two one
        as x ⟨d,three,eq,m,next,less⟩
      subst eq
      simp only [fields,uncurry_apply_pair]
      have same' : still {c with work := p} = still c := rfl
      exact ih d m (by omega) three next

theorem propagate_runs (ok : Clear g P e r k c) :
    Clause.propagate c ⦃ d => Aligned d.pieces ⦄ := by
  obtain ⟨n,pile,few⟩ := ok.work
  unfold Clause.propagate
  go outer_loop _ c n (Nat.lt_succ_self _) ok ⟨pile,few⟩ as x ⟨d,fine,same⟩
  subst same
  simp only [fields,uncurry_apply_pair]
  exact returns rfl fine

/-- The verdict of a unit is a lookup. -/
theorem refused_runs (v : signature.Selection) (i : Usize) :
    signature.Selection.refused v i ⦃ _ => True ⦄ := by
  unfold signature.Selection.refused signature.Selection.range
  dsimp only
  refine via (fun _ => True) ?_ fun x _ => ?_
  · go get_runs _ _ as o _
    rcases o with _ | _ | ⟨a,b,c⟩ <;> quick
  obtain ⟨x,y⟩ := x
  simp only [uncurry_apply_pair]
  split
  · quick
  unfold signature.Selection.impl.interrupted
  dsimp only
  split
  · refine via (fun _ => True) ?_ fun o _ => by quick
    unfold signature.Selection.turn
    dsimp only
    go get_runs _ _ as o _
    rcases o with _ | _ | ⟨a,b,c⟩ <;> quick
  · quick

/-- What one body brings. -/
def parts (g : graph.Graph) (i : graph.Instance) : Nat := 5 + 2 * brood g i.val

def edges (g : graph.Graph) (i : graph.Instance) : Nat := 8 + 3 * brood g i.val

private theorem declares (h : Mapped p g s f map) (few : g.bodies.val.length * 3 < Usize.max) :
    ∀ (xs : List graph.Instance) it c, Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      Clear g P e (r + (xs.map (parts g)).sum) (k + (xs.map (edges g)).sum) c →
        exposure.clause.read_loop0 it g s.levels s.order s.earlier s.start s.regions s.unused
          s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads c
          ⦃ d => Clear g P e r k d ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ ok
    rw [exposure.clause.read_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons x xs ih =>
    intro it c rest all ok
    obtain ⟨jt,get,later⟩ := more rest
    have all' := fun y hit => all y (List.mem_cons_of_mem x hit)
    have low := all x List.mem_cons_self
    simp only [List.map_cons,List.sum_cons] at ok
    rw [exposure.clause.read_loop0.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go level_runs h.ground low as l _
    split
    · go declare_runs (r := r + (xs.map (parts g)).sum) (k := k + (xs.map (edges g)).sum) h few low
        (ok.weaken (by simp only [parts]; omega) (by simp only [edges]; omega)) as d next
      exact ih jt d later all' next
    · exact ih jt c later all' (ok.weaken (by omega) (by omega))

private theorem targeted (h : Mapped p g s f map) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (cap : P ≤ Usize.max) :
    ∀ (xs : List graph.Instance) it c, Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      (∀ i ∈ xs, ∀ x v, g.bodies.val[i.val]? = some x → g.rows.val[x.opens.val]? = some v →
        ∀ n ∈ v.val, Finite g n) →
      Clear g P (e + (xs.map fun i => aims g i.val).sum) r
        (k + 2 * (xs.map fun i => aims g i.val).sum) c →
        exposure.clause.read_loop1 it g s.levels s.order s.earlier s.start s.regions s.unused
          s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f map a c
          ⦃ d => Clear g P e r k d ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ _ ok
    rw [exposure.clause.read_loop1.eq_def,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons x xs ih =>
    intro it c rest all aimed ok
    obtain ⟨jt,get,later⟩ := more rest
    have all' := fun y hit => all y (List.mem_cons_of_mem x hit)
    have aimed' := fun y hit => aimed y (List.mem_cons_of_mem x hit)
    simp only [List.map_cons,List.sum_cons] at ok
    rw [exposure.clause.read_loop1.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go opened_runs ok x as o _
    cases o with
    | none =>
      have calm := ok.calm
      exact ih jt c later all' aimed' {ok.weaken le_rfl (by omega) with
        calm := {calm with room := by have := calm.room; omega}}
    | some q =>
      dsimp only
      have ready : Clear g P (e + (xs.map fun i => aims g i.val).sum + aims g x.val) r
          (k + 2 * (xs.map fun i => aims g i.val).sum + 2 * aims g x.val) c :=
        {ok.weaken le_rfl (by omega) with
          calm := {ok.calm with room := by have := ok.calm.room; omega}}
      go opens_runs (a := a) h ends few cap (all x List.mem_cons_self) q
        (aimed x List.mem_cons_self) ready as d next
      exact ih jt d later all' aimed' next

private theorem bodied (h : Mapped p g s f map) (sign : Signed p f) (broad : Broad g)
    (few : g.bodies.val.length * 3 < Usize.max) (v : signature.Selection) :
    ∀ (xs : List graph.Instance) it c, Rest it xs → (∀ i ∈ xs, i.val < p.bodies.val.length) →
      Clear g P e r k c →
        exposure.clause.read_loop2 it g s.levels s.order s.earlier s.start s.regions s.unused
          s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f map v c
          ⦃ d => Clear g P e r k d ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c rest _ ok
    rw [exposure.clause.read_loop2.eq_def,exhausted rest,bind_ok]
    exact returns rfl ok
  | cons x xs ih =>
    intro it c rest all ok
    obtain ⟨jt,get,later⟩ := more rest
    have all' := fun y hit => all y (List.mem_cons_of_mem x hit)
    have low := all x List.mem_cons_self
    rw [exposure.clause.read_loop2.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    go level_runs h.ground low as l _
    split
    · go refused_runs v l.region as b _
      go body_runs h sign broad ok low b as d next
      go lose_runs h few next low as d next
      exact ih jt d later all' next
    · exact ih jt c later all' ok

/-- The reader of clauses returns. Its table of pieces is aligned. -/
theorem read_runs (h : Mapped p g s f map) (sign : Signed p f) (ends : Ending g)
    (few : g.bodies.val.length * 3 < Usize.max) (broad : Broad g)
    (aimed : ∀ i ∈ s.order.val, ∀ x v, g.bodies.val[i.val]? = some x →
      g.rows.val[x.opens.val]? = some v → ∀ n ∈ v.val, Finite g n)
    (clock : budget.Meter) (work : clock.max_work.val ≤ 171798708224)
    (pieces : (s.order.val.map (parts g)).sum ≤ Usize.max)
    (reads : (s.order.val.map (edges g)).sum + 2 * (s.order.val.map fun i => aims g i.val).sum +
      2 * clock.max_work.val ≤ Usize.max)
    (paths : (s.order.val.map fun i => aims g i.val).sum + g.bodies.val.length * 3 ≤ Usize.max)
    (a : exposure.Exposure) (v : signature.Selection) :
    exposure.clause.read g ⟨s,f,map⟩ a v clock ⦃ y => Aligned y.1.pieces ⦄ := by
  have all := h.ground.listed
  unfold exposure.clause.read
  go kept_new Piece g.bodies.val.length 1 as i1 ⟨one,_⟩
  go kept_new Part g.bodies.val.length 1 as i2 ⟨two,_⟩
  go kept_new Unit g.bodies.val.length 1 as i3 ⟨three,none3,_⟩
  go pile_new (fun _ : Part => True) Usize.max as w pile
  refine via (fun y : exposure.clause.Reads => Aligned y.pieces) ?_ fun y0 first => ?_
  · unfold exposure.clause.Reads.none
    go kept_new Piece g.bodies.val.length 1 as i4 ⟨four,_⟩
    exact returns rfl four.aligned
  refine via (fun u : budget.Meter => left u = clock.max_work.val) (by
    unfold budget.Meter.apart
    exact returns rfl (by simp [left])) fun u full => ?_
  refine via (fun x : Crossings => left x.clock = clock.max_work.val ∧ x.limit.val = 0 ∧
    Calm g Usize.max (s.order.val.map fun i => aims g i.val).sum x) ?_ fun x ⟨rich,limit,calm⟩ => ?_
  · unfold Crossings.new
    go kept_new Usize g.bodies.val.length 3 as i4 ⟨four,none4,_⟩
    go kept_new Unit g.bodies.val.length 1 as i5 _
    have size := four.full
    rw [none4] at size
    refine returns rfl ⟨full,rfl,four,by simp [none4],?_,by simp,first,.inl rfl⟩
    simp only [List.length_nil] at size
    simp
    omega
  dsimp only
  have start : Clear g Usize.max (0 + (s.order.val.map fun i => aims g i.val).sum)
      (0 + (s.order.val.map (parts g)).sum)
      (0 + 2 * (s.order.val.map fun i => aims g i.val).sum + (s.order.val.map (edges g)).sum)
      ⟨alloc.vec.Vec.new Bool,alloc.vec.Vec.new (alloc.vec.Vec Part),i1,i1,i2,i3,i3,i3,i3,i3,w,x⟩ :=
    { twin := by simp
      parts := by simpa using pieces
      edges := by simp
      fresh := by dsimp only; omega
      pieces := one, targets := one, lists := two, modules := three, inside := three
      under := three
      provided := ⟨three.aligned,by dsimp only; rw [none3,rich]; scalar_tac⟩
      seen := ⟨three.aligned,by dsimp only; rw [none3,rich]; scalar_tac⟩
      work := ⟨0,pile,by simp [still]⟩
      calm := by rw [Nat.zero_add]; exact calm
      limit := limit
      paid := by dsimp only; rw [rich]; exact work }
  go iter_runs s.order as it rest
  go declares h few s.order.val it _ rest all start as c1 first1
  rw [bind_ok]
  go targeted (a := a) h ends few le_rfl s.order.val it c1 rest all aimed first1 as c2 first2
  rw [bind_ok]
  go bodied h sign broad few v s.order.val it c2 rest all first2 as c3 first3
  go propagate_runs first3 as c4 last
  cases failed : c4.paths.clock.failure with
  | none =>
    simp only [bind_ok,uncurry_apply_pair]
    exact returns rfl last
  | some stop =>
    dsimp only
    unfold budget.Meter.stop
    dsimp only
    split <;> simp only [bind_ok,uncurry_apply_pair] <;> exact returns rfl last

end RustM4.Configured.SourceScheduledReadings
