import Proofs.M4.SourceReplayingSifted
import Generated.KatlangKernel

/-! The names that a body itself binds, as a list and as a table, and the
entries before a place. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g : graph.Graph} {ns ws : List Nat} {l : graph.Patterns} {s : scope.Scopes} {f : «structure».Facts}
  {t : overlay.Map} {R : graph.Node → Prop} {M N : Nat} {v : alloc.vec.Vec graph.Pattern} {ps xs : List graph.Pattern}

/-- A walk also tells the place of each pattern. -/
theorem located_runs {c : walk.PatternWalk} (ready : Patterns.Ready g c ps) :
    walk.PatternWalk.located c g ⦃ o d => o.map (fun t => t.2.2) = ps.head? ∧ Patterns.Ready g d ps.tail ⦄ := by
  obtain ⟨d,next,rest⟩ := Patterns.advance ready
  unfold walk.PatternWalk.next at next
  obtain ⟨⟨o,e⟩,run,next⟩ := returned next
  simp only [uncurry_apply_pair] at next
  refine returns run ?_
  cases o with
  | none =>
    have eq := Result.ok_injective next
    rw [Prod.mk.injEq] at eq
    exact ⟨eq.1,eq.2 ▸ rest⟩
  | some x =>
    obtain ⟨a,b,p⟩ := x
    have eq := Result.ok_injective next
    rw [Prod.mk.injEq] at eq
    exact ⟨eq.1,eq.2 ▸ rest⟩

private theorem bound_loop (world : World g s f t R) {e : signature.Equation} (low : e.owner.val < g.bodies.val.length)
    {own : scope.Index Unit} (table : Aligned own) (room : ns.length < Usize.max) (stop : Usize) :
    ∀ (xs : List graph.Pattern) (z : walk.PatternWalk) (out : alloc.vec.Vec graph.Name) seen ws (within : Bool),
      Patterns.Ready g z xs → Listed ns xs → Pool (· ∈ ns) seen ws ns.length →
      out.val.length + ws.length ≤ ns.length → (∀ x ∈ out.val, x.val ∈ ns) →
      katlang_kernel.signature.lists.bound_loop g s e own l stop out seen within z ⦃ r => r.val.length ≤ ns.length ∧
        ∀ x ∈ r.val, x.val ∈ ns ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro z out seen ws within ready _ _ few all
    rw [katlang_kernel.signature.lists.bound_loop.eq_def]
    step with located_runs ready as ⟨o,d,eq,_⟩
    cases o with
    | some x => simp at eq
    | none => exact returns rfl ⟨by omega,all⟩
  | cons p xs ih =>
    intro z out seen ws within ready names pool few all
    have later : Listed ns xs := fun r mem => names r (List.mem_cons_of_mem _ mem)
    rw [katlang_kernel.signature.lists.bound_loop.eq_def]
    step with located_runs ready as ⟨o,d,eq,rest⟩
    cases o with
    | none => simp at eq
    | some x =>
      obtain ⟨a,i,q⟩ := x
      simp only [Option.map_some,List.head?_cons,Option.some.injEq] at eq
      subst eq
      dsimp only
      refine via (fun z : Bool × walk.PatternWalk => z.2 = d) ?_ ?_
      · split
        · split <;> (simp only [bind_ok]; exact returns rfl rfl)
        · exact returns rfl rfl
      rintro ⟨inside,d'⟩ same
      change d' = d at same
      subst same
      simp only [uncurry_apply_pair]
      split
      · cases kind : q.kind
        case Bind b =>
          dsimp only
          have known := ((names q List.mem_cons_self).1 b.name (by simp [spelled,kind])).1
          have add : ∀ k : Bool → scope.Index Unit → Result (alloc.vec.Vec graph.Name),
              (∀ seen ws, Pool (· ∈ ns) seen ws ns.length → out.val.length + ws.length ≤ ns.length →
                k false seen ⦃ r => r.val.length ≤ ns.length ∧ ∀ x ∈ r.val, x.val ∈ ns ⦄) →
              (∀ seen ws, Pool (· ∈ ns) seen ws ns.length → out.val.length + 1 + ws.length ≤ ns.length →
                k true seen ⦃ r => r.val.length ≤ ns.length ∧ ∀ x ∈ r.val, x.val ∈ ns ⦄) →
              (do let (b3,seen1) ← scope.Index.insert seen b.name 0#usize (); k b3 seen1)
                ⦃ r => r.val.length ≤ ns.length ∧ ∀ x ∈ r.val, x.val ∈ ns ⦄ := by
            intro k old new
            step with pool.insert room (x := b.name) known as ⟨fresh,u,ok⟩
            cases fresh
            · exact old u ws (by simpa using ok) few
            · obtain ⟨mem,ok⟩ : b.name.val ∈ ws ∧ Pool (· ∈ ns) u (ws.erase b.name.val) ns.length := by simpa using ok
              refine new u _ ok ?_
              have pos := List.length_pos_of_mem mem
              rw [List.length_erase_of_mem mem]
              omega
          have fresh : ∀ seen ws, Pool (· ∈ ns) seen ws ns.length → out.val.length + 1 + ws.length ≤ ns.length →
              (do let names1 ← alloc.vec.Vec.push out b.name
                  katlang_kernel.signature.lists.bound_loop g s e own l stop names1 seen inside d')
                ⦃ r => r.val.length ≤ ns.length ∧ ∀ x ∈ r.val, x.val ∈ ns ⦄ := by
            intro seen ws pool few
            obtain ⟨w,run,eq⟩ := RustM2.push out b.name (by omega)
            rw [run,bind_ok]
            refine ih d' w seen ws inside rest later pool (by rw [eq]; simp; omega) ?_
            intro x mem
            rw [eq] at mem
            rcases List.mem_append.mp mem with old | new
            · exact all x old
            · rw [List.mem_singleton] at new; exact new ▸ known
          step with looked table b.name 0#usize as ⟨o1⟩
          cases o1 with
          | some _ =>
            simp only [Option.isSome_some,ite_true]
            refine add _ (fun seen ws pool few => ?_) (fun seen ws pool few => ?_)
            · simp only [Bool.false_eq_true,ite_false]
              exact ih d' out seen ws inside rest later pool few all
            · simp only [ite_true]
              exact fresh seen ws pool few
          | none =>
            simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
            step with forwardable_runs world low b.name as ⟨o2⟩
            cases o2 with
            | some _ =>
              simp only [Option.isSome_some,ite_true]
              refine add _ (fun seen ws pool few => ?_) (fun seen ws pool few => ?_)
              · simp only [Bool.false_eq_true,ite_false]
                exact ih d' out seen ws inside rest later pool few all
              · simp only [ite_true]
                exact fresh seen ws pool few
            | none =>
              simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
              exact ih d' out seen ws inside rest later pool few all
        all_goals exact ih d' out seen ws inside rest later pool few all
      · exact ih d' out seen ws inside rest later pool few all

/-- The names that a body itself binds, each once. -/
theorem bound_runs (world : World g s f t R) {e : signature.Equation} (low : e.owner.val < g.bodies.val.length)
    {own : scope.Index Unit} (table : Aligned own) (names : ∀ v ∈ g.patterns.val, Listed ns v.val)
    (room : ns.length < Usize.max) (read : g.patterns.val[l.val]? = some v)
    (walk : Patterns.Expansion g v.val xs) (stop : Usize) :
    katlang_kernel.signature.lists.bound g s e own l stop ⦃ r => r.val.length ≤ ns.length ∧ ∀ x ∈ r.val, x.val ∈ ns ⦄ := by
  unfold katlang_kernel.signature.lists.bound
  step with Pool.fresh (· ∈ ns) ns (fun _ h => h) as ⟨t,pool⟩
  obtain ⟨z,start,ready⟩ := Patterns.start read walk
  rw [start,bind_ok]
  exact bound_loop world low table room stop xs z _ t ns true ready
    (walked names walk (names v (List.mem_of_getElem? read))) pool (by simp) (by simp)

private theorem excluding_loop (room : ns.length < Usize.max) : ∀ (xs : List graph.Name)
    (it : core.slice.iter.Iter graph.Name) t ws, Rest it xs → (∀ x ∈ xs, x.val ∈ ns) → Pool (· ∈ ns) t ws ns.length →
      signature.lists.excluding_loop it t ⦃ u => ∃ ws, Pool (· ∈ ns) u ws ns.length ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it t ws rest _ pool
    rw [signature.lists.excluding_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ws,pool⟩
  | cons x xs ih =>
    intro it t ws rest all pool
    obtain ⟨j,next,after⟩ := more rest
    rw [signature.lists.excluding_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    step with pool.insert room (x := x) (all x List.mem_cons_self) as ⟨fresh,u,ok⟩
    have later : ∀ y ∈ xs, y.val ∈ ns := fun y mem => all y (List.mem_cons_of_mem _ mem)
    cases fresh
    · exact ih j u ws after later (by simpa using ok)
    · exact ih j u _ after later (by simpa using ok.2)

/-- The names that a merge leaves out. -/
theorem excluding_runs (room : ns.length < Usize.max) (xs : Slice graph.Name) (all : ∀ x ∈ xs.val, x.val ∈ ns) :
    signature.lists.excluding xs ⦃ u => ∃ ws, Pool (· ∈ ns) u ws ns.length ⦄ := by
  unfold signature.lists.excluding
  step with Pool.fresh (· ∈ ns) ns (fun _ h => h) as ⟨t,pool⟩
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  exact excluding_loop room xs.val _ t ns (rest_start xs) all pool

private theorem before_loop (stop : Usize) : ∀ (xs : List graph.Pattern) (it : Cursor graph.Pattern)
    (out : alloc.vec.Vec graph.Pattern), Rest it.iter xs → it.count.val + xs.length ≤ Usize.max →
      out.val.length ≤ it.count.val →
      signature.lists.before_loop it stop out ⦃ z => z.val = out.val ++ xs.take (stop.val - it.count.val) ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it out rest _ _
    rw [signature.lists.before_loop.eq_def,last rest,bind_ok]
    exact returns rfl (by simp)
  | cons x xs ih =>
    intro it out rest size few
    simp only [List.length_cons] at size
    obtain ⟨j,next,after,count⟩ := advance rest (by simpa using size)
    rw [signature.lists.before_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · rename_i low
      have low : it.count.val < stop.val := low
      obtain ⟨z,run,eq⟩ := RustM2.push out x (by omega)
      rw [run,bind_ok]
      refine WP.spec_mono (ih j z after (by omega) (by rw [eq]; simp; omega)) fun r same => ?_
      obtain ⟨n,more⟩ : ∃ n, stop.val - it.count.val = n + 1 := ⟨stop.val - it.count.val - 1,by omega⟩
      rw [same,eq,more,show stop.val - j.count.val = n by omega]
      simp
    · rename_i high
      have high : ¬it.count.val < stop.val := high
      refine WP.spec_mono (ih j out after (by omega) (by omega)) fun r same => ?_
      rw [same,show stop.val - j.count.val = 0 by omega,show stop.val - it.count.val = 0 by omega]
      simp

/-- The entries before a place of a stored list. -/
theorem before_runs (read : g.patterns.val[l.val]? = some v) (stop : Usize) :
    signature.lists.before g l stop ⦃ z => z.val = v.val.take stop.val ⦄ := by
  unfold signature.lists.before
  step with items_low (List.getElem?_eq_some_iff.mp read).1 as ⟨s,x,found,eq⟩
  cases Option.some.inj (read.symm.trans found)
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  refine WP.spec_mono (before_loop stop v.val _ _ (by rw [← eq]; exact RustM2.rest_start s)
    (by simp) (by simp)) ?_
  intro z same
  simpa using same

end RustM4.Configured.SourceReplaying
