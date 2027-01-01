import Proofs.M4.SourceReplayingMerged

/-! The merge of one list without groups. The result has no groups either, and
it is not longer than its source. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

/-- No pattern of the list opens a group. -/
def Bare (ps : List graph.Pattern) : Prop := ∀ p ∈ ps, Patterns.child p = none

variable {g a b h : graph.Graph} {ns ws rs : List Nat} {out l : graph.Patterns}
  {c : signature.shapes.Composition} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {M N k : Nat} {v w : alloc.vec.Vec graph.Pattern} {p : graph.Pattern}

/-- A list without groups is its own walk. -/
theorem Bare.walk (h : Bare ps) (e : Patterns.Expansion g ps xs) : xs = ps := by
  have direct : ∀ qs : List graph.Pattern, Bare qs → Patterns.Expansion g qs qs := by
    intro qs
    induction qs with
    | nil => exact fun _ => .empty
    | cons q qs ih =>
      intro bare
      have here := bare q List.mem_cons_self
      have := Patterns.Expansion.node (g := g) (p := q) (ps := qs) (children := []) (below := []) (rest := qs)
        (by rw [here]; rfl) .empty (ih fun x mem => bare x (List.mem_cons_of_mem _ mem))
      simpa using this
  exact Patterns.Expansion.unique e (direct ps h)

/-- A sifting merge between two of its steps. The output is the last list. -/
structure Sifting (g : graph.Graph) (ns : List Nat) (k : Nat) (c : signature.shapes.Composition) (a : graph.Graph)
    (v : alloc.vec.Vec graph.Pattern) (fs : List signature.shapes.Step) : Prop where
  owner : c.owner = none
  output : c.output.val = g.patterns.val.length
  work : Stack c.work fs
  pool : ∃ ws, Pool (· ∈ ns) c.seen ws ns.length
  program : a = {g with patterns := a.patterns}
  stored : a.patterns.val = g.patterns.val ++ [v]
  bare : Bare v.val
  size : v.val.length ≤ k
  listed : Listed ns v.val

private theorem bare_item (w : World g s f t R) (few : ns.length < Usize.max) (state : Sifting g ns k c a v fs)
    (plain : Patterns.child p = none) (names : Listed ns [p]) (room : k < Usize.max) :
    signature.shapes.Composition.item c a s p c.output ⦃ c' b => c'.output = c.output ∧
      ∃ u, Sifting g ns (k+1) c' b u fs ⦄ := by
  have same : Sifting g ns (k+1) c a v fs := {state with size := state.size.trans (Nat.le_succ k)}
  unfold signature.shapes.Composition.item
  cases kind : p.kind
  case Bind x =>
    dsimp only
    step with reuses_runs w (c := c) (fun i eq => by rw [state.owner] at eq; cases eq) x.name as ⟨used⟩
    split
    · exact returns rfl ⟨rfl,v,same⟩
    have spell : spelled p = some x.name := by simp [spelled,kind]
    obtain ⟨known,located⟩ := names p List.mem_cons_self
    obtain ⟨word,low⟩ := known x.name spell
    obtain ⟨ws,pool⟩ := state.pool
    refine WP.spec_bind (pool.insert few word) ?_
    rintro ⟨fresh,seen⟩ after
    simp only [uncurry_apply_pair]
    have next : ∃ ws, Pool (· ∈ ns) seen ws ns.length := by
      cases fresh
      · exact ⟨_,by simpa using after⟩
      · exact ⟨_,by simpa using after.2⟩
    cases fresh
    · simp only [Bool.false_eq_true,ite_false]
      exact returns rfl ⟨rfl,v,⟨state.owner,state.output,state.work,next,state.program,state.stored,state.bare,
        state.size.trans (Nat.le_succ k),state.listed⟩⟩
    simp only [ite_true]
    refine via (fun z : graph.Mode × Bool => True) ?_ ?_
    · cases x.mode <;> exact returns rfl trivial
    rintro ⟨m,b3⟩ _
    simp only [uncurry_apply_pair]
    refine via (fun y : graph.Capture => y.name = x.name) ?_ ?_
    · split
      · exact WP.spec_mono (SourceChoosing.plain_runs _ _ _) fun _ h => h
      · exact returns rfl rfl
    intro y called
    have read : a.patterns.val[c.output.val]? = some v := by rw [state.stored,state.output]; simp
    have size := state.size
    step with put_runs read {p with kind := .Bind y} (by omega) as ⟨b,put⟩
    obtain ⟨u,readU,eq⟩ := put.added
    refine ⟨u,⟨state.owner,state.output,state.work,next,?_,?_,?_,?_,?_⟩⟩
    · rw [put.program,state.program]
    · apply List.ext_getElem?
      intro i
      by_cases last : i = c.output.val
      · subst last
        rw [readU,state.output]; simp
      · by_cases old : i < g.patterns.val.length
        · have at' : a.patterns.val[i]? = some g.patterns.val[i] := by
            rw [state.stored,List.getElem?_append_left old,List.getElem?_eq_getElem old]
          rw [put.kept i _ last at',List.getElem?_append_left old,List.getElem?_eq_getElem old]
        · have place := state.output
          have count : a.patterns.val.length = g.patterns.val.length + 1 := by rw [state.stored]; simp
          rw [List.getElem?_eq_none (by rw [put.count,count]; omega),
            List.getElem?_eq_none (by rw [List.length_append,List.length_singleton]; omega)]
    · rw [eq]
      intro q mem
      rcases List.mem_append.mp mem with old | new
      · exact state.bare q old
      · rw [List.mem_singleton] at new
        subst new
        rfl
    · rw [eq,List.length_append,List.length_singleton]; omega
    · rw [eq]
      refine state.listed.append ?_
      intro q mem
      rw [List.mem_singleton] at mem
      subst mem
      refine ⟨fun z spell' => ?_,located⟩
      have : z = y.name := by simpa [spelled] using spell'.symm
      rw [this,called]
      exact ⟨word,low⟩
  all_goals
    simp only [child_run,plain,bind_ok]
    exact returns rfl ⟨rfl,v,same⟩

private theorem sift_loop (world : World g s f t R) (few : ns.length < Usize.max) {L : alloc.vec.Vec graph.Pattern}
    (readL : g.patterns.val[l.val]? = some L) (bare : Bare L.val) (names : Listed ns L.val) :
    ∀ (z : Nat) (c : signature.shapes.Composition) (a : graph.Graph) (v : alloc.vec.Vec graph.Pattern) (i : Usize),
      L.val.length - i.val = z → i.val ≤ L.val.length →
      Sifting g ns i.val c a v [.Item l i c.output] →
      signature.shapes.Composition.merge_loop c a s ⦃ r => ∃ u,
        Sifting g ns L.val.length ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1⟩ r.2.2.2.2.2 u [] ⦄ := by
  intro z
  induction z with
  | zero | succ z ih =>
    intro c a v i left inside state
    have most := L.property
    have lowL := (List.getElem?_eq_some_iff.mp readL).1
    obtain ⟨q,pop,rest⟩ := state.work.pop
    rw [signature.shapes.Composition.merge_loop.eq_def,pop,bind_ok]
    simp only [uncurry_apply_pair]
    have keptL : a.patterns.val[l.val]? = some L := by rw [state.stored,List.getElem?_append_left lowL,readL]
    step with items_low (List.getElem?_eq_some_iff.mp keptL).1 as ⟨items,x,found,content⟩
    cases Option.some.inj (keptL.symm.trans found)
    step with fetched as ⟨e,at'⟩
    rw [content] at at'
    cases e with
    | none =>
      have done : i.val = L.val.length := by
        have := List.getElem?_eq_none_iff.mp at'.symm
        omega
      rw [signature.shapes.Composition.merge_loop.eq_def,Stack.nil rest,bind_ok]
      exact returns rfl ⟨v,state.owner,state.output,rest,state.pool,state.program,state.stored,state.bare,
        done ▸ state.size,state.listed⟩
    | some p =>
      have ahead : i.val < L.val.length := (List.getElem?_eq_some_iff.mp at'.symm).1
      first
      | omega
      | have mem : p ∈ L.val := List.mem_of_getElem? at'.symm
        have succ : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := RustM3.Layout.inc_val i (by omega)
        simp only [lift,bind_ok]
        step with push_runs rest _ (by simp only [List.length_nil]; omega) as ⟨q1,work⟩
        refine WP.spec_bind (bare_item (c := {c with work := q1}) world few
          ⟨state.owner,state.output,work,state.pool,state.program,state.stored,state.bare,state.size,state.listed⟩
          (bare p mem) (fun x hit => by rw [List.mem_singleton] at hit; exact hit ▸ names p mem) (by omega)) ?_
        rintro ⟨c1,b⟩ ⟨same,u,after⟩
        simp only [uncurry_apply_pair] at same after ⊢
        refine ih c1 b u _ (by rw [succ]; omega) (by rw [succ]; omega) ?_
        rw [succ,same]
        exact after

/-- Sifting one list without groups stores one more such list. -/
theorem sifted_runs (world : World g s f t R) (few : ns.length < Usize.max)
    (read : g.patterns.val[l.val]? = some v) (bare : Bare v.val) (names : Listed ns v.val)
    (room : g.patterns.val.length < Usize.max) {xs : Slice graph.Patterns} (one : xs.val = [l])
    {taken : scope.Index Unit} (pool : Pool (· ∈ ns) taken ws ns.length) :
    signature.shapes.merged g s xs taken ⦃ o h => h = {g with patterns := h.patterns} ∧
      o.val = g.patterns.val.length ∧ ∃ w, h.patterns.val = g.patterns.val ++ [w] ∧ Bare w.val ∧
        w.val.length ≤ v.val.length ∧ Listed ns w.val ⦄ := by
  unfold signature.shapes.merged
  step with Pool.fresh (· < g.patterns.val.length) (List.range g.patterns.val.length)
    (fun _ low => List.mem_range.mpr low) as ⟨groups,free⟩
  step with signature_runs g (alloc.vec.Vec.new graph.Pattern) room as ⟨id,b,laid⟩
  obtain ⟨q,start,blank⟩ := Stack.fresh signature.shapes.Step
  rw [start,bind_ok]
  obtain ⟨w,stored,twins⟩ := laid.added
  have nothing : w.val = [] := by
    have blank : (alloc.vec.Vec.new graph.Pattern).val = [] := rfl
    rw [blank] at twins
    cases eq : w.val with
    | nil => rfl
    | cons x xs => rw [eq] at twins; cases twins
  have place := laid.place
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  have rest := rest_start xs
  rw [one] at rest
  obtain ⟨j,next,after⟩ := more rest
  rw [signature.shapes.merged_loop.eq_def,next,bind_ok]
  simp only [uncurry_apply_pair]
  unfold signature.shapes.Composition.merge
  step with push_runs blank _ (by have := RustM2.room; simp only [List.length_nil]; omega) as ⟨q1,work⟩
  have zero : (0#usize).val = 0 := rfl
  have begin' : Sifting g ns (0#usize).val ⟨none,taken,groups,id,q1⟩ b w [.Item l 0#usize id] :=
    ⟨rfl,place,work,⟨ws,pool⟩,laid.program,stored,by rw [nothing]; intro p no; exact absurd no List.not_mem_nil,
      by rw [nothing]; simp,by rw [nothing]; intro p no; exact absurd no List.not_mem_nil⟩
  have loop := sift_loop world few read bare names _ _ b w 0#usize rfl (by omega) begin'
  refine WP.spec_bind (k := _) loop ?_
  rintro ⟨r1,r2,r3,r4,r5,r6⟩ ⟨u,last⟩
  simp only [bind_ok,uncurry_apply_pair] at last ⊢
  rw [signature.shapes.merged_loop.eq_def,exhausted after,bind_ok]
  simp only [bind_ok,uncurry_apply_pair]
  exact returns rfl ⟨last.program,last.output,u,last.stored,last.bare,last.size,last.listed⟩

end RustM4.Configured.SourceReplaying
