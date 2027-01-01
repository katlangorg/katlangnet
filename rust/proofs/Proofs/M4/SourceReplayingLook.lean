import Proofs.M4.SourceReplayingView

/-! The callees that one body lifts: each once, in written order. A second look finds the same
lists and adds none. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceScheduledRewriting (Titled)

variable {g h a b : graph.Graph} {M N H n c d B : Nat} {ns : List Nat} {S V W : catalog.Key → Prop} {l : graph.Patterns}
  {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop} {r : signature.Read}
  {p q : signature.replay.Replay} {y : signature.System} {m u : budget.Meter} {P Q act : signature.Read → Prop}

/-- One answer for each equation, and each one is a stored list. -/
structure Celled (g : graph.Graph) (y : signature.System) (p : signature.replay.Replay) : Prop where
  count : p.cells.val.length = y.equations.val.length
  stored : ∀ a ∈ p.cells.val, Shelved g a

theorem Celled.adds (e : Celled g y p) (more : Adds g h) : Celled h y p := ⟨e.count,fun a mem => (e.stored a mem).adds more⟩

theorem cell_runs (e : Celled g y p) {k : signature.Key} (low : k.val < y.equations.val.length) :
    signature.replay.Replay.cell p k ⦃ a => p.cells.val[k.val]? = some a ∧ Shelved g a ⦄ := by
  have read := List.getElem?_eq_getElem (by rw [e.count]; exact low : k.val < p.cells.val.length)
  unfold signature.replay.Replay.cell
  simp only [deref_val,fetch,read,bind_ok]
  exact returns rfl ⟨rfl,e.stored _ (List.mem_of_getElem? read)⟩

/-- The tables `V` know the list that the read `r` takes from outside the system. -/
def Known (t : overlay.Map) (g : graph.Graph) (y : signature.System) (V : catalog.Key → Prop) (r : signature.Read) : Prop :=
  ∀ ps, r.target = .External ps → signature.System.key y r.identity = .ok none → Viewed t g V r ps

theorem Known.later (e : Known t g y V r) (a : Titled t g) (adds : Adds g h) (sub : ∀ k, V k → W k) :
    Known t h y W r := fun ps eq none' => (e ps eq none').later a adds sub

/-- The list of one callee. At most one new list is made. -/
theorem list_runs (fit : Fit g y) (titled : Titled t g) (home : Worded g M N ns) (e : Listing g N H S p.lists n)
    (cells : Celled g y p) (owner : r.identity.val < g.bodies.val.length) (aim : Aimed g y.equations.val.length r.target)
    (room : n < Usize.max) (lists : g.patterns.val.length < Usize.max) :
    signature.replay.Replay.list p g t y r ⦃ l q h => Looked g M N H ns S (g.patterns.val.length + 1) (n+1) q.lists h ∧
      q = {p with lists := q.lists} ∧ l.val < h.patterns.val.length ∧ Known t h y (Has q.lists.views) r ∧
      ∀ k, Has p.lists.views k → Has q.lists.views k ⦄ := by
  have same : Looked g M N H ns S (g.patterns.val.length + 1) (n+1) p.lists g :=
    ⟨.refl g,home,e.mono le_rfl (Nat.le_succ n),by omega⟩
  unfold signature.replay.Replay.list
  obtain ⟨o,run,low⟩ := finishes (key_fit fit owner)
  rw [run,bind_ok]
  cases o with
  | some k =>
    dsimp only
    step with cell_runs cells (low k rfl) as ⟨a,_,stored⟩
    exact ⟨same,stored.2,fun ps _ none' => by (rw [run] at none'; cases Result.ok_injective none'),fun _ h => h⟩
  | none =>
    cases eq : r.target with
    | Equation k =>
      rw [eq] at aim
      dsimp only
      step with cell_runs cells aim as ⟨a,_,stored⟩
      exact ⟨same,stored.2,fun ps eq' _ => by (rw [eq] at eq'; cases eq'),fun _ h => h⟩
    | External ps =>
      rw [eq] at aim
      dsimp only
      refine WP.spec_bind (view_runs titled home e owner aim room lists) ?_
      rintro ⟨l,x,h⟩ ⟨looked,low',seen,old⟩
      exact returns rfl ⟨looked,rfl,low',fun ps' eq' _ => by rw [eq] at eq'; cases eq'; exact seen,old⟩

/-- A callee that the tables know gives its list again, and nothing changes. -/
theorem list_again (fit : Fit g y) (e : Listing g N H S p.lists n) (cells : Celled g y p)
    (owner : r.identity.val < g.bodies.val.length) (aim : Aimed g y.equations.val.length r.target)
    (known : Known t g y (Has p.lists.views) r) :
    signature.replay.Replay.list p g t y r ⦃ l q h => l.val < g.patterns.val.length ∧ q = p ∧ h = g ⦄ := by
  unfold signature.replay.Replay.list
  obtain ⟨o,run,low⟩ := finishes (key_fit fit owner)
  rw [run,bind_ok]
  cases o with
  | some k =>
    dsimp only
    step with cell_runs cells (low k rfl) as ⟨a,_,stored⟩
    exact stored.2
  | none =>
    cases eq : r.target with
    | Equation k =>
      rw [eq] at aim
      dsimp only
      step with cell_runs cells aim as ⟨a,_,stored⟩
      exact stored.2
    | External ps =>
      dsimp only
      refine WP.spec_bind (view_again e (known ps eq run)) ?_
      rintro ⟨l,x,h⟩ ⟨low',same,same'⟩
      simp only [uncurry_apply_pair] at low' same same' ⊢
      subst same same'
      exact returns rfl ⟨low',rfl,rfl⟩

/-! ## The first active read of each callee -/

/-- The first active read of each callee has the property `P`. `U` are the callees before. -/
def Firsts (act P : signature.Read → Prop) : (Nat → Prop) → List signature.Read → Prop
  | _, [] => True
  | U, r::rs => (act r → ¬U r.identity.val → P r) ∧ Firsts act P (fun i => U i ∨ act r ∧ i = r.identity.val) rs

theorem Firsts.mono (sub : ∀ r, P r → Q r) : ∀ {rs U}, Firsts act P U rs → Firsts act Q U rs
  | [], _, _ => trivial
  | _::_, _, e => ⟨fun on new => sub _ (e.1 on new),Firsts.mono sub e.2⟩

theorem Firsts.all (each : ∀ r, P r) : ∀ {rs U}, Firsts act P U rs
  | [], _ => trivial
  | _::_, _ => ⟨fun _ _ => each _,Firsts.all each⟩

/-- A lifted callee names its read, and its list is stored. -/
def Lifted (g : graph.Graph) (rs : List signature.Read) (z : signature.lists.Lift) : Prop :=
  z.list.val < g.patterns.val.length ∧ ∃ r, rs[z.read.val]? = some r ∧ z.callee = r.identity

/-- Whether the classes `cs` switch the read on. -/
def Active (cs : alloc.vec.Vec Bool) (r : signature.Read) : Prop :=
  signature.components.active r (alloc.vec.Vec.deref cs) = .ok true

/-- The walk over the reads. `I` is kept by each look and has room for `i` looks and `j` reads. -/
private theorem lifts_loop {rs : List signature.Read} {cs : alloc.vec.Vec Bool} (small : B < Usize.max)
    (most : rs.length ≤ Usize.max)
    {I : signature.replay.Replay → graph.Graph → Nat → Nat → Prop}
    {K : signature.replay.Replay → graph.Graph → signature.Read → Prop}
    (bodies : ∀ r ∈ rs, r.identity.val < B) (skip : ∀ p g i j, I p g i (j+1) → I p g i j)
    (look : ∀ p g i j r, I p g (i+1) (j+1) → p.classes = cs → r ∈ rs → P r →
      signature.replay.Replay.list p g t y r ⦃ l q h => I q h i j ∧ q.classes = cs ∧ l.val < h.patterns.val.length ∧
        g.patterns.val.length ≤ h.patterns.val.length ∧ K q h r ∧ ∀ r', K p g r' → K q h r' ⦄) :
    ∀ (zs done : List signature.Read) (it : Cursor signature.Read) (p : signature.replay.Replay) (g : graph.Graph)
      (m : budget.Meter) (out : alloc.vec.Vec signature.lists.Lift) (seen : scope.Index Unit) (U : Nat → Prop)
      (ws : List Nat), Rest it.iter zs → rs = done ++ zs → it.count.val = done.length → p.classes = cs →
      Pool (· < B) seen ws B → (∀ i : Usize, (∃ v, Entry seen i 0#usize v) ↔ U i.val) → I p g ws.length zs.length →
      Firsts (Active cs) P U zs → (∀ z ∈ out.val, Lifted g rs z) → out.val.length ≤ done.length →
      signature.replay.Replay.lifts_loop it p g t y m out seen ⦃ ls q h u => (∃ i, I q h i 0) ∧ q.classes = cs ∧
        (∀ z ∈ ls.val, Lifted h rs z) ∧ ls.val.length ≤ rs.length ∧ Later m u ∧ Firsts (Active cs) (K q h) U zs ∧
        (∀ r, K p g r → K q h r) ∧ g.patterns.val.length ≤ h.patterns.val.length ⦄ := by
  intro zs
  induction zs with
  | nil =>
    intro done it p g m out seen U ws rest split pos same pool used inv first good few
    rw [signature.replay.Replay.lifts_loop.eq_def,last rest,bind_ok]
    simp only [uncurry_apply_pair]
    have size : rs.length = done.length := by rw [split]; simp
    exact returns rfl ⟨⟨_,inv⟩,same,good,by omega,.refl m,trivial,fun _ k => k,le_rfl⟩
  | cons r zs ih =>
    intro done it p g m out seen U ws rest split pos same pool used inv first good few
    have size : rs.length = done.length + (zs.length + 1) := by rw [split]; simp
    have mem : r ∈ rs := by rw [split]; simp
    have here : rs[done.length]? = some r := by rw [split]; simp
    have split' : rs = (done ++ [r]) ++ zs := by rw [split]; simp
    obtain ⟨j,next,rest',pos'⟩ := advance rest (by simp only [List.length_cons]; omega)
    rw [signature.replay.Replay.lifts_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    have one : j.count.val = (done ++ [r]).length := by rw [pos',pos]; simp
    have more : out.val.length ≤ (done ++ [r]).length := few.trans (by simp)
    obtain ⟨b,run,_⟩ := finishes (active_runs r (alloc.vec.Vec.deref cs))
    rw [same,run,bind_ok]
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      have off : ¬Active cs r := fun on => by
        unfold Active at on
        rw [run] at on
        cases Result.ok_injective on
      refine WP.spec_mono (ih (done ++ [r]) j p g m out seen _ ws rest' split' one same pool (fun i => ?_)
        (skip _ _ _ _ inv) first.2 good more) ?_
      · rw [used i]
        exact ⟨.inl,fun e => e.resolve_right fun x => off x.1⟩
      · rintro ⟨ls,q,h,u⟩ ⟨a,b,c,d,e,f,g'⟩
        exact ⟨a,b,c,d,e,⟨fun on => absurd on off,f⟩,g'⟩
    simp only [ite_true]
    have on : Active cs r := run
    obtain ⟨fresh,z,run,_,new,change⟩ := Ownership.insert pool.table r.identity 0#usize () (by have := pool.room; omega)
    obtain ⟨⟨fresh',z'⟩,run',kept⟩ := finishes (pool.insert small (bodies r mem))
    cases Result.ok_injective (run.symm.trans run')
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    cases fresh
    · simp only [Bool.false_eq_true,ite_false] at change kept ⊢
      subst change
      have old : U r.identity.val := (used r.identity).mp (by
        by_contra no
        exact absurd (new.mpr no) (by simp))
      refine WP.spec_mono (ih (done ++ [r]) j p g m out z _ ws rest' split' one same pool (fun i => ?_)
        (skip _ _ _ _ inv) first.2 good more) ?_
      · rw [used i]
        exact ⟨.inl,fun e => e.elim id fun x => x.2 ▸ old⟩
      · rintro ⟨ls,q,h,u⟩ ⟨a,b,c,d,e,f,g'⟩
        exact ⟨a,b,c,d,e,⟨fun _ no => absurd old no,f⟩,g'⟩
    simp only [ite_true] at change kept ⊢
    obtain ⟨inside,pool'⟩ := kept
    have left := List.length_erase_of_mem inside
    have some := List.length_pos_of_mem inside
    have used' : ∀ i : Usize, (∃ v, Entry z i 0#usize v) ↔ (U i.val ∨ Active cs r ∧ i.val = r.identity.val) := by
      intro i
      constructor
      · rintro ⟨v,e⟩
        rcases (change.2 ..).mp e with e | ⟨rfl,_,_⟩
        · exact .inl ((used i).mp ⟨v,e⟩)
        · exact .inr ⟨on,rfl⟩
      · rintro (e | ⟨_,e⟩)
        · obtain ⟨v,e⟩ := (used i).mpr e
          exact ⟨v,(change.2 ..).mpr (.inl e)⟩
        · exact ⟨(),(change.2 ..).mpr (.inr ⟨UScalar.eq_of_val_eq e,rfl,trivial⟩)⟩
    have unused : ¬U r.identity.val := fun e => (new.mp rfl) ((used r.identity).mpr e)
    have inv' : I p g ((ws.erase r.identity.val).length + 1) (zs.length + 1) := by
      rw [left,Nat.sub_add_cancel some]
      exact inv
    refine WP.spec_bind (look p g _ _ r inv' same mem (first.1 on unused)) ?_
    rintro ⟨l,q,h⟩ ⟨inv1,same1,low,grown,known,keep⟩
    simp only [uncurry_apply_pair] at inv1 same1 low grown known keep ⊢
    have good1 : ∀ z ∈ out.val, Lifted h rs z := fun z hit => ⟨lt_of_lt_of_le (good z hit).1 grown,(good z hit).2⟩
    step with items_low low as ⟨s1,_,_,_⟩
    simp only [lift,bind_ok]
    step with SourceChoosing.read_runs as ⟨b2,m1,later,_⟩
    have done' : ∀ out1 : alloc.vec.Vec signature.lists.Lift, (∀ z ∈ out1.val, Lifted h rs z) →
        out1.val.length ≤ (done ++ [r]).length →
        signature.replay.Replay.lifts_loop j q h t y m1 out1 z ⦃ ls q' h' u => (∃ i, I q' h' i 0) ∧ q'.classes = cs ∧
          (∀ z ∈ ls.val, Lifted h' rs z) ∧ ls.val.length ≤ rs.length ∧ Later m u ∧ Firsts (Active cs) (K q' h') U (r::zs) ∧
          (∀ r, K p g r → K q' h' r) ∧ g.patterns.val.length ≤ h'.patterns.val.length ⦄ := by
      intro out1 good2 few2
      refine WP.spec_mono (ih (done ++ [r]) j q h m1 out1 z _ _ rest' split' one same1 pool' used' inv1 first.2 good2 few2) ?_
      rintro ⟨ls,q',h',u⟩ ⟨a,b,c,d,e,f,g',k⟩
      exact ⟨a,b,c,d,later.trans e,⟨fun _ _ => g' _ known,f⟩,fun r' k => g' r' (keep r' k),grown.trans k⟩
    split
    · step with requires_low low as ⟨b3⟩
      split
      · obtain ⟨out1,push,eq⟩ := RustM2.push out (⟨it.count,r.identity,l⟩ : signature.lists.Lift) (by omega)
        rw [push,bind_ok]
        refine done' out1 (fun z hit => ?_) (by rw [eq]; simp; omega)
        rw [eq,List.mem_append,List.mem_singleton] at hit
        rcases hit with old | rfl
        · exact good1 z old
        · exact ⟨low,r,by rw [pos]; exact here,rfl⟩
      · exact done' out good1 more
    · exact done' out good1 more

private theorem begun (B : Nat) : ∃ t, scope.Index.new Unit = .ok t ∧
    Pool (· < B) t (List.range B) B ∧ ∀ i : Usize, (∃ v, Entry t i 0#usize v) ↔ False := by
  obtain ⟨t,run,ok,empty,none'⟩ := Ownership.empty Unit
  exact ⟨t,run,⟨ok,fun x low => .inr (List.mem_range.mpr low),by simp [empty]⟩,
    fun i => ⟨fun ⟨v,e⟩ => (nomatch (none' i 0#usize v).mpr e),False.elim⟩⟩

/-- The callees of one body. At most one new list is made for each body of the program. -/
theorem lifts_runs (fit : Fit g y) (titled : Titled t g) (home : Worded g M N ns) (e : Listing g N H S p.lists n)
    (cells : Celled g y p) {k : signature.Key} {x : signature.Equation} (read : y.equations.val[k.val]? = some x)
    (room : n + x.reads.val.length < Usize.max) (lists : g.patterns.val.length + g.bodies.val.length < Usize.max) :
    signature.replay.Replay.lifts p g t y k m ⦃ ls q h u =>
      Looked g M N H ns S (g.patterns.val.length + g.bodies.val.length) (n + x.reads.val.length) q.lists h ∧
      q = {p with lists := q.lists} ∧ (∀ z ∈ ls.val, Lifted h x.reads.val z) ∧ ls.val.length ≤ x.reads.val.length ∧
      Later m u ∧ Firsts (Active p.classes) (Known t h y (Has q.lists.views)) (fun _ => False) x.reads.val ∧
      ∀ k, Has p.lists.views k → Has q.lists.views k ⦄ := by
  have low := (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨z,run,pool,used⟩ := begun g.bodies.val.length
  obtain ⟨x',run',read',_,_,reads⟩ := finishes (equation_fit fit low)
  cases Option.some.inj (read.symm.trans read')
  have d : (alloc.vec.Vec.deref x.reads).val = x.reads.val := Slice.from_val _ _
  unfold signature.replay.Replay.lifts
  rw [run,bind_ok,run',bind_ok]
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  refine WP.spec_mono (lifts_loop (B := g.bodies.val.length) (by omega) x.reads.property
    (I := fun q h i j => Looked g M N H ns S (g.patterns.val.length + g.bodies.val.length - i)
        (n + x.reads.val.length - j) q.lists h ∧ q = {p with lists := q.lists} ∧ i ≤ g.bodies.val.length ∧
        j ≤ x.reads.val.length ∧ ∀ k, Has p.lists.views k → Has q.lists.views k)
    (K := fun q h r => Known t h y (Has q.lists.views) r) (P := fun _ => True) (fun r mem => (reads r mem).2.1)
    (fun q h i j inv => ?_) (fun q h i j r inv same mem _ => ?_) x.reads.val [] _ p g m _ z (fun _ => False)
    (List.range g.bodies.val.length) (by rw [← d]; exact rest_start _) rfl rfl rfl pool used ?_ (.all fun _ => trivial)
    (by simp) (by simp)) ?_
  · obtain ⟨looked,eq,one,two,old⟩ := inv
    exact ⟨⟨looked.adds,looked.home,looked.tables.mono le_rfl (by omega),looked.lists⟩,eq,one,by omega,old⟩
  · obtain ⟨looked,eq,one,two,old⟩ := inv
    have few := looked.lists
    have count : h.bodies.val.length = g.bodies.val.length := by rw [looked.adds.program]
    have cells' : Celled h y q := by rw [eq]; exact ⟨cells.count,(cells.adds looked.adds).stored⟩
    obtain ⟨_,owner,aim⟩ := (fit.adds looked.adds).reads x (List.mem_of_getElem? read) r mem
    refine WP.spec_mono (list_runs (fit.adds looked.adds) (titled_more titled looked.adds) looked.home looked.tables cells' owner aim (by omega) (by omega)) ?_
    rintro ⟨l,q',h'⟩ ⟨looked',eq',low',known,old'⟩
    have few' := looked'.lists
    refine ⟨⟨⟨looked.adds.trans looked'.adds,looked'.home,looked'.tables.mono le_rfl (by omega),by omega⟩,?_,by omega,by omega,
      fun k hit => old' k (old k hit)⟩,?_,low',looked'.adds.count,known,
      fun r' seen => seen.later (titled_more titled looked.adds) looked'.adds old'⟩
    · show q' = _
      rw [eq',eq]
    · rw [eq']; exact same
  · have full := List.length_range (n := g.bodies.val.length)
    exact ⟨⟨.refl g,home,e.mono le_rfl (by omega),by omega⟩,rfl,full.le,le_rfl,fun _ h => h⟩
  · rintro ⟨ls,q,h,u⟩ ⟨⟨i,looked,eq,_,_,old⟩,_,good,few,later,firsts,_,_⟩
    exact ⟨⟨looked.adds,looked.home,looked.tables.mono le_rfl (by omega),looked.lists.trans (by omega)⟩,eq,good,few,later,
      firsts,old⟩

/-- A body whose callees are all known gives them again, and nothing changes. -/
theorem lifts_again (fit : Fit g y) (e : Listing g N H S p.lists n) (cells : Celled g y p) {k : signature.Key}
    {x : signature.Equation} (read : y.equations.val[k.val]? = some x) (small : g.bodies.val.length < Usize.max)
    (known : Firsts (Active p.classes) (Known t g y (Has p.lists.views)) (fun _ => False) x.reads.val) :
    signature.replay.Replay.lifts p g t y k m ⦃ ls q h u => q = p ∧ h = g ∧ (∀ z ∈ ls.val, Lifted g x.reads.val z) ∧
      ls.val.length ≤ x.reads.val.length ∧ Later m u ⦄ := by
  have low := (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨z,run,pool,used⟩ := begun g.bodies.val.length
  obtain ⟨x',run',read',_,_,reads⟩ := finishes (equation_fit fit low)
  cases Option.some.inj (read.symm.trans read')
  have d : (alloc.vec.Vec.deref x.reads).val = x.reads.val := Slice.from_val _ _
  unfold signature.replay.Replay.lifts
  rw [run,bind_ok,run',bind_ok]
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  refine WP.spec_mono (lifts_loop small x.reads.property (I := fun q h _ _ => q = p ∧ h = g)
    (K := fun _ _ _ => True) (P := Known t g y (Has p.lists.views)) (fun r mem => (reads r mem).2.1)
    (fun _ _ _ _ inv => inv) (fun q h i j r inv same mem seen => ?_) x.reads.val [] _ p g m _ z (fun _ => False)
    (List.range g.bodies.val.length) (by rw [← d]; exact rest_start _) rfl rfl rfl pool used ⟨rfl,rfl⟩ known
    (by simp) (by simp)) ?_
  · obtain ⟨rfl,rfl⟩ := inv
    obtain ⟨_,owner,aim⟩ := reads r mem
    refine WP.spec_mono (list_again fit e cells owner aim seen) ?_
    rintro ⟨l,q',h'⟩ ⟨low',rfl,rfl⟩
    exact ⟨⟨rfl,rfl⟩,same,low',le_rfl,trivial,fun _ _ => trivial⟩
  · rintro ⟨ls,q,h,u⟩ ⟨⟨_,rfl,rfl⟩,_,good,few,later,_⟩
    exact ⟨rfl,rfl,good,few,later⟩

end RustM4.Configured.SourceReplaying
