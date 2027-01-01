import Proofs.M4.SourceScheduledRewritingDetect

/-! Detect one level and then all ordered bodies. The expressions of a level
are taken from the last to the first, its holders and the body itself are
published, and an inferring body gets a list of plain binders. -/

namespace RustM4.Configured.SourceScheduledRewriting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement Access.Root
open SourceScheduledResolution (Whole truly)
open Host.Storage (TermAddress)

variable {b g h k : graph.Graph} {m u v : overlay.Map} {n : graph.Node} {s : scope.Scopes}
  {f : «structure».Facts} {Q : Nat → overlay.Origin → Prop} {x y i r c j d N : Nat}
  {id : graph.Instance}

/-- A binder of a new parameter list. -/
def Binder (N : Nat) (p : graph.Pattern) : Prop :=
  (∃ c, p.kind = .Bind c ∧ c.name.val < N) ∧ p.written = none

/-- What the parameter lists keep. Room for `j` more lists is left. -/
structure Lists (N : Nat) (b g : graph.Graph) (z j : Nat) : Prop where
  room : g.patterns.val.length + j ≤ z
  small : z ≤ Usize.max
  fresh : ∀ (i : Nat) v, b.patterns.val.length ≤ i → g.patterns.val[i]? = some v →
    2 * v.val.length ≤ Usize.max ∧ ∀ p ∈ v.val, Binder N p

theorem Lists.same {z : Nat} (h : Lists N b g z j) (eq : k.patterns = g.patterns) : Lists N b k z j :=
  ⟨by rw [eq]; exact h.room,h.small,by rw [eq]; exact h.fresh⟩

private theorem binders (i : graph.Patterns) : ∀ (v : alloc.vec.Vec graph.Pattern) (j : Usize),
    (∀ p ∈ v.val, Binder N p) →
      Returns (fun w => ∀ p ∈ w.val, Binder N p) (graph.Graph.signature_loop v i j) := by
  apply graph.Graph.signature_loop.fixpoint_induct i
    (motive := fun loop => ∀ v j, (∀ p ∈ v.val, Binder N p) →
      Returns (fun w => ∀ p ∈ w.val, Binder N p) (loop v j))
  · frame_admissible
  intro loop ih v j all w run
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice graph.Pattern)
      v.slice j = .ok (v.val[j.val]?,v.slice.set_opt j) := RustM3.update _ _
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,write] at run
  cases read : v.val[j.val]? with
  | none =>
    rw [read] at run
    dsimp only at run
    cases Result.ok_injective run
    simpa [RustM3.Slots.untouched] using all
  | some p =>
    rw [read] at run
    dsimp only at run
    obtain ⟨⟨q,kind,low⟩,written⟩ := all p (List.mem_of_getElem? read)
    rw [kind] at run
    dsimp only at run
    obtain ⟨t,step,run⟩ := returned run
    obtain ⟨e,first,step⟩ := returned step
    obtain ⟨q',change,step⟩ := returned step
    cases Result.ok_injective step
    have same : q'.name = q.name := by
      split at change <;> cases Result.ok_injective change <;> rfl
    refine ih (RustM3.write v j {p with kind := .Bind q'}) _ ?_ _ run
    intro z hit
    rw [RustM3.write_val] at hit
    rcases List.mem_or_eq_of_mem_set hit with hit | rfl
    · exact all z hit
    · exact ⟨⟨q',rfl,same ▸ low⟩,written⟩

/-- The names of the facts read only the declarations. -/
theorem naming_same (same : g.members = b.members) (f : «structure».Facts) (n : graph.Node) :
    «structure».queries.Facts.completed_naming f g n =
      «structure».queries.Facts.completed_naming f b n := by
  have property : graph.Graph.property g = graph.Graph.property b := by
    funext m
    unfold graph.Graph.property
    rw [same]
  have named : ∀ m, «structure».queries.Facts.named_by f g n m =
      «structure».queries.Facts.named_by f b n m := by
    intro m
    unfold «structure».queries.Facts.named_by
    rw [property]
  have naming : «structure».queries.Facts.naming f g n = «structure».queries.Facts.naming f b n := by
    unfold «structure».queries.Facts.naming
    simp only [named]
  have last : ∀ m, «structure».Facts.recovered_member f g m =
      «structure».Facts.recovered_member f b m := by
    intro m
    unfold «structure».Facts.recovered_member
    rw [property]
  unfold «structure».queries.Facts.completed_naming
  simp only [naming,named,last]

private theorem named_runs (q : Known b s f) (at_ : Written b n) {m : graph.Member}
    (low : m.val < b.members.val.length) :
    «structure».queries.Facts.named_by f b n m ⦃ o => ∀ z, o = some z → Written b z ⦄ := by
  unfold «structure».queries.Facts.named_by
  refine via _ (property_runs q.ground low) (fun p inside => ?_)
  refine via _ (summary_runs q.held inside) (fun x ok => ?_)
  cases eq : x.naming with
  | none =>
    refine returns rfl ?_
    rintro z ⟨⟩
    exact at_
  | some z =>
    refine returns rfl ?_
    rintro _ ⟨⟩
    exact q.names x (List.mem_of_getElem? ok.1) z eq

/-- The recorded name of an expression is a loaded expression. -/
theorem completed_runs (q : Known b s f) (at_ : Written b n) :
    «structure».queries.Facts.completed_naming f b n ⦃ o => ∀ z, o = some z → Written b z ⦄ := by
  have plain : «structure».queries.Facts.naming f b n ⦃ o => ∀ z, o = some z → Written b z ⦄ := by
    unfold «structure».queries.Facts.naming
    refine via _ (reference_runs q.held at_) (fun r ok => ?_)
    refine via _ (member_of _ ok.2.resolution) (fun o low => ?_)
    cases o with
    | some m => exact named_runs q at_ (low m rfl)
    | none =>
      have route := ok.2.route
      cases eq : r.route <;> rw [eq] at route <;> try exact returns rfl (by simp)
      exact named_runs q at_ route
  unfold «structure».queries.Facts.completed_naming
  refine via _ (reference_runs q.held at_) (fun r ok => ?_)
  have good := ok.2.resolution
  cases eq : r.resolution <;> rw [eq] at good <;> try exact plain
  rename_i m
  dsimp only
  refine via (fun z => z.val < b.members.val.length) ?_ (fun z low => named_runs q at_ low)
  unfold «structure».Facts.recovered_member scope.Index.len
  rw [bind_ok]
  split
  · refine via (fun _ => True) (truly (property_runs q.ground good)) (fun p _ => ?_)
    refine via _ (index_runs q.recovered.1 p.owner p.name) (fun o hit => ?_)
    cases o with
    | none => exact returns rfl good
    | some last =>
      obtain ⟨_,_,_,_,_,at'⟩ := hit last rfl
      exact returns rfl (q.recovered.2 last (List.mem_of_getElem? at'))
  · exact returns rfl good

theorem State.renamed (h : State Q b x y m g i r c) (t : scope.Index graph.Node) :
    State Q b x y {m with named := t} g i r c :=
  ⟨h.under,h.inside,⟨h.placed.length,h.placed.origins,h.placed.targets,h.placed.routes⟩,h.left,h.sinks⟩

/-- The new form of a loaded expression is stored in its place. -/
theorem State.settle (h : State (Source b s) b x y m g i r c) (low : n.val < g.nodes.val.length)
    {z : graph.Node} (inside : z.val < g.nodes.val.length) :
    ∃ p, m.places.val[n.val]? = some p ∧
      State (Source b s) b x y {m with places := RustM3.write m.places n {p with detected := z}}
        g i r c := by
  obtain ⟨p,read⟩ : ∃ p, m.places.val[n.val]? = some p :=
    ⟨_,List.getElem?_eq_getElem (h.placed.length.symm ▸ low : n.val < m.places.val.length)⟩
  let q : overlay.Place := {p with detected := z}
  have write := RustM3.write_val m.places n q
  refine ⟨p,read,h.under,h.inside,h.placed.set write ?_ ?_ ?_,h.left,h.sinks⟩
  · intro w same old
    cases Option.some.inj (read.symm.trans same)
    exact old
  · exact ⟨inside,(h.placed.targets p (List.mem_of_getElem? read)).2⟩
  · exact h.placed.routes p (List.mem_of_getElem? read)

/-- The recorded expressions of one level, from the last to the first. -/
theorem occurrences_runs (q : Known b s f) (vs : alloc.vec.Vec graph.Node)
    (all : ∀ n ∈ vs.val, Used s n) : ∀ (i : Nat) (w : Usize) (m : overlay.Map) (g : graph.Graph),
      w.val = i → i ≤ vs.val.length → State (Source b s) b x y m g (j + 2*i) (r + i) (c + i) →
      Named b (d + i) m → overlay.Map.level_loop0 m g f s vs w
        ⦃ u h => State (Source b s) b x y u h j r c ∧ Named b d u ∧ h.patterns = g.patterns ⦄ := by
  intro i
  induction i with
  | zero =>
    intro w m g zero _ p names
    rw [overlay.Map.level_loop0.eq_def]
    rw [ite_eq_right (by scalar_tac)]
    exact returns rfl ⟨p,names,rfl⟩
  | succ i ih =>
    intro w m g size low p names
    rw [overlay.Map.level_loop0.eq_def]
    rw [ite_eq_left (by scalar_tac)]
    have less : (core.num.Usize.saturating_sub w 1#usize).val = i := by
      rw [RustM3.sub_val]
      simp [size]
    simp only [lift,bind_ok]
    have read := List.getElem?_eq_getElem (less ▸ low : (core.num.Usize.saturating_sub w 1#usize).val < vs.val.length)
    simp only [fetch,deref_val,read,bind_ok]
    generalize vs.val[(core.num.Usize.saturating_sub w 1#usize).val] = n at read
    have use := all n (List.mem_of_getElem? read)
    obtain ⟨l,mem,hit⟩ := id use
    have at_ := (q.uses l mem n hit).written
    obtain ⟨⟨new,u,g1⟩,run,inside,state,move⟩ := finishes (State.detector (i := j + 2*i)
      (r := r+i) (c := c+i) (p.weaken (by omega) (by omega) (by omega)) q use)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    rw [naming_same (state.under.stable.members) f n]
    refine via _ (completed_runs q at_) (fun o good => ?_)
    have place : ∀ (t : scope.Index graph.Node), Named b (d + i) {u with named := t} →
        (let (s1,back) := alloc.vec.Vec.deref_mut u.places
         do
          let (o2,put) ← core.slice.Slice.get_mut
            (core.slice.index.SliceIndexUsizeSlice overlay.Place) s1 n
          let v1 ← match o2 with
            | none => .ok (back (put none))
            | some place => .ok (back (put (some {place with detected := new})))
          let self3 ← overlay.Map.replace {places := v1, named := t} n new
          overlay.Map.level_loop0 self3 g1 f s vs (core.num.Usize.saturating_sub w 1#usize))
        ⦃ u h => State (Source b s) b x y u h j r c ∧ Named b d u ∧ h.patterns = g.patterns ⦄ := by
      intro t ok
      have here : n.val < g1.nodes.val.length := (state.under.written at_).low
      obtain ⟨p',read,next⟩ := (state.renamed t).settle here inside
      simp only [alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,place_edit]
      rw [show u.places.val[n.val]? = some p' from read]
      simp only [bind_ok]
      obtain ⟨u2,run,last,shift⟩ := finishes (next.replace here inside)
      refine via (fun z => z = u2) (returns run rfl) (fun z same => ?_)
      subst same
      have kept : Named b (d + i) z := by
        have := shift.named
        exact ⟨by rw [this]; exact ok.aligned,by rw [this]; exact ok.written,by rw [this]; exact ok.room⟩
      obtain ⟨⟨a,e⟩,run,one,two,three⟩ := finishes (ih _ z g1 less (by omega) last kept)
      exact returns run ⟨one,two,three.trans move.patterns⟩
    have old := move.named
    cases o with
    | none =>
      rw [bind_ok]
      simp only [uncurry_apply_pair]
      have := place u.named ⟨by rw [old]; exact names.aligned,by rw [old]; exact names.written,by
        have := names.room
        change u.named.entries.val.length + _ ≤ _
        rw [old]
        omega⟩
      exact this
    | some z =>
      have room := names.room
      obtain ⟨fresh,t,run,ok,_,change⟩ := Ownership.insert (t := u.named)
        (by rw [old]; exact names.aligned) new 0#usize z (by rw [old]; omega)
      dsimp only
      rw [run]
      simp only [bind_ok,uncurry_apply_pair]
      refine place t ⟨ok,?_,?_⟩
      · intro e hit
        change e ∈ t.entries.val at hit
        cases fresh with
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte] at change
          rw [change,old] at hit
          exact names.written e hit
        | true =>
          simp only [↓reduceIte] at change
          rw [change.1,old,List.mem_append,List.mem_singleton] at hit
          rcases hit with hit | rfl
          · exact names.written e hit
          · exact good e rfl
      · change t.entries.val.length + _ ≤ _
        cases fresh with
        | false =>
          simp only [Bool.false_eq_true,↓reduceIte] at change
          rw [change,old]
          omega
        | true =>
          simp only [↓reduceIte] at change
          rw [change.1,old,List.length_append,List.length_singleton]
          omega

/-- One edited body with stored fields. -/
theorem State.edit (p : State Q b x y m g i r c) {a z : graph.Algorithm}
    (read : g.bodies.val[id.val]? = some a) (same : Access.Placement.retained z = Access.Placement.retained a)
    (ok : Host.Bounds.Body g g.bodies.val.length z) :
    State Q b x y m (Lowering.put g id z) i r c ∧ Under g (Lowering.put g id z) := by
  have under : Under g (Lowering.put g id z) :=
    ⟨.edit (Lowering.edit read) z same,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,
      List.prefix_refl _⟩
  obtain ⟨a1,d,e,l,k⟩ := p
  refine ⟨⟨a1.trans under,⟨?_,fun q hit => under.term (d.terms q hit),d.rows,d.operands,d.chains⟩,
    e,⟨l.nodes,l.rows,l.links,l.small,l.wide⟩,k⟩,under⟩
  intro q hit
  change q ∈ (RustM3.write g.bodies id z).val at hit
  rw [RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with hit | rfl
  · exact under.body (d.bodies q hit)
  · exact under.body ok

/-- The rows of one body with the current forms of their entries. -/
theorem State.publish (p : State Q b x y m g i (r+2) c) (low : id.val < g.bodies.val.length) :
    overlay.Map.publish m g id ⦃ h => State Q b x y m h i r c ∧ Under g h ∧
      h.patterns = g.patterns ⦄ := by
  have read := List.getElem?_eq_getElem low
  generalize g.bodies.val[id.val] = a at read
  have ok := p.inside.bodies a (List.mem_of_getElem? read)
  unfold overlay.Map.publish
  rw [(Admit.body_iff ..).mpr read,bind_ok]
  obtain ⟨⟨o,g1⟩,run,one,state,move,_⟩ := finishes (State.bundle (r := r+1) p ok.1)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  obtain ⟨⟨q,g2⟩,run,two,state,next,_⟩ := finishes (State.bundle (r := r) state
    (ok.2.1.trans_le move.under.rows.length_le))
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have again : g2.bodies.val[id.val]? = some a := by rw [next.bodies,move.bodies]; exact read
  rw [Lowering.edit again,bind_ok]
  simp only [uncurry_apply_pair]
  have all := (move.trans next).under
  have valid := all.body ok
  obtain ⟨last,under⟩ := state.edit (z := {a with opens := o, output := q}) again rfl
    ⟨one.trans_le next.under.rows.length_le,two,valid.2.2.1,valid.2.2.2.1,valid.2.2.2.2.1,
      valid.2.2.2.2.2⟩
  exact returns rfl ⟨last,all.trans under,next.patterns.trans move.patterns⟩

/-- How often a list of rows enters another holder. -/
def turns (id : graph.Instance) : graph.Instance → List scope.Row → Nat
  | _,[] => 0
  | prev,z :: zs => (if z.container ≠ id ∧ prev ≠ z.container then 1 else 0) + turns id z.container zs

/-- The holders that one level enters. -/
def entered (s : scope.Scopes) (id : graph.Instance) : Nat :=
  match s.levels.val[id.val]? with
  | some l => turns id id l.written.val
  | none => 0

private theorem holders_runs (id : graph.Instance) : ∀ (zs : List scope.Row)
    (it : core.slice.iter.Iter scope.Row) (g : graph.Graph) (prev : graph.Instance), Rest it zs →
      (∀ z ∈ zs, z.container.val < b.bodies.val.length) →
      State Q b x y m g i (r + 2 * turns id prev zs) c →
      overlay.Map.level_loop1 it m g id prev ⦃ h o => o = id ∧ State Q b x y m h i r c ∧
        Under g h ∧ h.patterns = g.patterns ⦄ := by
  intro zs
  induction zs with
  | nil =>
    intro it g prev pending _ p
    rw [overlay.Map.level_loop1.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨rfl,p,.refl g,rfl⟩
  | cons z zs ih =>
    intro it g prev pending low p
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have rest : ∀ g, State Q b x y m g i (r + 2 * turns id z.container zs) c →
        overlay.Map.level_loop1 next m g id z.container ⦃ h o => o = id ∧ State Q b x y m h i r c ∧
          Under g h ∧ h.patterns = g.patterns ⦄ :=
      fun g ok => ih next g z.container later (fun w hit => low w (List.mem_cons_of_mem _ hit)) ok
    rw [overlay.Map.level_loop1.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    split
    · rename_i other
      split
      · rename_i change
        have apart : z.container ≠ id ∧ prev ≠ z.container := by simpa using And.intro other change
        have cost : turns id prev (z :: zs) = 1 + turns id z.container zs := by
          simp only [turns,apart,ne_eq,not_false_eq_true,and_self,↓reduceIte]
        obtain ⟨h,run,one,two,three⟩ := finishes (State.publish (id := z.container)
          (r := r + 2 * turns id z.container zs) (p.weaken le_rfl (by omega) le_rfl)
          (by rw [p.under.count]; exact low z List.mem_cons_self))
        rw [run,bind_ok]
        obtain ⟨⟨e,o⟩,run,four,five,six,seven⟩ := finishes (rest h one)
        exact returns run ⟨four,five,two.trans six,seven.trans three⟩
      · exact rest g (p.weaken le_rfl (by simp only [turns]; omega) le_rfl)
    · exact rest g (p.weaken le_rfl (by simp only [turns]; omega) le_rfl)

private theorem inputs_runs (q : Ground b s d) (low : id.val < b.bodies.val.length)
    (words : ∀ n o, scope.Scopes.binding s id n = .ok (some o) → o.capture.name.val < N) :
    ∀ (zs : List «structure».Input) (it : core.slice.iter.Iter «structure».Input)
      (list : alloc.vec.Vec graph.Pattern), Rest it zs → list.val.length + zs.length ≤ Usize.max →
      (∀ p ∈ list.val, Binder N p) → overlay.Map.level_loop2 it s id list
        ⦃ w => (∀ p ∈ w.val, Binder N p) ∧ w.val.length ≤ list.val.length + zs.length ⦄ := by
  intro zs
  induction zs with
  | nil =>
    intro it list pending _ all
    rw [overlay.Map.level_loop2.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨all,le_rfl⟩
  | cons z zs ih =>
    intro it list pending room all
    obtain ⟨next,get,later⟩ := RustM2.more pending
    rw [List.length_cons] at room ⊢
    rw [overlay.Map.level_loop2.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    obtain ⟨o,run,_⟩ := finishes (binding_runs q low z.name)
    rw [run,bind_ok]
    cases o with
    | none =>
      obtain ⟨w,run,one,two⟩ := finishes (ih next list later (by omega) all)
      exact returns run ⟨one,by omega⟩
    | some o =>
      dsimp only
      obtain ⟨list',push,eq⟩ := RustM2.push list (⟨.Bind o.capture,none,o.origin⟩ : graph.Pattern)
        (by omega)
      rw [push,bind_ok]
      have size : list'.val.length = list.val.length + 1 := by simp [eq]
      obtain ⟨w,run,one,two⟩ := finishes (ih next list' later (by omega) (by
        intro p hit
        rw [eq,List.mem_append,List.mem_singleton] at hit
        rcases hit with hit | rfl
        · exact all p hit
        · exact ⟨⟨o.capture,rfl,words _ _ run⟩,rfl⟩))
      exact returns run ⟨one,by omega⟩

/-- What one ordered body offers beside the common facts. -/
structure Body (N : Nat) (b : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (id : graph.Instance)
    (l : scope.Level) (e t : Nat) : Prop where
  low : id.val < b.bodies.val.length
  read : s.levels.val[id.val]? = some l
  uses : l.occurrences.val.length = e
  turns : turns id id l.written.val = t
  holders : ∀ r ∈ l.written.val, r.container.val < b.bodies.val.length
  inputs : ∀ x, f.summaries.val[id.val]? = some x → 2 * x.inputs.val.length ≤ Usize.max
  words : ∀ n o, scope.Scopes.binding s id n = .ok (some o) →
    o.capture.name.val < N

theorem level_runs' (q : Known b s f) {l : scope.Level} {e t z : Nat} (here : Body N b s f id l e t)
    (p : State (Source b s) b x y m g (i + 2*e) (r + e + 2*(t+1)) (c + e)) (names : Named b (d + e) m)
    (lists : Lists N b g z (j+1)) :
    overlay.Map.level m g f s id ⦃ u h => State (Source b s) b x y u h i r c ∧ Named b d u ∧
      Lists N b h z j ⦄ := by
  obtain ⟨low,read,uses,turn,holders,inputs,words⟩ := here
  subst uses turn
  unfold overlay.Map.level
  rw [(SourceScheduledTables.level_iff _).mpr read,bind_ok]
  dsimp only
  have mem := List.mem_of_getElem? read
  obtain ⟨⟨u,g1⟩,run,state,named,same⟩ := finishes (occurrences_runs q l.occurrences
    (fun n hit => ⟨l,mem,hit⟩) l.occurrences.val.length (alloc.vec.Vec.len l.occurrences) m g
    (by simp) le_rfl (j := i) (r := r + 2*(turns id id l.written.val + 1)) (c := c) (d := d)
    (p.weaken le_rfl (by omega) le_rfl) names)
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  refine via _ (iter_runs l.written) (fun it pending => ?_)
  obtain ⟨⟨g2,o⟩,run,eq,state',under,same'⟩ := finishes (holders_runs (r := r+2) id l.written.val it g1 id
    pending holders (state.weaken le_rfl (by omega) le_rfl))
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  subst eq
  obtain ⟨g3,run',state,_,same''⟩ := finishes (state'.publish (id := o)
    (by rw [state'.under.count]; exact low))
  rw [run',bind_ok]
  have lists : Lists N b g3 z (j+1) := lists.same (same''.trans (same'.trans same))
  refine via _ (summary_runs q.held low) (fun w ok => ?_)
  refine via (fun _ => True) (returns rfl trivial) (fun empty _ => ?_)
  split
  · exact returns rfl ⟨state,named,by have := lists.room; omega,lists.small,lists.fresh⟩
  have half := inputs w ok.1
  refine via _ (iter_runs w.inputs) (fun it pending => ?_)
  obtain ⟨list,run,all,size⟩ := finishes (inputs_runs q.ground low words w.inputs.val it
    (alloc.vec.Vec.new graph.Pattern) pending (by simp) (by simp))
  rw [run,bind_ok]
  have room := lists.room
  have small := lists.small
  obtain ⟨new,v,g4,run,place,patterns,frame,length⟩ := Heads.formal g3 list (by omega)
  have shape : ∀ p ∈ v.val, Binder N p := by
    unfold graph.Graph.signature at run
    obtain ⟨back,loop,run⟩ := returned run
    obtain ⟨ps,push,run⟩ := returned run
    have good := binders (alloc.vec.Vec.len g3.patterns) list 0#usize all back loop
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have eq := appended push
    rw [patterns] at eq
    have := (List.append_inj_right' eq rfl)
    simp only [List.cons.injEq,and_true] at this
    rw [this]
    exact good
  rw [run,bind_ok]
  simp only [uncurry_apply_pair]
  have nodes : g4.nodes = g3.nodes := by rw [frame]
  have rows : g4.rows = g3.rows := by rw [frame]
  have links : g4.links = g3.links := by rw [frame]
  have bodies : g4.bodies = g3.bodies := by rw [frame]
  have grow : Under g3 g4 := by
    rw [frame]
    exact ⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,⟨[v],patterns.symm⟩⟩
  have next : State (Source b s) b x y u g4 i r c := by
    obtain ⟨a1,a2,a3,⟨a4,a5,a6,a7,a8⟩,a9⟩ := state
    refine ⟨a1.trans grow,⟨fun a hit => grow.body (a2.bodies a (bodies ▸ hit)),
      fun a hit => grow.term (a2.terms a (nodes ▸ hit)),by rw [rows,nodes]; exact a2.rows,
      by rw [links,nodes]; exact a2.operands,by rw [links]; exact a2.chains⟩,by rw [nodes]; exact a3,
      ⟨by rw [nodes]; exact a4,by rw [rows]; exact a5,by rw [links]; exact a6,a7,
        by rw [rows]; exact a8⟩,by rw [nodes]; exact a9⟩
  obtain ⟨a,read⟩ : ∃ a, g4.bodies.val[o.val]? = some a :=
    ⟨_,List.getElem?_eq_getElem (by rw [next.under.count]; exact low)⟩
  have ok := next.inside.bodies a (List.mem_of_getElem? read)
  rw [Lowering.edit read,bind_ok]
  simp only [uncurry_apply_pair]
  have last : new.val < g4.patterns.val.length := by rw [patterns,place]; simp
  obtain ⟨done,_⟩ := next.edit (z := {a with parameters := new}) read rfl
    ⟨ok.1,ok.2.1,last,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2⟩
  refine returns rfl ⟨done,named,?_,small,?_⟩
  · change g4.patterns.val.length + j ≤ z
    rw [patterns,List.length_append,List.length_singleton]
    omega
  · intro i' v' high at_
    change g4.patterns.val[i']? = _ at at_
    rw [patterns,List.getElem?_append] at at_
    split at at_
    · exact lists.fresh i' v' high at_
    · have lt := (List.getElem?_eq_some_iff.mp at_).choose
      simp only [List.length_singleton] at lt
      have zero : i' - g3.patterns.val.length = 0 := by omega
      rw [zero] at at_
      cases Option.some.inj at_
      refine ⟨?_,shape⟩
      rw [length]
      simp at size
      omega

/-- The needs of a list of bodies together. -/
structure Bodies (N : Nat) (b : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
    (ids : List graph.Instance) (e t : Nat) : Prop where
  each : ∀ id ∈ ids, ∃ l e t, Body N b s f id l e t
  uses : (ids.map (span s)).sum = e
  turns : (ids.map (entered s)).sum = t

private theorem levels_runs (q : Known b s f) {z : Nat} : ∀ (ids : List graph.Instance)
    (it : core.slice.iter.Iter graph.Instance) (m : overlay.Map) (g : graph.Graph) (e t : Nat),
      Rest it ids → Bodies N b s f ids e t →
      State (Source b s) b x y m g (i + 2*e) (r + e + 2*(t + ids.length)) (c + e) →
      Named b (d + e) m → Lists N b g z (j + ids.length) →
      overlay.Map.detect_loop it m g f s.levels s.order s.earlier s.start s.regions s.unused s.sites
        s.properties s.captures s.inferred s.excluded s.indexed s.module_reads
        ⦃ u h => State (Source b s) b x y u h i r c ∧ Named b d u ∧ Lists N b h z j ⦄ := by
  intro ids
  induction ids with
  | nil =>
    intro it m g e t pending bodies p names lists
    rw [overlay.Map.detect_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl ⟨p.weaken (by omega) (by omega) (by omega),
      ⟨names.aligned,names.written,by have := names.room; omega⟩,lists⟩
  | cons id ids ih =>
    intro it m g e t pending bodies p names lists
    obtain ⟨next,get,later⟩ := RustM2.more pending
    obtain ⟨each,rfl,rfl⟩ := bodies
    obtain ⟨l,e,t,here⟩ := each id List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons] at p names lists
    have one : span s id = e := by unfold span; rw [here.read]; exact here.uses
    have two : entered s id = t := by unfold entered; rw [here.read]; exact here.turns
    rw [one] at p names
    rw [two] at p
    rw [overlay.Map.detect_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    generalize total : (ids.map (span s)).sum = e' at p names
    generalize count : (ids.map (entered s)).sum = t' at p
    obtain ⟨⟨u,h⟩,run,state,named,lists⟩ := finishes (level_runs' (i := i + 2*e')
      (r := r + e' + 2*(t' + ids.length)) (c := c + e') (d := d + e') (j := j + ids.length) q here
      (p.weaken (by omega) (by omega) (by omega))
      ⟨names.aligned,names.written,by have := names.room; omega⟩ lists)
    change overlay.Map.level m g f s id = _ at run
    rw [run,bind_ok]
    exact ih next u h e' t' later ⟨fun z hit => each z (List.mem_cons_of_mem _ hit),total,count⟩
      state named lists

/-- The detection of all ordered bodies returns inside the counted room. -/
theorem detect_runs (q : Known b s f) {z e t : Nat}
    (bodies : Bodies N b s f s.order.val e t)
    (p : State (Source b s) b x y m g (i + 2*e) (r + e + 2*(t + s.order.val.length)) (c + e))
    (names : Named b (d + e) m) (lists : Lists N b g z (j + s.order.val.length)) :
    overlay.Map.detect m g f s ⦃ u h => State (Source b s) b x y u h i r c ∧ Named b d u ∧
      Lists N b h z j ⦄ := by
  unfold overlay.Map.detect
  refine via _ (iter_runs s.order) (fun it pending => ?_)
  exact levels_runs q s.order.val it m g e t pending bodies p names lists

end RustM4.Configured.SourceScheduledRewriting
