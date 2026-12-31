import Proofs.M4.SourceScheduledChecksVerdicts

/-! The published provider of an open target. The way there follows a
written path outwards from its head, and transparent references from one
body to the next. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}

/-- Bodies met so far, each of them once. -/
structure Met (n : Nat) (t : scope.Index Unit) (xs : List Nat) : Prop where
  aligned : Aligned t
  once : xs.Nodup
  low : ∀ x ∈ xs, x < n
  size : t.entries.val.length = xs.length
  keys : ∀ i : graph.Instance, i.val ∈ xs → ∃ y, Entry t i 0#usize y

theorem Met.count {n t xs} (h : Met n t xs) : xs.length ≤ n := by
  have := (h.once.subperm (fun x hit => List.mem_range.mpr (h.low x hit) :
    xs ⊆ List.range n)).length_le
  simpa using this

theorem met_new (n : Nat) : scope.Index.new Unit ⦃ t => Met n t [] ⦄ := by
  obtain ⟨t,new,ok,nil,_⟩ := Ownership.empty Unit
  exact returns new ⟨ok,List.nodup_nil,by simp,by simp [nil],by simp⟩

theorem Met.add {n t xs} (h : Met n t xs) (small : n < Usize.max) {i : graph.Instance}
    (low : i.val < n) : ∃ b u, scope.Index.insert t i 0#usize () = .ok (b,u) ∧
      (b = true → Met n u (i.val :: xs)) ∧ (b = false → u = t) := by
  have := h.count
  obtain ⟨fresh,u,put,good,new,size⟩ :=
    Ownership.insert h.aligned i 0#usize () (by rw [h.size]; omega)
  refine ⟨fresh,u,put,fun yes => ?_,fun no => ?_⟩
  · rw [ite_eq_left yes] at size
    have absent : i.val ∉ xs := fun hit => new.mp yes (h.keys i hit)
    refine ⟨good,List.nodup_cons.mpr ⟨absent,h.once⟩,?_,by simp [size.1,h.size],?_⟩
    · intro x hit
      rcases List.mem_cons.mp hit with rfl | old
      · exact low
      · exact h.low x old
    · intro j hit
      rcases List.mem_cons.mp hit with same | old
      · cases UScalar.eq_of_val_eq same
        exact ⟨(),(size.2 _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩
      · obtain ⟨y,entry⟩ := h.keys j old
        exact ⟨y,(size.2 _ _ _).mpr (.inl entry)⟩
  · rw [ite_eq_right (by simp [no])] at size
    exact size

theorem View.place_runs (v : View p g s f) {m : graph.Member}
    (low : m.val < p.members.val.length) :
    «structure».deferred.Place.member g m ⦃ x => Placed p x ⦄ := by
  unfold «structure».deferred.Place.member
  go v.property low as q ⟨one,two⟩
  exact returns rfl ⟨one,two⟩

/-- The next body behind a transparent reference. -/
private def jump (f : «structure».Facts) (g : graph.Graph) (s : scope.Scopes) (i : graph.Instance)
    (unused : Bool) (x : «structure».deferred.Place) (t : scope.Index Unit) :
    Result (Option «structure».deferred.Place) := do
  let (b3,seen1) ← scope.Index.insert t x.body 0#usize ()
  if b3 then
    let o ← «structure».queries.Facts.lone f x.body
    match o with
    | none => ok none
    | some head =>
      let r ← «structure».Facts.reference f head
      match r.resolution with
      | .Unused => ok none
      | .Pending => ok none
      | .Present => ok none
      | .Missing => ok none
      | .Parameter _ => ok none
      | .Direct m =>
        if m = f.prelude.directive then ok none
        else
          let y ← «structure».deferred.Place.member g m
          «structure».deferred.Facts.written_loop f g s i unused .Completed y seen1
      | .Opened _ _ => ok none
      | .Ambiguous _ => ok none
  else ok none

private theorem chase (v : View p g s f) {i : graph.Instance} (low : i.val < p.bodies.val.length)
    (unused : Bool) : ∀ (k : Nat) (x : «structure».deferred.Place) (t : scope.Index Unit)
      (xs : List Nat), p.bodies.val.length - xs.length = k → Met p.bodies.val.length t xs →
      Placed p x → «structure».deferred.Facts.written_loop f g s i unused .Completed x t
        ⦃ o => ∀ y, o = some y → Placed p y ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x t xs size met ok
    have next : jump f g s i unused x t ⦃ o => ∀ y, o = some y → Placed p y ⦄ := by
      unfold jump
      obtain ⟨b,u,run,yes,_⟩ := met.add v.small ok.1
      rw [run,bind_ok,uncurry_apply_pair]
      split
      · have more := yes (by assumption)
        go v.lone ok.1 as o ⟨_,_,_,held⟩
        cases o with
        | none => exact returns rfl (by simp)
        | some head =>
          dsimp only
          go reference_runs v.held (held head rfl) as r ⟨_,good⟩
          have found := good.resolution
          cases eq : r.resolution
          case Direct m =>
            rw [eq] at found
            dsimp only
            split
            · exact returns rfl (by simp)
            go v.place_runs found as y next
            have := more.count
            simp only [List.length_cons] at this
            exact ih _ (by simp only [List.length_cons]; omega) y u _ rfl more next
          all_goals exact returns rfl (by simp)
      · exact returns rfl (by simp)
    rw [«structure».deferred.Facts.written_loop.eq_def]
    go v.body ok.1 as a _
    dsimp only
    split
    · exact returns rfl (by simp)
    go v.loads_runs ok.1 as b2 _
    split
    · exact returns rfl (by simp)
    go v.shape_runs low ok as z _
    cases z with
    | Own =>
      refine returns rfl fun y same => ?_
      cases Option.some.inj same
      exact ok
    | Undecided => exact returns rfl (by simp)
    | Reference =>
      dsimp only
      split
      · exact next
      · go v.held_runs low ok.2 as b3 _
        split
        · exact returns rfl (by simp)
        · exact next

theorem View.written_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) {x : «structure».deferred.Place} (ok : Placed p x)
    (unused : Bool) : «structure».deferred.Facts.written f g s i x unused .Completed
      ⦃ o => ∀ y, o = some y → Placed p y ⦄ := by
  unfold «structure».deferred.Facts.written
  go met_new p.bodies.val.length as t met
  exact chase v low unused _ x t [] rfl met ok

theorem View.block_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) :
    «structure».deferred.Place.block s i ⦃ x => Placed p x ⦄ := by
  unfold «structure».deferred.Place.block
  go level_runs v.ground low as l ⟨read,_⟩
  cases above : l.parent with
  | none => exact returns rfl ⟨low,low⟩
  | some j => exact returns rfl ⟨low,parent_low v.ground low read above⟩

theorem View.independent_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) :
    scope.deferred.Scopes.independent s i ⦃ _ => True ⦄ := by
  unfold scope.deferred.Scopes.independent
  go level_runs v.ground low as l _
  split
  · quick
  dsimp only
  go sub_runs _ _ as j _
  go get_runs _ _ as o _
  quick

private theorem completed_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) :
    «structure».deferred.Facts.completed_structure f g s i ⦃ o =>
      ∀ j, o = some j → j.val < p.bodies.val.length ⦄ := by
  unfold «structure».deferred.Facts.completed_structure
  go v.block_runs low as x ok
  go v.independent_runs low as b _
  go v.written_runs low ok b as o good
  cases o with
  | none => exact returns rfl (by simp)
  | some y =>
    refine returns rfl fun j same => ?_
    cases Option.some.inj same
    exact (good y rfl).1

/-- An answer whose handles may be read again. -/
def Aimed (p : graph.Graph) (o : «structure».Open) : Prop :=
  match o with
  | .Provider i => i.val < p.bodies.val.length
  | .Missing n => Written p n
  | .Private n => Written p n
  | _ => True

private def last (y : «structure».Summary) : Result «structure».Open :=
  match y.direct with
  | .Pending => ok .Pending
  | .Known key => ok (.Provider key)
  | .Runtime _ => ok .Invalid
  | .Value => ok .Invalid
  | .Failure => ok .Invalid

/-- A transparent reference is replaced by what it denotes. -/
private def settled (f : «structure».Facts) (g : graph.Graph) (i : graph.Instance) :
    Result «structure».Open := do
  let a ← graph.Graph.body g i
  let b ← match a.kind with
    | .Inferred => ok false
    | .Written => ok false
    | .Branch => ok false
    | .Family => ok false
    | .Alias _ b1 _ => if b1 then ok true else ok false
    | .Native _ => ok false
  if b then
    let decision ← «structure».Facts.summary f i
    match decision.direct_miss with
    | none => last decision
    | some key =>
      let a1 ← graph.Graph.body g key
      let b1 ← match a1.kind with
        | .Inferred => ok false
        | .Written => ok false
        | .Branch => ok false
        | .Family => ok false
        | .Alias _ b2 _ => if b2 then ok true else ok false
        | .Native _ => ok false
      if b1 then last decision
      else ok (.Provider key)
  else ok (.Provider i)

private theorem settled_runs (v : View p g s f) {i : graph.Instance}
    (low : i.val < p.bodies.val.length) : settled f g i ⦃ r => Aimed p r ⦄ := by
  unfold settled
  go v.body low as a _
  refine via (fun _ => True) (by quick) fun b _ => ?_
  cases b with
  | false => exact returns rfl low
  | true =>
    simp only [↓reduceIte]
    go summary_runs v.held low as y ⟨read,good⟩
    have direct := good.direct
    have miss := v.misses y (List.mem_of_getElem? read)
    have last : last y ⦃ r => Aimed p r ⦄ := by
      unfold last
      cases eq : y.direct
      case Known key => rw [eq] at direct; exact returns rfl direct
      all_goals exact returns rfl trivial
    cases eq : y.direct_miss with
    | none => exact last
    | some j =>
      rw [eq] at miss
      dsimp only
      go v.body miss as a1 _
      refine via (fun _ => True) (by quick) fun b _ => ?_
      cases b with
      | true => exact last
      | false => exact returns rfl miss

/-- The final provider behind a declared one. -/
private theorem published_runs (v : View p g s f) {o : «structure».Open} (ok : Aimed p o) :
    «structure».opens.Facts.published f g s o ⦃ r => Aimed p r ⦄ := by
  unfold «structure».opens.Facts.published
  cases o
  case Provider i =>
    dsimp only
    go level_runs v.ground ok as l _
    split
    · go completed_runs v ok as o good
      cases o with
      | none => exact settled_runs v ok
      | some j => exact returns rfl (good j rfl)
    · exact settled_runs v ok
  all_goals exact returns rfl ok

private theorem unfinished_runs (v : View p g s f) {o : «structure».Open} (ok : Aimed p o) :
    «structure».opens.Facts.unfinished f g s o ⦃ _ => True ⦄ := by
  unfold «structure».opens.Facts.unfinished
  cases o
  case Provider i =>
    dsimp only
    go level_runs v.ground ok as l _
    split
    · go v.body ok as a _
      refine via (fun _ => True) (by quick) fun b _ => ?_
      split
      · go summary_runs v.held ok as y _
        split
        case h_2 => go v.property v.directive as q _; quick
        all_goals quick
      · quick
    · quick
  all_goals quick

theorem View.named_runs (v : View p g s f) (i : graph.Instance) (n : graph.Name) :
    «structure».Facts.public_member f g s i n ⦃ o => ∀ m, o = some m →
      m.val < p.members.val.length ⦄ := by
  unfold «structure».Facts.public_member
  go member_runs v.ground i n as found low
  cases found with
  | none => exact returns rfl (by simp)
  | some m =>
    dsimp only
    go v.property (low m rfl) as q _
    split
    · exact returns rfl low
    go index_runs v.held.offered i n as o hit
    cases o with
    | none => exact returns rfl (by simp)
    | some x =>
      refine returns rfl fun y eq => ?_
      obtain ⟨_,_,_,_,_,get⟩ := hit y eq
      exact v.held.published y (List.mem_of_getElem? get)

private theorem onStep (v : View p g s f) {n : graph.Node} (h : Written p n)
    {o : «structure».Open} (ok : Aimed p o) :
    «structure».opens.Facts.open_step f g s n o ⦃ r => Aimed p r ⦄ := by
  unfold «structure».opens.Facts.open_step
  cases o <;> try exact returns rfl ok
  dsimp only
  go v.expr h as e _
  cases e.term <;> try exact returns rfl trivial
  dsimp only
  go v.named_runs _ _ as m low
  cases m with
  | none =>
    dsimp only
    go member_runs v.ground _ _ as q _
    cases q <;> exact returns rfl h
  | some m =>
    dsimp only
    go v.property (low m rfl) as q ⟨inside,_⟩
    exact returns rfl inside

private theorem onHead (v : View p g s f) {n : graph.Node} (h : Written p n) :
    «structure».opens.Facts.open_head f g n ⦃ r => Aimed p r ⦄ := by
  unfold «structure».opens.Facts.open_head
  go v.expr h as e ⟨_,sound⟩
  cases t : e.term <;> rw [t] at sound <;> try exact returns rfl trivial
  case Block i => exact returns rfl sound
  case Read k =>
    dsimp only
    go reference_runs v.held h as r ⟨_,good⟩
    have found := good.resolution
    cases eq : r.resolution <;> rw [eq] at found <;>
      try first | exact returns rfl trivial | exact returns rfl h
    dsimp only
    go v.property found as q ⟨inside,_⟩
    exact returns rfl inside

private theorem open_loop (v : View p g s f) : ∀ m (x : walk.Pending graph.Node)
    (o : «structure».Open), x.cursor.val = m →
    SourceScheduledSettlement.Stack (Written p) 1024 x → Aimed p o →
    «structure».opens.Facts.published_open_loop x f g s o ⦃ r => Aimed p r ⦄ := by
  intro m
  induction m with
  | zero =>
    intro x o eq stack ok
    rw [«structure».opens.Facts.published_open_loop.eq_def]
    obtain ⟨⟨r,y⟩,run,_,low⟩ := finishes (pop_runs stack)
    rw [run,bind_ok,uncurry_apply_pair]
    cases r with
    | none => exact returns rfl ok
    | some n =>
      have := (low n rfl).2
      omega
  | succ m ih =>
    intro x o eq stack ok
    rw [«structure».opens.Facts.published_open_loop.eq_def]
    obtain ⟨⟨r,y⟩,run,rest,low⟩ := finishes (pop_runs stack)
    rw [run,bind_ok,uncurry_apply_pair]
    cases r with
    | none => exact returns rfl ok
    | some n =>
      obtain ⟨written,less⟩ := low n rfl
      change y.cursor.val + 1 = x.cursor.val at less
      dsimp only
      go unfinished_runs v ok as b _
      refine via (Aimed p) ?_ fun q good => ?_
      · split
        · exact returns rfl trivial
        · exact published_runs v ok
      go onStep v written good as z next
      exact ih y z (by omega) rest next

/-- The provider that a target has in the completed program. -/
theorem View.open_runs (v : View p g s f) {n : graph.Node} (h : Written p n) :
    «structure».opens.Facts.published_open f g s n ⦃ r => Aimed p r ⦄ := by
  unfold «structure».opens.Facts.published_open
  obtain ⟨⟨a,x⟩,run,low,stack⟩ := finishes (v.path h)
  rw [run,bind_ok,uncurry_apply_pair]
  go onHead v low as o ok
  go open_loop v _ x o rfl stack ok as r good
  exact published_runs v good

end RustM4.Configured.SourceScheduledChecks
