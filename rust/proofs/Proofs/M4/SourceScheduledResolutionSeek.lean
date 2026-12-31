import Proofs.M4.SourceScheduledResolutionLook

/-! The answer for one opened path. The written view follows a chain of lone
rows, and every followed body is new, so the chain ends. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {d k : Nat}
  {site i : graph.Instance} {n : graph.Node} {p : prelude.Prelude} {x : «structure».deferred.Place}

theorem static_runs (at_ : Written g n) : «structure».static_path g n ⦃ _b => True ⦄ := by
  unfold «structure».static_path
  refine via _ (head_runs at_ false) (fun m low => ?_)
  refine via _ (truly (expr_runs low)) (fun e _ => ?_)
  choices

theorem algorithm_runs (at_ : Written g n) :
    «structure».deferred.Facts.algorithm f g n ⦃ _b => True ⦄ := by
  unfold «structure».deferred.Facts.algorithm
  refine via _ (truly (expr_runs at_)) (fun e _ => ?_)
  choices

theorem lone_runs (h : Held g f) (low : i.val < g.bodies.val.length) :
    «structure».queries.Facts.lone f i ⦃ o => ∀ n, o = some n → Written g n ⦄ := by
  unfold «structure».queries.Facts.lone
  refine via _ (summary_runs h low) (fun x ok => returns rfl ok.2.row)

/-- The first written row of a level whose rows are read. -/
theorem first_runs (st : Stored g s p) {l : scope.Level} (read : s.levels.val[i.val]? = some l)
    (ok : (∃ m, l.ingress = some (.Member m)) ∨
      ∀ a, g.bodies.val[i.val]? = some a → a.properties.val = []) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice scope.Row)
      (alloc.vec.Vec.deref l.written) 0#usize ⦃ o => ∀ r, o = some r → Written g r.value ⦄ := by
  simp only [fetch,deref_val]
  exact returns rfl fun r hit => st.rows i l read ok r (List.mem_of_getElem? hit)

theorem loads_runs (q : Ground g s d) (deep : Deep g s) (st : Stored g s p) (same : f.prelude = p)
    (low : i.val < g.bodies.val.length) :
    «structure».deferred.Facts.loads f g s i .Written ⦃ _b => True ⦄ := by
  unfold «structure».deferred.Facts.loads
  refine via _ (level_runs q low) (fun l ok => ?_)
  rw [same,(Admit.property_iff ..).mpr (List.getElem?_eq_getElem st.directive),bind_ok]
  refine via (fun b => b = true → ∃ m, l.ingress = some (.Member m)) ?_ (fun found from_ => ?_)
  · cases way : l.ingress with
    | none => exact returns rfl (by simp)
    | some j =>
      cases j
      case Member m =>
        obtain ⟨b,run,_⟩ := finishes (holder_runs st.links (g.members.val[p.directive.val]'st.directive).name
          (deep.entrances l (List.mem_of_getElem? ok.1) m way))
        exact returns run fun _ => ⟨m,rfl⟩
      all_goals exact returns rfl (by simp)
  · simp only [bind_ok,↓reduceIte,fetch,deref_val]
    cases first : l.written.val[(0#usize : Usize).val]? with
    | none => exact returns rfl trivial
    | some row =>
      dsimp only
      split
      · next yes =>
        have at_ := st.rows i l ok.1 (.inl (from_ yes)) row (List.mem_of_getElem? first)
        refine via _ (directive_runs st.links _ at_.low) (fun _ _ => returns rfl trivial)
      · exact returns rfl trivial

theorem shape_runs (q : Ground g s d) (small : d ≤ 1024) (st : Stored g s p) (h : Held g f)
    (one : site.val < g.bodies.val.length) (at_ : Sits g x) :
    «structure».deferred.Facts.shape f g s site x .Written ⦃ _b => True ⦄ := by
  unfold «structure».deferred.Facts.shape
  refine via _ (truly (body_runs q at_.1)) (fun a _ => ?_)
  simp only [bind_ok,Bool.false_eq_true,↓reduceIte]
  refine via _ (lone_runs h at_.1) (fun o ok => ?_)
  split
  · exact returns rfl trivial
  refine via _ (unbraced_runs st.links at_.1) (fun b plain => ?_)
  split
  case isFalse => exact returns rfl trivial
  next yes =>
  simp only [uncurry_apply_pair]
  cases o with
  | none => exact returns rfl trivial
  | some n =>
    have low := ok n rfl
    dsimp only
    refine via (fun m => Written g m) ?_ (fun path way => ?_)
    · refine via _ (level_runs q at_.1) (fun l level => ?_)
      refine via _ (first_runs st level.1 (.inr (plain yes))) (fun o way => ?_)
      cases o with
      | none => exact returns rfl low
      | some r => exact returns rfl (way r rfl)
    refine via _ (truly (expr_runs low)) (fun e _ => ?_)
    refine via (fun _ : Bool => True) (by unfold «structure».referring; choices) (fun b _ => ?_)
    split
    case isFalse => exact returns rfl trivial
    refine via _ (static_runs way) (fun b _ => ?_)
    split
    · exact returns rfl trivial
    refine via _ (algorithm_runs low) (fun b _ => ?_)
    split
    · exact returns rfl trivial
    refine via _ (signature_runs q small one at_) (fun b _ => ?_)
    split <;> exact returns rfl trivial

theorem place_runs (q : Ground g s d) (st : Stored g s p) {m : graph.Member}
    (low : m.val < g.members.val.length) :
    «structure».deferred.Place.member g m ⦃ x => Sits g x ⦄ := by
  unfold «structure».deferred.Place.member
  rw [(Admit.property_iff ..).mpr (List.getElem?_eq_getElem low),bind_ok]
  exact returns rfl ⟨q.members _ (List.getElem_mem low),st.owners _ (List.getElem_mem low)⟩

/-- The followed bodies, each of them once. -/
structure Seen (g : graph.Graph) (t : scope.Index Unit) (vs : List Nat) : Prop where
  good : Aligned t
  size : t.entries.val.length = vs.length
  once : vs.Nodup
  low : ∀ v ∈ vs, v < g.bodies.val.length
  known : ∀ v ∈ vs, ∃ (i : Usize) (y : Unit), i.val = v ∧ Entry t i 0#usize y

theorem Seen.few {t : scope.Index Unit} {vs : List Nat} (h : Seen g t vs) :
    vs.length ≤ g.bodies.val.length := by
  have := (h.once.subperm (l₂ := List.range g.bodies.val.length)
    (fun v hit => List.mem_range.mpr (h.low v hit))).length_le
  simpa using this

theorem written_loop_runs (q : Ground g s d) (small : d ≤ 1024) (deep : Deep g s) (st : Stored g s p)
    (h : Held g f) (same : f.prelude = p) (room : g.bodies.val.length < Usize.max)
    (one : site.val < g.bodies.val.length) (unused : Bool) :
    ∀ r (x : «structure».deferred.Place) (t : scope.Index Unit) (vs : List Nat), Sits g x → Seen g t vs →
      g.bodies.val.length < vs.length + r →
      «structure».deferred.Facts.written_loop f g s site unused .Written x t
        ⦃ o => ∀ y, o = some y → Sits g y ⦄ := by
  intro r
  induction r with
  | zero =>
    intro x t vs _ seen less
    have := seen.few
    omega
  | succ r ih =>
    intro x t vs at_ seen less
    have quiet : WP.spec (.ok none : Result (Option «structure».deferred.Place))
        (fun o => ∀ y, o = some y → Sits g y) := returns rfl (by simp)
    have few := seen.few
    -- One more body and the member that its lone row names.
    have next : WP.spec (do
        let (b,u) ← scope.Index.insert t x.body 0#usize ()
        if b then do
          let o ← «structure».queries.Facts.lone f x.body
          match o with
          | none => .ok none
          | some head => do
            let r ← «structure».Facts.reference f head
            match r.resolution with
            | .Unused => .ok none
            | .Pending => .ok none
            | .Present => .ok none
            | .Missing => .ok none
            | .Parameter _ => .ok none
            | .Direct m =>
              if m = f.prelude.directive then .ok none
              else do
                let y ← «structure».deferred.Place.member g m
                «structure».deferred.Facts.written_loop f g s site unused .Written y u
            | .Opened _ _ => .ok none
            | .Ambiguous _ => .ok none
        else .ok none) (fun o => ∀ y, o = some y → Sits g y) := by
      obtain ⟨fresh,u,put,good,new,grown⟩ := Ownership.insert seen.good x.body 0#usize ()
        (by have := seen.size; omega)
      rw [put,bind_ok]
      cases fresh with
      | false => exact quiet
      | true =>
        simp only [↓reduceIte] at grown ⊢
        have absent := new.mp rfl
        have more : Seen g u (x.body.val :: vs) := by
          refine ⟨good,?_,List.nodup_cons.mpr ⟨?_,seen.once⟩,?_,?_⟩
          · simp [grown.1,seen.size]
          · intro hit
            obtain ⟨i,y,eq,entry⟩ := seen.known _ hit
            cases UScalar.eq_of_val_eq eq
            exact absent ⟨y,entry⟩
          · intro v hit
            rcases List.mem_cons.mp hit with rfl | old
            · exact at_.1
            · exact seen.low v old
          · intro v hit
            rcases List.mem_cons.mp hit with rfl | old
            · exact ⟨x.body,(),rfl,(grown.2 ..).mpr (.inr ⟨rfl,rfl,trivial⟩)⟩
            · obtain ⟨i,y,eq,entry⟩ := seen.known v old
              exact ⟨i,y,eq,(grown.2 ..).mpr (.inl entry)⟩
        refine via _ (lone_runs h at_.1) (fun o ok => ?_)
        cases o with
        | none => exact quiet
        | some head =>
          refine via _ (reference_runs h (ok head rfl)) (fun r ok => ?_)
          have picked := ok.2.resolution
          cases way : r.resolution
          case Direct m =>
            rw [way] at picked
            dsimp only
            split
            · exact quiet
            refine via _ (place_runs q st picked) (fun y sits => ?_)
            exact ih y u _ sits more (by simp only [List.length_cons]; omega)
          all_goals exact quiet
    rw [«structure».deferred.Facts.written_loop.eq_def]
    refine via _ (truly (body_runs q at_.1)) (fun a _ => ?_)
    dsimp only
    split
    · exact quiet
    refine via _ (loads_runs q deep st same at_.1) (fun b _ => ?_)
    split
    · exact quiet
    refine via _ (shape_runs q small st h one at_) (fun v _ => ?_)
    cases v with
    | Own => exact returns rfl fun y hit => Option.some.inj hit ▸ at_
    | Undecided => exact quiet
    | Reference =>
      dsimp only
      split
      · exact next
      · refine via _ (held_runs q small one at_.2) (fun b _ => ?_)
        split
        · exact quiet
        · exact next

theorem written_runs (q : Ground g s d) (small : d ≤ 1024) (deep : Deep g s) (st : Stored g s p)
    (h : Held g f) (same : f.prelude = p) (room : g.bodies.val.length < Usize.max)
    (one : site.val < g.bodies.val.length) (unused : Bool) (at_ : Sits g x) :
    «structure».deferred.Facts.written f g s site x unused .Written
      ⦃ o => ∀ y, o = some y → Sits g y ⦄ := by
  obtain ⟨t,new,good,none⟩ := Ownership.empty Unit
  unfold «structure».deferred.Facts.written
  rw [new,bind_ok]
  exact written_loop_runs q small deep st h same room one unused (g.bodies.val.length+1) x t [] at_
    ⟨good,by simp [none],List.nodup_nil,by simp,by simp⟩ (by simp)

end RustM4.Configured.SourceScheduledResolution
