import Proofs.M4.SourceCollectingWalk
import Proofs.M4.SourceScheduledChecksAims

/-! A refused target of the metered collection, and the open targets of a
body. The names of one path are read without a look at the clock. So a
clock that stops there leaves at most one fact for each of them. -/

namespace RustM4.Configured.SourceCollecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {paths : Access.Site} {F T : Access.Flow} {N j d z : Nat}

/-- A found name adds at most one fact. -/
private theorem value_runs (h : Mapped p g s f map) (v : Grows g s paths N F j (d+1))
    {i : graph.Instance} (site : i.val < p.bodies.val.length) {r : exposure.Slot}
    (inside : r.val < F.sets.val.length) (q : graph.Name) {x : «structure».Resolution}
    (ok : Selected p x) :
    katlang_kernel.exposure.refused.Flow.value F g s (i,r) q x ⦃ t => After g s paths N F j d t ⦄ := by
  have less := v.weaken le_rfl (Nat.le_succ d)
  unfold katlang_kernel.exposure.refused.Flow.value
  simp only [uncurry_apply_pair]
  cases x
  case Parameter o => exact v.include_runs inside _
  case Direct m => exact member_read h less ok inside
  all_goals exact name_runs h less site inside ok

private theorem lookup_runs (h : Mapped p g s f map) (v : Grows g s paths N F j (d+1))
    {i : graph.Instance} (site : i.val < p.bodies.val.length) {r : exposure.Slot}
    (inside : r.val < F.sets.val.length) {q : graph.Name}
    (word : q.val < g.names.words.val.length) :
    katlang_kernel.exposure.refused.Flow.name F g s f (i,r) q ⦃ t => After g s paths N F j d t ⦄ := by
  unfold katlang_kernel.exposure.refused.Flow.name
  simp only [uncurry_apply_pair]
  go h.finished_runs site (n := q) (h.names ▸ word) F.clock as ⟨x,u⟩ ⟨ok,l⟩
  simp only [uncurry_apply_pair]
  have good := v.later l
  obtain ⟨t,run,last⟩ := finishes (value_runs h good.flow site inside q ok)
  exact returns run (good.then last)

private theorem written_runs (h : Mapped p g s f map) (v : Grows g s paths N F j (d+1))
    {i : graph.Instance} (site : i.val < p.bodies.val.length) {r : exposure.Slot}
    (inside : r.val < F.sets.val.length) {q : graph.Name}
    (word : q.val < g.names.words.val.length) :
    katlang_kernel.exposure.refused.Flow.written F g s f (i,r) q ⦃ t => After g s paths N F j d t ⦄ := by
  unfold katlang_kernel.exposure.refused.Flow.written
  simp only [uncurry_apply_pair]
  go member_runs h.ground i q as o low
  cases o with
  | none => exact lookup_runs h v site inside word
  | some m => exact member_read h (v.weaken le_rfl (Nat.le_succ d)) (low m rfl) inside

/-- Each name of a path adds at most one fact. -/
private theorem steps_loop (h : Mapped p g s f map) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) {r : exposure.Slot} (b : Bool) (l : Nat) :
    ∀ {F : Access.Flow}, Grows g s paths N F j (d+l) → r.val < F.sets.val.length →
      ∀ {w : walk.Pending graph.Name} {m : Nat},
        SourceScheduledSettlement.Stack (Named g) m w → w.cursor.val ≤ l →
          ∀ (place : «structure».Namespace) {o : Option graph.Member} (e : Bool),
            (∀ x, o = some x → x.val < p.members.val.length) →
              katlang_kernel.exposure.refused.Flow.steps_loop w F g s f (i,r) b place o e
                ⦃ t at' _ => After g s paths N F j d t ∧ at' = (i,r) ⦄ := by
  induction l with
  | zero =>
    intro F v inside w m stack short place o e low
    rw [katlang_kernel.exposure.refused.Flow.steps_loop.eq_def]
    obtain ⟨⟨x,z⟩,run,rest,hit⟩ := finishes (SourceScheduledSettlement.pop_runs stack)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    cases x with
    | none => exact returns rfl ⟨v.still,rfl⟩
    | some x => have := (hit x rfl).2; omega
  | succ l ih =>
    intro F v inside w m stack short place o e low
    rw [katlang_kernel.exposure.refused.Flow.steps_loop.eq_def]
    obtain ⟨⟨x,z⟩,run,rest,hit⟩ := finishes (SourceScheduledSettlement.pop_runs stack)
    rw [run,bind_ok]
    simp only [uncurry_apply_pair]
    cases x with
    | none => exact returns rfl ⟨(v.weaken le_rfl (Nat.le_add_right _ _)).still,rfl⟩
    | some x =>
      obtain ⟨word,less⟩ := hit x rfl
      dsimp only
      go dot_runs h.ground h.held place x as q routed
      refine via (fun y : Access.Flow × (graph.Instance × exposure.Slot) × Option graph.Member ×
          Bool × «structure».Route => After g s paths N F j (d+(l+1)) y.1 ∧ y.2.1 = (i,r) ∧
            (∀ m, y.2.2.1 = some m → m.val < p.members.val.length) ∧ y.2.2.2.2 = q) ?_ ?_
      · have stay {b : Bool} {a : Option graph.Member}
            (low : ∀ m, a = some m → m.val < p.members.val.length) :=
          returns (P := fun y : Access.Flow × (graph.Instance × exposure.Slot) ×
              Option graph.Member × Bool × «structure».Route =>
                After g s paths N F j (d+(l+1)) y.1 ∧ y.2.1 = (i,r) ∧
                  (∀ m, y.2.2.1 = some m → m.val < p.members.val.length) ∧ y.2.2.2.2 = q)
            (x := (F,(i,r),a,b,q)) rfl ⟨v.still,rfl,low,rfl⟩
        split
        · exact stay low
        · refine via (fun y : Access.Flow × (graph.Instance × exposure.Slot) ×
              Option graph.Member × Bool => After g s paths N F j (d+(l+1)) y.1 ∧ y.2.1 = (i,r) ∧
                ∀ m, y.2.2.1 = some m → m.val < p.members.val.length) ?_ ?_
          · cases q
            case Declared m =>
              dsimp only
              refine via (fun y : Access.Flow × graph.Instance × exposure.Slot =>
                After g s paths N F j (d+(l+1)) y.1 ∧ y.2 = (i,r)) ?_ ?_
              · cases o with
                | none => exact returns rfl ⟨v.still,rfl⟩
                | some e =>
                  dsimp only
                  go h.property (low e rfl) as q ⟨body,_⟩
                  go crossing_runs h v body inside .Value as t good
                  exact returns rfl ⟨good,rfl⟩
              · rintro ⟨t,a,e⟩ ⟨good,same⟩
                cases same
                simp only [uncurry_apply_pair]
                go member_read h good.flow routed (inside.trans_le good.size) as y more
                refine returns rfl ⟨good.then more,rfl,?_⟩
                rintro x ⟨⟩
                exact routed
            all_goals
              exact returns rfl ⟨v.still,rfl,low⟩
          · rintro ⟨t,a,e,y⟩ ⟨good,same,next⟩
            exact returns rfl ⟨good,same,next,rfl⟩
      · rintro ⟨t,a,e,y,q'⟩ ⟨good,same,next,eq⟩
        dsimp only at good same next eq
        subst same eq
        simp only [uncurry_apply_pair]
        refine via (fun _ => True) (by unfold «structure».Facts.intrinsic; quick) fun q _ => ?_
        have wrote : katlang_kernel.exposure.refused.Flow.written t g s f (i,r) x
            ⦃ u => After g s paths N F j (d+l) u ⦄ := by
          obtain ⟨u,run,more⟩ := finishes (written_runs h good.flow site
            (inside.trans_le good.size) word)
          exact returns run (good.then more)
        have kept : After g s paths N F j (d+l) t := good.weaken le_rfl (Nat.le_succ _)
        refine via (fun y : Access.Flow × «structure».Route =>
          After g s paths N F j (d+l) y.1 ∧ y.2 = q') ?_ ?_
        · split
          · split
            · refine via (fun _ => True) (by quick) fun d' _ => ?_
              refine via (fun u : Access.Flow => After g s paths N F j (d+l) u) ?_ fun u more => ?_
              · split
                · exact wrote
                · exact returns rfl kept
              · exact returns rfl ⟨more,rfl⟩
            · go wrote as u more
              exact returns rfl ⟨more,rfl⟩
          · exact returns rfl ⟨kept,rfl⟩
        · rintro ⟨u,q⟩ ⟨more,same⟩
          dsimp only at more same
          subst same
          simp only [uncurry_apply_pair]
          go h.stepped_runs routed as place' _
          obtain ⟨⟨y',at',e'⟩,run,last,eq⟩ := finishes (ih more.flow
            (inside.trans_le more.size) rest (by omega) place' y next)
          exact returns run ⟨more.then last,eq⟩

/-- The names of one path, with the value of its head. -/
private theorem names_runs (h : Mapped p g s f map) (v : Grows g s paths N F j 4096)
    {i : graph.Instance} (site : i.val < p.bodies.val.length) {r : exposure.Slot}
    (inside : r.val < F.sets.val.length) {x : graph.Node} (low : x.val < g.nodes.val.length)
    {w : walk.Pending graph.Name} (stack : SourceScheduledSettlement.Stack (Named g) 1025 w) :
    katlang_kernel.exposure.refused.Flow.steps F g s f (i,r) x w ⦃ t => After g s paths N F j 0 t ⦄ := by
  unfold katlang_kernel.exposure.refused.Flow.steps
  go stored_runs low as e read
  have term := h.terms e (List.mem_of_getElem? read)
  have long : w.cursor.val ≤ 1025 := stack.fits.trans stack.size
  refine via (fun _ => True) (by quick) fun b _ => ?_
  refine via (fun y : Access.Flow × (graph.Instance × exposure.Slot) ×
      «structure».Resolution × «structure».Namespace => After g s paths N F j 4096 y.1 ∧
        y.2.1 = (i,r) ∧ Selected p y.2.2.1) ?_ ?_
  · cases eq : e.term
    case Read q =>
      have word : q.val < p.names.words.val.length := by
        rw [eq] at term
        cases term with | ordinary t => exact h.names ▸ t
      dsimp only
      simp only [uncurry_apply_pair]
      go h.finished_runs site word F.clock as ⟨x,u⟩ ⟨ok,l⟩
      simp only [uncurry_apply_pair]
      go h.selected_runs ok as place _
      exact returns rfl ⟨v.later l,rfl,ok⟩
    all_goals exact returns rfl ⟨v.still,rfl,trivial⟩
  · rintro ⟨t,a,q,place⟩ ⟨good,same,ok⟩
    dsimp only at good same ok
    subst same
    simp only [uncurry_apply_pair]
    go member_of q ok as o below
    go steps_loop (d := 1) h site b 1025 (good.flow.weaken le_rfl (by decide))
      (inside.trans_le good.size) stack long place false below as ⟨u,a,_⟩ ⟨more,same⟩
    subst same
    simp only [uncurry_apply_pair]
    have both := good.then more
    rw [bind_ok]
    have found (x : graph.Name) : katlang_kernel.exposure.refused.Flow.value u g s (i,r) x q
        ⦃ t => After g s paths N F j 0 t ⦄ := by
      obtain ⟨y,run,last⟩ := finishes (value_runs h more.flow site
        (inside.trans_le both.size) x ok)
      exact returns run (both.then last)
    have kept := both.weaken le_rfl (Nat.zero_le 1)
    cases eq : e.term
    case Read q =>
      dsimp only
      split
      · refine via (fun _ => True) (by quick) fun b _ => ?_
        split
        · exact found q
        · exact returns rfl kept
      · exact found q
    all_goals exact returns rfl kept

/-- The walk ends because every task is paid. -/
private theorem refused_steps (h : Mapped p g s f map) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) (l : Nat) : ∀ {F : Access.Flow},
      Grows g s paths N F 0 0 → left F.clock < l →
        ∀ {w : walk.Pending (graph.Node × exposure.Slot)}, Wide (Deep g 1024) F 0 w →
          katlang_kernel.exposure.refused.Flow.refused_loop w F g s f i
            ⦃ t => After g s paths N F 0 0 t ⦄ := by
  induction l with
  | zero => exact fun _ bound => absurd bound (Nat.not_lt_zero _)
  | succ l ih =>
    intro F v bound w wide
    rw [katlang_kernel.exposure.refused.Flow.refused_loop.eq_def]
    go pop_runs wide as ⟨o,y⟩ ⟨rest,hit⟩
    simp only [uncurry_apply_pair]
    cases o with
    | none => exact returns rfl v.still
    | some x =>
      obtain ⟨node,r⟩ := x
      obtain ⟨deep,inside⟩ := hit _ rfl
      dsimp only at deep inside ⊢
      simp only [uncurry_apply_pair]
      go taken_runs v rest as ⟨b,u⟩ ⟨plain,paid⟩
      simp only [uncurry_apply_pair]
      cases b with
      | false => exact returns rfl plain
      | true =>
        obtain ⟨less,good,room⟩ := paid rfl
        simp only [↓reduceIte]
        go stored_runs deep.low as e read
        have term := h.terms e (List.mem_of_getElem? read)
        have own : ∀ xs, children g e.term = some xs → ∀ x ∈ xs, Deep g 1024 x.1 := by
          intro ys ordered y mem
          obtain ⟨l,same,xs,list,next⟩ := deep.parts read
          cases Option.some.inj (ordered.symm.trans list)
          exact (next y mem).weaken (by omega)
        have again {T : Access.Flow} {y : walk.Pending (graph.Node × exposure.Slot)} {j d z : Nat}
            (a : After g s paths N {F with clock := u} j d T) (next : Wide (Deep g 1024) T z y) :
            katlang_kernel.exposure.refused.Flow.refused_loop y T g s f i
              ⦃ t => After g s paths N F 0 0 t ⦄ := by
          have fewer : left T.clock ≤ left u := a.spent
          obtain ⟨t,run,last⟩ := finishes (ih (a.flow.weaken (Nat.zero_le j) (Nat.zero_le d))
            (by omega) (next.weaken (Nat.zero_le z)))
          exact returns run (plain.then ((a.weaken (Nat.zero_le j) (Nat.zero_le d)).then last))
        have down : (do
              let (T,y) ← katlang_kernel.exposure.collect.Flow.descend {F with clock := u} g i r e.term y
              katlang_kernel.exposure.refused.Flow.refused_loop y T g s f i)
              ⦃ t => After g s paths N F 0 0 t ⦄ := by
          go descend_runs h good site inside term own room as ⟨t,y⟩ ⟨next,more⟩
          simp only [uncurry_apply_pair]
          exact again next more
        have one : Grows g s paths N {F with clock := u} 2 (0+1) := good.weaken le_rfl (by decide)
        cases eq : e.term
        case Read q =>
          have word : q.val < g.names.words.val.length := by
            rw [eq] at term
            cases term with | ordinary t => exact t
          dsimp only
          go written_runs h one site inside word as t next
          exact again next (room.after next)
        case Parameter q =>
          have word : q.val < g.names.words.val.length := by
            rw [eq] at term
            cases term with | ordinary t => exact t
          dsimp only
          go lookup_runs h one site inside word as t next
          exact again next (room.after next)
        case Block a => exact again good.still room
        case Dot a q o args b =>
          obtain ⟨_,_,three⟩ := h.dot_low read eq
          have word : q.val < g.names.words.val.length := by
            rw [eq] at term
            cases term with | ordinary t => exact t.2.1
          obtain ⟨l,same,under⟩ := deep.receiver read eq
          dsimp only
          refine via (fun x : Access.Flow × walk.Pending (graph.Node × exposure.Slot) =>
            After g s paths N {F with clock := u} 1 4096 x.1 ∧ Wide (Deep g 1024) x.1 3 x.2) ?_ ?_
          · cases args with
            | none => exact returns rfl ⟨(good.weaken (by decide) le_rfl).still,room⟩
            | some args =>
              obtain ⟨xs,row,_,_⟩ := h.toView.row_read (listed g) (three args rfl)
              rw [eq] at own
              exact bundle_runs h good site inside row (row_own rfl row own) room
          · rintro ⟨t,y⟩ ⟨next,more⟩
            dsimp only at next more
            simp only [uncurry_apply_pair]
            go h.toView.split_runs (by omega) under word as ⟨x,w⟩ ⟨top',names⟩
            simp only [uncurry_apply_pair]
            go stored_runs top'.low as e' _
            refine via (fun _ => True) (by quick) fun d _ => ?_
            refine via (fun y : walk.Pending (graph.Node × exposure.Slot) =>
              Wide (Deep g 1024) t 2 y) ?_ fun y full => ?_
            · split
              · exact returns rfl (more.weaken (by decide))
              · exact more.push_runs (x := x) top' (inside.trans_le next.size)
            · go names_runs h next.flow site (inside.trans_le next.size) top'.low names
                as T last
              exact again (next.then last) (full.after last)
        all_goals
          rw [eq] at down
          exact down

/-- One refused target is collected within the clock. -/
private theorem refused_runs (h : Mapped p g s f map) (v : Grows g s paths N F 0 0)
    {i : graph.Instance} (site : i.val < p.bodies.val.length) {x : graph.Node}
    (deep : Deep g 1024 x) :
    katlang_kernel.exposure.refused.Flow.refused F g s f i x ⦃ t => After g s paths N F 0 0 t ⦄ := by
  unfold katlang_kernel.exposure.refused.Flow.refused
  go first_runs (Deep g 1024) v as w none
  go none.push_runs (x := x) deep (v.own h site) as w one
  exact refused_steps h site _ v (Nat.lt_succ_self _) one

private theorem head_steps (h : Nat) : ∀ {x : graph.Node}, Deep g h x →
    exposure.paths.Flow.opens_loop0_loop0 g x ⦃ y => Heads g x y ∧ Deep g h y ⦄ := by
  induction h with
  | zero => intro x d; cases d
  | succ h ih =>
    intro x d
    rw [exposure.paths.Flow.opens_loop0_loop0.eq_def]
    go stored_runs d.low as e read
    cases eq : e.term
    case Dot r q o a b =>
      cases a with
      | some a => exact returns rfl ⟨.here x,d⟩
      | none =>
        obtain ⟨l,same,down⟩ := d.receiver read eq
        cases Nat.succ.inj same
        dsimp only
        obtain ⟨y,run,up,ok⟩ := finishes (ih down)
        exact returns run ⟨.next read eq up,ok.weaken (Nat.le_succ _)⟩
    all_goals exact returns rfl ⟨.here x,d⟩

private theorem opens_loop (h : Mapped p g s f map) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) (xs : List graph.Node) :
    ∀ {it : core.slice.iter.Iter graph.Node} {F : Access.Flow}, Rest it xs →
      (∀ x ∈ xs, Aim p g map x) → Grows g s paths N F 0 0 →
        katlang_kernel.exposure.paths.Flow.opens_loop0 it F g s f map i
          ⦃ t => After g s paths N F 0 0 t ⦄ := by
  induction xs with
  | nil =>
    intro it F tail _ v
    rw [katlang_kernel.exposure.paths.Flow.opens_loop0.eq_def,exhausted tail,bind_ok]
    exact returns rfl v.still
  | cons x xs ih =>
    intro it F tail all v
    obtain ⟨jt,get,rest⟩ := more tail
    rw [katlang_kernel.exposure.paths.Flow.opens_loop0.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    have aim := all x List.mem_cons_self
    have again {T : Access.Flow} (a : After g s paths N F 0 0 T) :
        katlang_kernel.exposure.paths.Flow.opens_loop0 jt T g s f map i
          ⦃ t => After g s paths N F 0 0 t ⦄ := by
      obtain ⟨t,run,last⟩ := finishes (ih rest (fun y hit => all y (List.mem_cons_of_mem x hit))
        a.flow)
      exact returns run (a.then last)
    have stay := again v.still
    go head_steps 1024 aim.deep as y ⟨up,deep⟩
    go stored_runs deep.low as e _
    refine via (fun _ => True) (by quick) fun b _ => ?_
    split
    · go h.source_runs deep.low as o found
      cases o with
      | none => exact stay
      | some raw =>
        obtain ⟨_,q,place,origin⟩ := found raw rfl
        dsimp only
        go h.toView.open_runs (aim.written y q raw up place origin) as r _
        refine via (fun _ => True) (by quick) fun d _ => ?_
        split
        · go v.place_runs (body_low h site) as w ⟨one,_,_⟩
          go trail_runs h v site (r := w.consult) one aim.deep.low .Open as t good
          have fine := again good
          cases (y != x) with
          | false =>
            simp only [Bool.false_eq_true,↓reduceIte]
            exact fine
          | true =>
            simp only [↓reduceIte,bind_ok]
            refine via (fun _ => True) (by quick) fun d _ => ?_
            split
            · go trail_runs h good.flow site (r := i) (good.flow.own h site)
                aim.deep.low .Open as u more
              exact again (good.then more)
            · exact fine
        · exact stay
    · go refused_runs h v site aim.deep as t good
      exact again good

/-- The opens of a body with all their targets. -/
theorem opens_runs (h : Mapped p g s f map) (v : Grows g s paths N F 0 0)
    {i : graph.Instance} (site : i.val < p.bodies.val.length)
    (aims : ∀ a ys, g.bodies.val[i.val]? = some a → g.rows.val[a.opens.val]? = some ys →
      ∀ x ∈ ys.val, Aim p g map x) :
    katlang_kernel.exposure.paths.Flow.opens F g s f map i ⦃ t => After g s paths N F 0 0 t ⦄ := by
  unfold katlang_kernel.exposure.paths.Flow.opens
  go h.body site as a ⟨here,low⟩
  go SourceScheduledChecks.bundle_runs low.1 as xs ⟨ys,read,eq⟩
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  exact opens_loop h site ys.val (it := ⟨xs,0⟩) (by simp [Rest,eq]) (aims a ys here read) v

end RustM4.Configured.SourceCollecting
