import Proofs.M4.SourceScheduledChecksExpression
import Proofs.M4.SourceScheduledChecksDepth

/-! A refused target. Its text is read by an ordinary lookup of every name.
A path is no deeper than its expression, so one paid task adds at most
three entries for each of its names. -/

namespace RustM4.Configured.SourceScheduledChecks

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {paths : Access.Site} {F T : Access.Flow} {c n k : Nat}

theorem Deep.weaken {h : Nat} {x : graph.Node} (d : Deep g h x) :
    ∀ {l : Nat}, h ≤ l → Deep g l x := by
  induction d with
  | intro read list _ ih =>
    intro l le
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_right_comm]
    exact .intro read list fun x hit => ih x hit (Nat.le_add_right _ _)

theorem Deep.low {h : Nat} {x : graph.Node} (d : Deep g h x) : x.val < g.nodes.val.length := by
  cases d with
  | intro read _ _ => exact (List.getElem?_eq_some_iff.mp read).choose

/-- Every written part of a term with a read has a smaller bound. -/
theorem Deep.parts {h : Nat} {x : graph.Node} {e : graph.Expression} (d : Deep g h x)
    (read : g.nodes.val[x.val]? = some e) :
    ∃ l, l + 1 = h ∧ ∃ xs, children g e.term = some xs ∧ ∀ y ∈ xs, Deep g l y.1 := by
  cases d with
  | @intro l _ _ xs here list next =>
    cases Option.some.inj (here.symm.trans read)
    exact ⟨l,rfl,xs,list,next⟩

theorem Deep.receiver {h : Nat} {x r b : graph.Node} {e : graph.Expression} {q o a}
    (d : Deep g h x) (read : g.nodes.val[x.val]? = some e) (eq : e.term = .Dot r q o a b) :
    ∃ l, l + 1 = h ∧ Deep g l r := by
  obtain ⟨l,same,xs,list,next⟩ := d.parts read
  refine ⟨l,same,?_⟩
  rw [eq] at list
  cases a with
  | none =>
    cases Option.some.inj list
    exact next (tagged .Receiver r) List.mem_cons_self
  | some a =>
    obtain ⟨ys,_,rfl⟩ := Option.map_eq_some_iff.mp list
    exact next (tagged .Receiver r) List.mem_cons_self

private theorem plain_steps (h : Nat) : ∀ {x : graph.Node}, Deep g h x →
    «structure».plain_loop g x ⦃ y => Deep g h y ⦄ := by
  induction h with
  | zero => intro x d; cases d
  | succ h ih =>
    intro x d
    rw [«structure».plain_loop.eq_def]
    go stored_runs d.low as e read
    obtain ⟨l,same,xs,list,next⟩ := d.parts read
    cases Nat.succ.inj same
    cases eq : e.term
    case Grace m a b =>
      rw [eq] at list
      cases Option.some.inj list
      dsimp only
      obtain ⟨y,run,ok⟩ := finishes (ih (next (tagged .Grace m) List.mem_cons_self))
      exact returns run (ok.weaken (Nat.le_succ _))
    all_goals exact returns rfl d

theorem plain_deep {h : Nat} {x : graph.Node} (d : Deep g h x) :
    «structure».plain g x ⦃ y => Deep g h y ⦄ := plain_steps h d

/-- A name of the graph. -/
def Named (g : graph.Graph) (x : graph.Name) : Prop := x.val < g.names.words.val.length

private theorem split_steps (h : View p g s f) (l : Nat) : ∀ {x : graph.Node} {m : Nat}
    {w : walk.Pending graph.Name}, Deep g l x → l + m ≤ 1024 →
      SourceScheduledSettlement.Stack (Named g) (m+1) w →
        exposure.refused.split_loop g w x ⦃ y z => Deep g 1024 y ∧
          SourceScheduledSettlement.Stack (Named g) 1025 z ⦄ := by
  have room := SourceScheduledSettlement.small_max
  induction l with
  | zero => intro x m w d; cases d
  | succ l ih =>
    intro x m w d fits stack
    rw [exposure.refused.split_loop.eq_def]
    go stored_runs d.low as e read
    have done : (Result.ok (x,w) : Result (graph.Node × walk.Pending graph.Name))
        ⦃ y z => Deep g 1024 y ∧ SourceScheduledSettlement.Stack (Named g) 1025 z ⦄ :=
      returns rfl ⟨d.weaken (by omega),stack.weaken (by omega)⟩
    cases eq : e.term
    case Dot r q o a b =>
      have term := h.terms e (List.mem_of_getElem? read)
      rw [eq] at term
      have word : q.val < g.names.words.val.length := by
        cases term with | ordinary t => exact t.2.1
      cases a with
      | some a => exact done
      | none =>
        dsimp only
        obtain ⟨j,same,down⟩ := d.receiver read eq
        cases Nat.succ.inj same
        go push_runs stack (by omega) (y := q) word as z next
        go plain_deep down as y ok
        exact ih ok (by omega) next
    all_goals exact done

/-- A written path has its head and at most 1025 names. -/
theorem View.split_runs (h : View p g s f) {l : Nat} (le : l ≤ 1024) {x : graph.Node}
    (d : Deep g l x) {q : graph.Name} (word : q.val < g.names.words.val.length) :
    exposure.refused.split g x q ⦃ y z => Deep g 1024 y ∧
      SourceScheduledSettlement.Stack (Named g) 1025 z ⦄ := by
  have room := SourceScheduledSettlement.small_max
  unfold exposure.refused.split
  go stack_new (Named g) as w none
  go push_runs none (by omega) (y := q) word as w one
  go plain_deep d as y ok
  exact split_steps h l ok (m := 0) (by omega) one

/-- A found name adds one entry. -/
theorem Mapped.value_runs (h : Mapped p g s f map) (v : Grows g s paths c F n)
    (room : n + 1 < Usize.max) {i : graph.Instance} (site : i.val < p.bodies.val.length)
    {j : exposure.Slot} (inside : j.val < F.sets.val.length) (q : graph.Name)
    {r : «structure».Resolution} (ok : Selected p r) :
    exposure.refused.Flow.value F g s (i,j) q r ⦃ t => After g s paths c F (n+1) t ⦄ := by
  unfold exposure.refused.Flow.value
  simp only [uncurry_apply_pair]
  cases r
  case Parameter o => exact v.include_runs room inside _
  case Direct m => exact h.member_read v (by omega) ok inside
  all_goals exact h.name_runs v room site inside ok

theorem Mapped.lookup_runs (h : Mapped p g s f map) (v : Grows g s paths c F n)
    (room : n + 1 < Usize.max) {i : graph.Instance} (site : i.val < p.bodies.val.length)
    {j : exposure.Slot} (inside : j.val < F.sets.val.length) {q : graph.Name}
    (word : q.val < g.names.words.val.length) :
    exposure.refused.Flow.name F g s f (i,j) q ⦃ t => After g s paths c F (n+1) t ⦄ := by
  unfold exposure.refused.Flow.name
  simp only [uncurry_apply_pair]
  go h.finished_runs site (n := q) (h.names ▸ word) F.clock as ⟨r,u⟩ ⟨ok,l⟩
  simp only [uncurry_apply_pair]
  have good := v.later l
  obtain ⟨t,run,last⟩ := finishes (h.value_runs good.flow room site inside q ok)
  exact returns run (good.then last)

theorem Mapped.written_runs (h : Mapped p g s f map) (v : Grows g s paths c F n)
    (room : n + 1 < Usize.max) {i : graph.Instance} (site : i.val < p.bodies.val.length)
    {j : exposure.Slot} (inside : j.val < F.sets.val.length) {q : graph.Name}
    (word : q.val < g.names.words.val.length) :
    exposure.refused.Flow.written F g s f (i,j) q ⦃ t => After g s paths c F (n+1) t ⦄ := by
  unfold exposure.refused.Flow.written
  simp only [uncurry_apply_pair]
  go member_runs h.ground i q as o low
  cases o with
  | none => exact h.lookup_runs v room site inside word
  | some m => exact h.member_read v (by omega) (low m rfl) inside

/-- Each name of a path adds at most three entries. -/
private theorem Mapped.steps_loop (h : Mapped p g s f map) {i : graph.Instance}
    (site : i.val < p.bodies.val.length) {j : exposure.Slot} (b : Bool) (l : Nat) :
    ∀ {F : Access.Flow} {n : Nat}, Grows g s paths c F n → n + 3 * l + 3 < Usize.max →
      j.val < F.sets.val.length → ∀ {w : walk.Pending graph.Name} {m : Nat},
        SourceScheduledSettlement.Stack (Named g) m w → w.cursor.val ≤ l →
          ∀ (place : «structure».Namespace) {o : Option graph.Member} (d : Bool),
            (∀ x, o = some x → x.val < p.members.val.length) →
              exposure.refused.Flow.steps_loop w F g s f (i,j) b place o d
                ⦃ t at' _ => After g s paths c F (n + 3 * l) t ∧ at' = (i,j) ⦄ := by
  induction l with
  | zero =>
    intro F n v room inside w m stack short place o d low
    rw [exposure.refused.Flow.steps_loop.eq_def]
    go pop_runs stack as ⟨x,z⟩ ⟨rest,hit⟩
    simp only [uncurry_apply_pair]
    cases x with
    | none => exact returns rfl ⟨v.still,rfl⟩
    | some x => have := (hit x rfl).2; omega
  | succ l ih =>
    intro F n v room inside w m stack short place o d low
    rw [exposure.refused.Flow.steps_loop.eq_def]
    go pop_runs stack as ⟨x,z⟩ ⟨rest,hit⟩
    simp only [uncurry_apply_pair]
    cases x with
    | none => exact returns rfl ⟨(v.weaken (Nat.le_add_right _ _)).still,rfl⟩
    | some x =>
      obtain ⟨word,less⟩ := hit x rfl
      dsimp only
      go dot_runs h.ground h.held place x as r routed
      refine via (fun y : Access.Flow × (graph.Instance × exposure.Slot) × Option graph.Member ×
          Bool × «structure».Route => After g s paths c F (n+2) y.1 ∧ y.2.1 = (i,j) ∧
            (∀ m, y.2.2.1 = some m → m.val < p.members.val.length) ∧ y.2.2.2.2 = r) ?_ ?_
      · have stay {b : Bool} {a : Option graph.Member}
            (low : ∀ m, a = some m → m.val < p.members.val.length) :=
          returns (P := fun y : Access.Flow × (graph.Instance × exposure.Slot) ×
              Option graph.Member × Bool × «structure».Route =>
                After g s paths c F (n+2) y.1 ∧ y.2.1 = (i,j) ∧
                  (∀ m, y.2.2.1 = some m → m.val < p.members.val.length) ∧ y.2.2.2.2 = r)
            (x := (F,(i,j),a,b,r)) rfl ⟨(v.weaken (Nat.le_add_right n 2)).still,rfl,low,rfl⟩
        split
        · exact stay low
        · refine via (fun y : Access.Flow × (graph.Instance × exposure.Slot) ×
              Option graph.Member × Bool => After g s paths c F (n+2) y.1 ∧ y.2.1 = (i,j) ∧
                ∀ m, y.2.2.1 = some m → m.val < p.members.val.length) ?_ ?_
          · cases r
            case Declared m =>
              dsimp only
              refine via (fun y : Access.Flow × graph.Instance × exposure.Slot =>
                After g s paths c F (n+1) y.1 ∧ y.2 = (i,j)) ?_ ?_
              · cases o with
                | none => exact returns rfl ⟨(v.weaken (Nat.le_succ n)).still,rfl⟩
                | some e =>
                  dsimp only
                  go h.property (low e rfl) as q ⟨body,_⟩
                  go h.crossing_runs v (by omega) body inside .Value as t good
                  exact returns rfl ⟨good,rfl⟩
              · rintro ⟨t,a,e⟩ ⟨good,same⟩
                cases same
                simp only [uncurry_apply_pair]
                go h.member_read good.flow (by omega) routed (inside.trans_le good.size) as y more
                refine returns rfl ⟨good.then more,rfl,?_⟩
                rintro x ⟨⟩
                exact routed
            all_goals
              exact returns rfl ⟨(v.weaken (Nat.le_add_right n 2)).still,rfl,low⟩
          · rintro ⟨t,a,e,y⟩ ⟨good,same,next⟩
            exact returns rfl ⟨good,same,next,rfl⟩
      · rintro ⟨t,a,e,y,r'⟩ ⟨good,same,next,eq⟩
        dsimp only at good same next eq
        subst same eq
        simp only [uncurry_apply_pair]
        refine via (fun _ => True) (by unfold «structure».Facts.intrinsic; quick) fun q _ => ?_
        have wrote : exposure.refused.Flow.written t g s f (i,j) x
            ⦃ u => After g s paths c F (n+3) u ⦄ := by
          obtain ⟨u,run,more⟩ := finishes (h.written_runs good.flow (by omega) site
            (inside.trans_le good.size) word)
          exact returns run (good.then more)
        have kept : After g s paths c F (n+3) t := good.weaken (by omega)
        refine via (fun y : Access.Flow × «structure».Route =>
          After g s paths c F (n+3) y.1 ∧ y.2 = r') ?_ ?_
        · split
          · split
            · refine via (fun _ => True) (by quick) fun d _ => ?_
              refine via (fun u : Access.Flow => After g s paths c F (n+3) u) ?_ fun u more => ?_
              · split
                · exact wrote
                · exact returns rfl kept
              · exact returns rfl ⟨more,rfl⟩
            · go wrote as u more
              exact returns rfl ⟨more,rfl⟩
          · exact returns rfl ⟨kept,rfl⟩
        · rintro ⟨u,r⟩ ⟨more,same⟩
          dsimp only at more same
          subst same
          simp only [uncurry_apply_pair]
          go h.stepped_runs routed as place' _
          obtain ⟨⟨y',at',d'⟩,run,last,eq⟩ := finishes (ih more.flow (by omega)
            (inside.trans_le more.size) rest (by omega) place' y next)
          exact returns run ⟨(more.then last).weaken (by omega),eq⟩

/-- The names of one path, with the value of its head. -/
theorem Mapped.names_runs (h : Mapped p g s f map) (v : Grows g s paths c F n)
    (room : n + 3078 < Usize.max) {i : graph.Instance} (site : i.val < p.bodies.val.length)
    {j : exposure.Slot} (inside : j.val < F.sets.val.length) {x : graph.Node}
    (low : x.val < g.nodes.val.length) {w : walk.Pending graph.Name}
    (stack : SourceScheduledSettlement.Stack (Named g) 1025 w) :
    exposure.refused.Flow.steps F g s f (i,j) x w ⦃ t => After g s paths c F (n+3076) t ⦄ := by
  unfold exposure.refused.Flow.steps
  go stored_runs low as e read
  have term := h.terms e (List.mem_of_getElem? read)
  have long : w.cursor.val ≤ 1025 := stack.fits.trans stack.size
  refine via (fun _ => True) (by quick) fun b _ => ?_
  refine via (fun y : Access.Flow × (graph.Instance × exposure.Slot) ×
      «structure».Resolution × «structure».Namespace => After g s paths c F n y.1 ∧
        y.2.1 = (i,j) ∧ Selected p y.2.2.1) ?_ ?_
  · cases eq : e.term
    case Read q =>
      have word : q.val < p.names.words.val.length := by
        rw [eq] at term
        cases term with | ordinary t => exact h.names ▸ t
      dsimp only
      simp only [uncurry_apply_pair]
      go h.finished_runs site word F.clock as ⟨r,u⟩ ⟨ok,l⟩
      simp only [uncurry_apply_pair]
      go h.selected_runs ok as place _
      exact returns rfl ⟨v.later l,rfl,ok⟩
    all_goals exact returns rfl ⟨v.still,rfl,trivial⟩
  · rintro ⟨t,a,r,place⟩ ⟨good,same,ok⟩
    dsimp only at good same ok
    subst same
    simp only [uncurry_apply_pair]
    go member_of r ok as o below
    go h.steps_loop site b 1025 good.flow (by omega) (inside.trans_le good.size) stack long place
      false below as ⟨u,a,d⟩ ⟨more,same⟩
    subst same
    simp only [uncurry_apply_pair]
    have both := good.then more
    rw [bind_ok]
    have found (q : graph.Name) : exposure.refused.Flow.value u g s (i,j) q r
        ⦃ t => After g s paths c F (n+3076) t ⦄ := by
      obtain ⟨y,run,last⟩ := finishes (h.value_runs more.flow (by omega) site
        (inside.trans_le both.size) q ok)
      exact returns run ((both.then last).weaken (by omega))
    have kept := both.weaken (show n + 3 * 1025 ≤ n + 3076 by omega)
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
private theorem Mapped.refused_steps (h : Mapped p g s f map) (thin : Narrow g k)
    {i : graph.Instance} (site : i.val < p.bodies.val.length) {W : Nat} (top : W ≤ Usize.max)
    (l : Nat) : ∀ {F : Access.Flow} {n : Nat}, Grows g s paths c F n → n < Usize.max →
      left F.clock < l → ∀ {w : walk.Pending (graph.Node × exposure.Slot)} {m : Nat},
        SourceScheduledSettlement.Stack (Queued (Deep g 1024) F) m w →
          m + (k + 2) * left F.clock ≤ W →
            exposure.refused.Flow.refused_loop w F g s f i ⦃ t => After g s paths c F n t ⦄ := by
  induction l with
  | zero => exact fun _ _ bound => absurd bound (Nat.not_lt_zero _)
  | succ l ih =>
    intro F n v room bound w m stack space
    rw [exposure.refused.Flow.refused_loop.eq_def]
    go pop_runs stack as ⟨o,z⟩ ⟨rest,hit⟩
    simp only [uncurry_apply_pair]
    cases o with
    | none => exact returns rfl v.still
    | some x =>
      obtain ⟨node,reader⟩ := x
      obtain ⟨⟨deep,inside⟩,_⟩ := hit _ rfl
      dsimp only at deep inside ⊢
      simp only [uncurry_apply_pair]
      go v.spend_runs as ⟨b,u⟩ ⟨plain,paid⟩
      simp only [uncurry_apply_pair]
      cases b with
      | false => exact returns rfl plain
      | true =>
        obtain ⟨clear,less,j,fit,good⟩ := paid rfl
        simp only [↓reduceIte]
        go stored_runs deep.low as e read
        have term := h.terms e (List.mem_of_getElem? read)
        have own : ∀ xs, children g e.term = some xs → ∀ x ∈ xs, Deep g 1024 x.1 := by
          intro ys ordered y mem
          obtain ⟨l,same,xs,list,next⟩ := deep.parts read
          cases Option.some.inj (ordered.symm.trans list)
          exact (next y mem).weaken (by omega)
        have cost : (k + 2) * left u + (k + 2) ≤ (k + 2) * left F.clock := by
          have := Nat.mul_le_mul_left (k + 2) (Nat.succ_le_of_lt less)
          rwa [Nat.mul_succ] at this
        have again {T : Access.Flow} {y : walk.Pending (graph.Node × exposure.Slot)} {r : Nat}
            (a : After g s paths c {F with clock := u} r T) (le : r ≤ n)
            (next : SourceScheduledSettlement.Stack (Queued (Deep g 1024) T) (m+(k+2)) y) :
            exposure.refused.Flow.refused_loop y T g s f i ⦃ t => After g s paths c F n t ⦄ := by
          have fewer : left T.clock ≤ left u := a.spent
          have scaled := Nat.mul_le_mul_left (k + 2) fewer
          obtain ⟨t,run,last⟩ := finishes (ih (a.flow.weaken le) room (by omega) next (by omega))
          exact returns run (good.then (a.then last))
        have kept {T : Access.Flow} {r : Nat} (a : After g s paths c {F with clock := u} r T) :
            SourceScheduledSettlement.Stack (Queued (Deep g 1024) T) (m+(k+2)) z :=
          (carried rest a.size).weaken (Nat.le_add_right m (k+2))
        have down : (do
              let (T,y) ← exposure.collect.Flow.descend {F with clock := u} g i reader e.term z
              exposure.refused.Flow.refused_loop y T g s f i)
              ⦃ t => After g s paths c F n t ⦄ := by
          go h.descend_runs thin good.flow (by omega) site inside term own (w := z) (m := m) rest
            (by omega) as ⟨t,y⟩ ⟨next,more⟩
          simp only [uncurry_apply_pair]
          exact again next (by omega) more
        cases eq : e.term
        case Read q =>
          have word : q.val < g.names.words.val.length := by
            rw [eq] at term
            cases term with | ordinary t => exact t
          dsimp only
          go h.written_runs good.flow (by omega) site inside word as t next
          exact again next (by omega) (kept next)
        case Parameter q =>
          have word : q.val < g.names.words.val.length := by
            rw [eq] at term
            cases term with | ordinary t => exact t
          dsimp only
          go h.lookup_runs good.flow (by omega) site inside word as t next
          exact again next (by omega) (kept next)
        case Block a => exact again good.flow.still (by omega) (kept good.flow.still)
        case Dot a q o r b =>
          obtain ⟨_,_,three⟩ := h.dot_low read eq
          have word : q.val < g.names.words.val.length := by
            rw [eq] at term
            cases term with | ordinary t => exact t.2.1
          obtain ⟨l,same,under⟩ := deep.receiver read eq
          dsimp only
          refine via (fun x : Access.Flow × walk.Pending (graph.Node × exposure.Slot) =>
            After g s paths c {F with clock := u} (j+3) x.1 ∧
              SourceScheduledSettlement.Stack (Queued (Deep g 1024) x.1) (m+k) x.2) ?_ ?_
          · cases r with
            | none =>
              exact returns rfl ⟨(good.flow.weaken (Nat.le_add_right j 3)).still,
                rest.weaken (Nat.le_add_right m k)⟩
            | some r =>
              obtain ⟨xs,row,long,_⟩ := h.toView.row_read thin (three r rfl)
              rw [eq] at own
              exact h.bundle_runs good.flow (by omega) site inside row (row_own rfl row own) rest
                long (by omega)
          · rintro ⟨t,y⟩ ⟨next,more⟩
            dsimp only at next more
            simp only [uncurry_apply_pair]
            go h.toView.split_runs (by omega) under word as ⟨x,w⟩ ⟨top',names⟩
            simp only [uncurry_apply_pair]
            go stored_runs top'.low as e' _
            refine via (fun _ => True) (by quick) fun d _ => ?_
            refine via (fun y : walk.Pending (graph.Node × exposure.Slot) =>
              SourceScheduledSettlement.Stack (Queued (Deep g 1024) t) (m+k+1) y) ?_ fun y full => ?_
            · split
              · exact returns rfl (more.weaken (Nat.le_succ _))
              · exact push_runs more (by omega) (y := (x,reader))
                  ⟨top',inside.trans_le next.size⟩
            · go h.names_runs next.flow (by omega) site (inside.trans_le next.size) top'.low names
                as T last
              have all := next.then last
              exact again all (by omega) ((carried full last.size).weaken (by omega))
        all_goals
          rw [eq] at down
          exact down

/-- One refused target is collected within the clock. -/
theorem Mapped.refused_runs (h : Mapped p g s f map) (thin : Narrow g k)
    (v : Grows g s paths c F n) (room : n < Usize.max) (space : (k + 2) * c + 1 ≤ Usize.max)
    {i : graph.Instance} (site : i.val < p.bodies.val.length) {x : graph.Node}
    (deep : Deep g 1024 x) :
    exposure.refused.Flow.refused F g s f i x ⦃ t => After g s paths c F n t ⦄ := by
  unfold exposure.refused.Flow.refused
  go stack_new (Queued (Deep g 1024) F) as w none
  go push_runs none (by omega) (y := (x,i))
    ⟨deep,(h.count ▸ site : i.val < g.bodies.val.length).trans_le v.slots⟩ as w one
  have := Nat.mul_le_mul_left (k + 2) v.cap
  exact h.refused_steps thin site space _ v room (Nat.lt_succ_self _) one (by omega)

end RustM4.Configured.SourceScheduledChecks
