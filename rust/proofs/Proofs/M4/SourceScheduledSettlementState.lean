import Proofs.M4.SourceScheduledTablesStore

/-! What the settlement reads. The program and its scopes stay fixed, the
facts keep every stored handle inside its table, and the changes of one
step keep a counted reserve. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership

/-- An expression whose followed parts are stored expressions as well. At
most `h` of them lie on one path. -/
inductive Tall (g : graph.Graph) : Nat → graph.Node → Prop
  | intro {h : Nat} {n : graph.Node} {e : graph.Expression}
      (read : g.nodes.val[n.val]? = some e)
      (grace : ∀ m a b, e.term = .Grace m a b → Tall g h m)
      (dot : ∀ m k x o c, e.term = .Dot m k x o c → Tall g h m)
      (member : ∀ m k x o c, e.term = .Dot m k x o c → k.val < g.names.words.val.length)
      (names : ∀ k, e.term = .Read k ∨ e.term = .Parameter k → k.val < g.names.words.val.length)
      (block : ∀ i, e.term = .Block i → i.val < g.bodies.val.length) : Tall g (h+1) n

/-- An expression that the settlement may follow. -/
def Written (g : graph.Graph) (n : graph.Node) : Prop := Tall g 1024 n

/-- The same facts by the case of the stored term. -/
def Sound (g : graph.Graph) (t : graph.Term) : Prop :=
  match t with
  | .Grace m _ _ => Written g m
  | .Dot m k _ _ _ => Written g m ∧ k.val < g.names.words.val.length
  | .Read k => k.val < g.names.words.val.length
  | .Parameter k => k.val < g.names.words.val.length
  | .Block i => i.val < g.bodies.val.length
  | _ => True

/-- At most `k` levels lie on the way up from `o`. -/
inductive Climb (s : scope.Scopes) : Nat → Option graph.Instance → Prop
  | top (k : Nat) : Climb s k none
  | up {k : Nat} {i : graph.Instance} {l : scope.Level} (read : s.levels.val[i.val]? = some l)
      (rest : Climb s k l.parent) : Climb s (k+1) (some i)

/-- The written expressions above a recorded one. -/
inductive Rising (g : graph.Graph) (s : scope.Scopes) : graph.Node → Prop
  | top {n : graph.Node}
      (free : ∀ r, s.sites.val[n.val]? = some (some r) → r.parent = none) : Rising g s n
  | up {n m : graph.Node} {r : scope.Occurrence} (read : s.sites.val[n.val]? = some (some r))
      (above : r.parent = some m) (held : Written g m) (rest : Rising g s m) : Rising g s n

/-- The fixed part of the settlement's input. -/
structure Ground (g : graph.Graph) (s : scope.Scopes) (d : Nat) : Prop where
  levels : s.levels.val.length = g.bodies.val.length
  climb : ∀ i : graph.Instance, i.val < g.bodies.val.length → Climb s d (some i)
  occurrences : ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, Written g n
  opens : ∀ i ∈ s.order.val, ∀ a, g.bodies.val[i.val]? = some a →
    ∃ v, g.rows.val[a.opens.val]? = some v ∧ ∀ n ∈ v.val, Written g n
  outputs : ∀ a ∈ g.bodies.val, a.output.val < g.rows.val.length
  members : ∀ p ∈ g.members.val, p.body.val < g.bodies.val.length
  properties : Aligned s.properties
  stored : ∀ i n m, Entry s.properties i n m → m.val < g.members.val.length
  captures : Aligned s.captures
  inferred : Aligned s.inferred
  excluded : Aligned s.excluded
  sites : ∀ n : graph.Node, Rising g s n
  listed : ∀ i ∈ s.order.val, i.val < g.bodies.val.length
  written : ∀ i ∈ s.order.val, ∀ l, s.levels.val[i.val]? = some l →
    ∀ r ∈ l.written.val, Written g r.value

def Selected (g : graph.Graph) (r : «structure».Resolution) : Prop :=
  match r with
  | .Direct m => m.val < g.members.val.length
  | .Opened _ m => m.val < g.members.val.length
  | _ => True

/-- What an open lookup can answer. It never names a direct member. -/
def Lent (g : graph.Graph) (r : «structure».Resolution) : Prop :=
  match r with
  | .Opened _ m => m.val < g.members.val.length
  | .Pending => True
  | .Present => True
  | .Missing => True
  | .Ambiguous _ => True
  | _ => False

theorem Lent.selected {g : graph.Graph} {r : «structure».Resolution} (h : Lent g r) :
    Selected g r := by
  cases r <;> trivial

def Routed (g : graph.Graph) (r : «structure».Route) : Prop :=
  match r with
  | .Declared m => m.val < g.members.val.length
  | _ => True

def Spaced (g : graph.Graph) (v : «structure».Namespace) : Prop :=
  match v with
  | .Known i => i.val < g.bodies.val.length
  | .Runtime (some i) => i.val < g.bodies.val.length
  | _ => True

def Provided (g : graph.Graph) (o : «structure».Open) : Prop :=
  match o with
  | .Provider i => i.val < g.bodies.val.length
  | _ => True

def Linked (g : graph.Graph) (l : «structure».Link) : Prop :=
  match l with
  | .Target i => i.val < g.bodies.val.length
  | _ => True

def Ended (g : graph.Graph) (e : «structure».Endpoint) : Prop :=
  match e with
  | .Body i => i.val < g.bodies.val.length
  | .Runtime i => i.val < g.bodies.val.length
  | _ => True

def Within (g : graph.Graph) (o : Option graph.Instance) : Prop :=
  match o with
  | some i => i.val < g.bodies.val.length
  | none => True

/-- Every handle of one summary is stored. -/
structure Summed (g : graph.Graph) (x : «structure».Summary) : Prop where
  row : ∀ n, x.row = some n → Written g n
  link : Linked g x.link
  endpoint : Ended g x.endpoint
  surface : Spaced g x.surface
  direct : Spaced g x.direct
  target : Within g x.direct_target
  wait : Within g x.direct_wait
  providers : ∀ p ∈ x.providers.val, p.key.val < g.bodies.val.length
  inputs : ∀ p ∈ x.inputs.val, p.first.val < g.nodes.val.length

/-- Every handle of one reference is stored. -/
structure Refers (g : graph.Graph) (r : «structure».Reference) : Prop where
  resolution : Selected g r.resolution
  route : Routed g r.route
  receiver : Spaced g r.receiver
  written : Within g r.written
  provider : Provided g r.open

/-- The facts of one layer. -/
structure Held (g : graph.Graph) (f : «structure».Facts) : Prop where
  summaries : f.summaries.val.length = g.bodies.val.length
  references : f.references.val.length = g.nodes.val.length
  summed : ∀ x ∈ f.summaries.val, Summed g x
  refers : ∀ r ∈ f.references.val, Refers g r
  words : g.names.words.val.length ≤ f.offers.declaring.val.length
  declaring : ∀ v ∈ f.offers.declaring.val, ∀ i ∈ v.val, i.val < g.bodies.val.length
  provided : Aligned f.offers.provided
  answers : Aligned f.offers.answers
  answered : ∀ r ∈ f.offers.answers.entries.val, Lent g r
  offered : Aligned f.offered
  published : ∀ m ∈ f.offered.entries.val, m.val < g.members.val.length
  absent : Aligned f.absent
  candidates : Aligned f.candidates
  branches : Aligned f.branch_names

/-- One step can still record `k` waits and as many answers. All answers it
carries stay below `cap`, whichever layer stores them. The table of open
providers holds at most `top` entries. `past` gives the size of the table of
answers and the count of kept answers from which the pass started, so the
count bounds the growth of the table. -/
structure Fuel (g : graph.Graph) (past : Nat × Nat) (cap top : Nat) (f : «structure».Facts)
    (c : «structure».solve.Changes) (k : Nat) : Prop where
  waits : c.dependencies.val.length + k ≤ Usize.max
  low : ∀ d ∈ c.dependencies.val, d.val < g.bodies.val.length
  saved : f.offers.answers.entries.val.length + c.answers.val.length + k ≤ Usize.max
  carried : c.answers.val.length + k ≤ cap
  found : ∀ a ∈ c.answers.val, Lent g a.found
  offered : f.offers.provided.entries.val.length ≤ top
  account : f.offers.answers.entries.val.length ≤ past.1 + c.kept.val
  grown : past.2 ≤ c.kept.val

/-- Two change records agree on the answers and on their count. -/
def Quiet (e c : «structure».solve.Changes) : Prop := e.answers = c.answers ∧ e.kept = c.kept

theorem Quiet.trans {a b c : «structure».solve.Changes} (h : Quiet a b) (t : Quiet b c) :
    Quiet a c := ⟨h.1.trans t.1,h.2.trans t.2⟩

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {c : «structure».solve.Changes} {past : Nat × Nat} {d k cap top : Nat}

theorem Fuel.weaken {j : Nat} (h : Fuel g past cap top f c k) (le : j ≤ k) : Fuel g past cap top f c j := by
  obtain ⟨a,b,c,w,d,e,p,r⟩ := h
  exact ⟨by omega,b,by omega,by omega,d,e,p,r⟩

theorem Fuel.move {u : «structure».Facts} (h : Fuel g past cap top f c k) (same : u.offers = f.offers) :
    Fuel g past cap top u c k := by
  obtain ⟨a,b,c,w,d,e,p,r⟩ := h
  exact ⟨a,b,by rwa [same],w,d,by rwa [same],by rwa [same],r⟩

theorem Fuel.keep {e : «structure».solve.Changes} (h : Fuel g past cap top f c k)
    (deps : e.dependencies = c.dependencies) (quiet : Quiet e c) : Fuel g past cap top f e k := by
  obtain ⟨a,b,c,w,d,t,p,r⟩ := h
  obtain ⟨answers,kept⟩ := quiet
  exact ⟨by rwa [deps],by rwa [deps],by rwa [answers],by rwa [answers],by rwa [answers],t,by rwa [kept],
    by rwa [kept]⟩

theorem Tall.weaken {n : graph.Node} {h j : Nat} (t : Tall g h n) (le : h ≤ j) : Tall g j n := by
  induction t generalizing j with
  | intro read _ _ member names block grace dot =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [show ∀ h, h + 1 + i = (h + i) + 1 by omega]
    exact .intro read (fun m a b eq => grace m a b eq (by omega))
      (fun m k x o c eq => dot m k x o c eq (by omega)) member names block

theorem Tall.sound {n : graph.Node} {h : Nat} (t : Tall g h n) (le : h ≤ 1024) :
    ∃ e, g.nodes.val[n.val]? = some e ∧ Sound g e.term := by
  cases t with
  | @intro h _ e read grace dot member names block =>
    refine ⟨e,read,?_⟩
    cases t : e.term <;> simp only [Sound]
    case Read => exact names _ (.inl t)
    case Parameter => exact names _ (.inr t)
    case Grace => exact (grace _ _ _ t).weaken (by omega)
    case Block => exact block _ t
    case Dot => exact ⟨(dot _ _ _ _ _ t).weaken (by omega),member _ _ _ _ _ t⟩

theorem Written.sound {n : graph.Node} (h : Written g n) :
    ∃ e, g.nodes.val[n.val]? = some e ∧ Sound g e.term := Tall.sound h le_rfl

theorem Written.low {n : graph.Node} (h : Written g n) : n.val < g.nodes.val.length := by
  obtain ⟨_,read,_⟩ := h.sound
  exact (List.getElem?_eq_some_iff.mp read).choose

theorem Climb.weaken {o : Option graph.Instance} {j : Nat} (h : Climb s k o) (le : k ≤ j) :
    Climb s j o := by
  induction h generalizing j with
  | top => exact .top j
  | up read _ ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
    rw [show ∀ k, k + 1 + i = (k + i) + 1 by omega]
    exact .up read (ih (by omega))

/-- A known result meets its condition. -/
theorem returns {α : Type} {m : Result α} {x : α} {P : WP.Post α} (run : m = .ok x) (ok : P x) :
    WP.spec m P := by
  rw [run]
  exact (WP.spec_ok x).mpr ok

/-- The known result of a finished specification. -/
theorem finishes {α : Type} {m : Result α} {P : WP.Post α} (h : WP.spec m P) :
    ∃ x, m = .ok x ∧ P x := by
  cases m with
  | ret x => exact ⟨x,rfl,(WP.spec_ok x).mp h⟩
  | vis e k => exact ((WP.spec_vis e k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

/-- One step with a chosen condition on its value. -/
theorem via {α β : Type} {m : Result α} {next : α → Result β} (P : α → Prop) {Q : WP.Post β}
    (first : WP.spec m P) (rest : ∀ x, P x → WP.spec (next x) Q) :
    WP.spec (Aeneas.Std.bind m next) Q := by
  obtain ⟨x,run,ok⟩ := finishes first
  rw [run,bind_ok]
  exact rest x ok

/-- Settle decided branches. -/
scoped macro "branches" : tactic => `(tactic|
  (try simp only [bind_ok,Bool.false_eq_true,↓reduceIte]))

/-- Settle decided branches, then give the known result. -/
scoped macro "ends " t:term : tactic => `(tactic|
  ((try simp only [bind_ok,Bool.false_eq_true,↓reduceIte]); first | exact returns rfl $t | exact $t))

/-! Every reader below returns inside its table. -/

theorem get_runs {α : Type} (xs : Slice α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) xs i ⦃ o => o = xs.val[i.val]? ⦄ := by
  rw [fetch]
  simp

theorem add_runs (a b : Usize) :
    lift (core.num.Usize.saturating_add a b) ⦃ o => o = core.num.Usize.saturating_add a b ⦄ := by
  simp [lift]

theorem sub_runs (a b : Usize) :
    lift (core.num.Usize.saturating_sub a b) ⦃ o => o = core.num.Usize.saturating_sub a b ⦄ := by
  simp [lift]

theorem expr_runs {n : graph.Node} (h : Written g n) :
    graph.Graph.expr g n ⦃ e => g.nodes.val[n.val]? = some e ∧ Sound g e.term ⦄ := by
  obtain ⟨e,read,sound⟩ := h.sound
  rw [(Admit.expr_iff ..).mpr read]
  simp [read,sound]

theorem level_runs (q : Ground g s d) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    scope.Scopes.level s i ⦃ l => s.levels.val[i.val]? = some l ∧
      ∀ n ∈ l.occurrences.val, Written g n ⦄ := by
  have read := List.getElem?_eq_getElem (q.levels ▸ low : i.val < s.levels.val.length)
  rw [(SourceScheduledTables.level_iff _).mpr read]
  simp only [WP.spec_ok]
  exact ⟨read,q.occurrences _ (List.mem_of_getElem? read)⟩

theorem body_runs (q : Ground g s d) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    graph.Graph.body g i ⦃ a => g.bodies.val[i.val]? = some a ∧
      a.output.val < g.rows.val.length ⦄ := by
  have read := List.getElem?_eq_getElem low
  rw [(Admit.body_iff ..).mpr read]
  simp only [WP.spec_ok]
  exact ⟨read,q.outputs _ (List.getElem_mem low)⟩

theorem property_runs (q : Ground g s d) {m : graph.Member} (low : m.val < g.members.val.length) :
    graph.Graph.property g m ⦃ p => p.body.val < g.bodies.val.length ⦄ := by
  rw [(Admit.property_iff ..).mpr (List.getElem?_eq_getElem low)]
  simp only [WP.spec_ok]
  exact q.members _ (List.getElem_mem low)

theorem summary_runs (h : Held g f) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    «structure».Facts.summary f i ⦃ x => f.summaries.val[i.val]? = some x ∧ Summed g x ⦄ := by
  have read := List.getElem?_eq_getElem (h.summaries ▸ low : i.val < f.summaries.val.length)
  exact returns (by simp [«structure».Facts.summary,fetch,deref_val,read])
    ⟨read,h.summed _ (List.mem_of_getElem? read)⟩

theorem reference_runs (h : Held g f) {n : graph.Node} (low : Written g n) :
    «structure».Facts.reference f n ⦃ r => f.references.val[n.val]? = some r ∧ Refers g r ⦄ := by
  have read := List.getElem?_eq_getElem (h.references ▸ low.low : n.val < f.references.val.length)
  exact returns (by simp [«structure».Facts.reference,fetch,deref_val,read])
    ⟨read,h.refers _ (List.mem_of_getElem? read)⟩

theorem index_runs {α : Type} {t : scope.Index α} (h : Aligned t) (i j : Usize) :
    scope.Index.get t i j ⦃ o => ∀ x, o = some x → Entry t i j x ⦄ := by
  obtain ⟨hit,get,found⟩ := indexed h i j
  rw [get]
  simp only [WP.spec_ok]
  intro x eq
  exact (found x).mp eq

theorem member_runs (q : Ground g s d) (i : graph.Instance) (n : graph.Name) :
    scope.Scopes.member s i n ⦃ o => ∀ m, o = some m → m.val < g.members.val.length ⦄ := by
  obtain ⟨hit,get,found⟩ := indexed q.properties i n
  unfold scope.Scopes.member
  rw [get]
  cases hit with
  | none => simp
  | some m => simpa using q.stored _ _ _ ((found m).mp rfl)

private theorem member_set {α : Type} {xs : List α} {n : Nat} {x y : α} (h : y ∈ xs.set n x) :
    y = x ∨ y ∈ xs := (List.mem_or_eq_of_mem_set h).symm

theorem Held.summary (h : Held g f) {i : graph.Instance} {y : «structure».Summary}
    (ok : Summed g y) : Held g {f with summaries := RustM3.write f.summaries i y} := by
  refine {h with summaries := ?_, summed := ?_}
  · simpa [RustM3.write_val] using h.summaries
  · intro x hit
    rw [RustM3.write_val] at hit
    rcases member_set hit with rfl | old
    · exact ok
    · exact h.summed x old

theorem Held.reference (h : Held g f) {n : graph.Node} {y : «structure».Reference}
    (ok : Refers g y) : Held g {f with references := RustM3.write f.references n y} := by
  refine {h with references := ?_, refers := ?_}
  · simpa [RustM3.write_val] using h.references
  · intro x hit
    rw [RustM3.write_val] at hit
    rcases member_set hit with rfl | old
    · exact ok
    · exact h.refers x old

/-- One summary is replaced and every other fact stays. -/
theorem edit_runs (h : Held g f) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    «structure».Facts.edit f i ⦃ x back => f.summaries.val[i.val]? = some x ∧ Summed g x ∧
      ∀ y, Summed g y → Held g (back y) ∧ (back y).offers = f.offers ⦄ := by
  have read := List.getElem?_eq_getElem (h.summaries ▸ low : i.val < f.summaries.val.length)
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice «structure».Summary)
      f.summaries.slice i = .ok (f.summaries.val[i.val]?,f.summaries.slice.set_opt i) :=
    RustM3.update _ _
  exact returns (x := (_,fun y => {f with summaries := RustM3.write f.summaries i y}))
    (by simp [«structure».Facts.edit,lift,alloc.vec.Vec.deref_mut,write,read]; rfl)
    ⟨read,h.summed _ (List.mem_of_getElem? read),fun y ok => ⟨h.summary ok,rfl⟩⟩

theorem at_runs (h : Held g f) {n : graph.Node} (low : Written g n) :
    «structure».Facts.at f n ⦃ x back => f.references.val[n.val]? = some x ∧ Refers g x ∧
      ∀ y, Refers g y → Held g (back y) ∧ (back y).offers = f.offers ⦄ := by
  have read := List.getElem?_eq_getElem (h.references ▸ low.low : n.val < f.references.val.length)
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice «structure».Reference)
      f.references.slice n = .ok (f.references.val[n.val]?,f.references.slice.set_opt n) :=
    RustM3.update _ _
  exact returns (x := (_,fun y => {f with references := RustM3.write f.references n y}))
    (by simp [«structure».Facts.at,lift,alloc.vec.Vec.deref_mut,write,read]; rfl)
    ⟨read,h.refers _ (List.mem_of_getElem? read),fun y ok => ⟨h.reference ok,rfl⟩⟩

/-! The recorded waits and answers. -/

theorem read_runs (c : «structure».solve.Changes) :
    «structure».solve.Changes.read c ⦃ _b r => r.dependencies = c.dependencies ∧ Quiet r c ⦄ := by
  exact returns (by
    simp only [«structure».solve.Changes.read,«structure».solve.Changes.reserve,
      «structure».solve.Changes.within,lift,bind_ok]
    rfl) ⟨rfl,rfl,rfl⟩

theorem wait_runs (h : Fuel g past cap top f c (k+1)) {i : graph.Instance} (low : i.val < g.bodies.val.length) :
    «structure».solve.Changes.wait c i ⦃ r => Fuel g past cap top f r k ⦄ := by
  obtain ⟨a,b,p,w,q,t,r,u⟩ := h
  obtain ⟨v,push,eq⟩ := RustM2.push c.dependencies i (by omega)
  refine returns (x := {c with dependencies := v})
    (by simp only [«structure».solve.Changes.wait,push,bind_ok])
      ⟨?_,?_,by dsimp only; omega,by dsimp only; omega,q,t,r,u⟩
  · simp only [eq,List.length_append,List.length_singleton]
    omega
  · simp only [eq,List.mem_append,List.mem_singleton]
    rintro x (hit|rfl)
    · exact b x hit
    · exact low

theorem observe_runs (h : Fuel g past cap top f c (k+1)) {i : graph.Instance}
    (low : i.val < g.bodies.val.length) {v : «structure».Namespace} (ok : Spaced g v) :
    «structure».solve.Changes.observe c i v ⦃ o r => Spaced g o ∧ Fuel g past cap top f r k ⦄ := by
  unfold «structure».solve.Changes.observe
  step with read_runs as ⟨_,r,deps,answers⟩
  have fuel := h.keep deps answers
  cases v
  case Pending =>
    simp only [bind_ok,↓reduceIte]
    step with wait_runs fuel low as ⟨z,out⟩
    exact ⟨ok,out⟩
  all_goals
    simp only [bind_ok,Bool.false_eq_true,↓reduceIte]
    exact returns rfl ⟨ok,fuel.weaken (Nat.le_succ k)⟩

theorem iter_runs {α : Type} (xs : alloc.vec.Vec α) :
    core.slice.Slice.iter (alloc.vec.Vec.deref xs) ⦃ it => Rest it xs.val ⦄ := by
  refine returns (x := ⟨alloc.vec.Vec.deref xs,0⟩) rfl ?_
  simpa only [deref_val] using rest_start (alloc.vec.Vec.deref xs)

end RustM4.Configured.SourceScheduledSettlement
