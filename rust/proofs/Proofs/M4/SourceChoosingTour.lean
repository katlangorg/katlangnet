import Proofs.M4.SourceChoosingWalk
import Proofs.M4.Assoc

/-! The completion walk ends. It enters a body once, and what waits on its
stack has a bounded number of steps. Every event names stored parts. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {s : scope.Scopes} {t : overlay.Map} {R : graph.Node → Prop}
  {D : graph.Instance → Nat} {T : Nat}

/-- What an event names is stored. -/
def Told (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) : completion.Event → Prop
  | .Enter x => x.body.val < g.bodies.val.length
  | .Signature i | .Marker i => i.val < g.bodies.val.length
  | .Visit i n | .Slot i n => i.val < g.bodies.val.length ∧ ∃ k, Tree g t R k n

/-- What the walk finds in every body, and a bound on its steps there. -/
structure Furnished (g : graph.Graph) (s : scope.Scopes) (t : overlay.Map) (R : graph.Node → Prop)
    (D : graph.Instance → Nat) (T : Nat) : Prop where
  body : ∀ i : graph.Instance, i.val < g.bodies.val.length → ∃ named opened v, ∃ w : scope.Row → Nat,
    scope.declared g i = .ok named ∧ scope.Scopes.opened s g i = .ok opened ∧
    (∀ x ∈ opened.val ++ named.val, x.body.val < g.bodies.val.length) ∧
    s.levels.val[i.val]? = some v ∧
    (∀ x ∈ v.written.val, ∃ p, t.places.val[x.value.val]? = some p ∧ Tree g t R (w x) p.detected) ∧
    4 + opened.val.length + named.val.length + 8 * (v.written.val.map w).sum ≤ D i
  total : ∀ xs : List graph.Instance, xs.Nodup → (∀ i ∈ xs, i.val < g.bodies.val.length) → (xs.map D).sum ≤ T

/-- The waiting steps with a bound on the steps they still cause. -/
inductive Jobs (g : graph.Graph) (s : scope.Scopes) (t : overlay.Map) (R : graph.Node → Prop) :
    Nat → List completion.Step → Prop
  | nil : Jobs g s t R 0 []
  | body {x : scope.Inner} {b : Nat} {rest : List completion.Step} (low : x.body.val < g.bodies.val.length)
      (more : Jobs g s t R b rest) : Jobs g s t R (1+b) (.Body x::rest)
  | rows {i : graph.Instance} {j : Usize} {late : Bool} {v : scope.Level} {w : scope.Row → Nat} {b : Nat}
      {rest : List completion.Step} (low : i.val < g.bodies.val.length) (level : s.levels.val[i.val]? = some v)
      (trees : ∀ x ∈ v.written.val, ∃ p, t.places.val[x.value.val]? = some p ∧ Tree g t R (w x) p.detected)
      (more : Jobs g s t R b rest) :
      Jobs g s t R (1+4*((v.written.val.drop j.val).map w).sum+b) (.Rows i j late::rest)
  | visit {i : graph.Instance} {n : graph.Node} {a q b : Nat} {rest : List completion.Step}
      (low : i.val < g.bodies.val.length) (tree : Tree g t R a n) (cost : q + 2 = 4 * a)
      (more : Jobs g s t R b rest) : Jobs g s t R (q+b) (.Visit i n::rest)
  | slots {i : graph.Instance} {l : graph.Rows} {v : alloc.vec.Vec graph.Node} {j : Usize} {a b : Nat}
      {rest : List completion.Step} (low : i.val < g.bodies.val.length) (read : g.rows.val[l.val]? = some v)
      (trees : Trees g t R a (v.val.drop j.val)) (more : Jobs g s t R b rest) :
      Jobs g s t R (1+(v.val.drop j.val).length+b) (.Slots i l j::rest)
  | arguments {i : graph.Instance} {l : graph.Rows} {v : alloc.vec.Vec graph.Node} {j : Usize} {a q b : Nat}
      {rest : List completion.Step} (low : i.val < g.bodies.val.length) (read : g.rows.val[l.val]? = some v)
      (trees : Trees g t R a (v.val.drop j.val)) (cost : q + (v.val.drop j.val).length = 1 + 4 * a)
      (more : Jobs g s t R b rest) : Jobs g s t R (q+b) (.Arguments i l j::rest)
  | children {i : graph.Instance} {n : graph.Node} {e : graph.Expression} {es : List Address} {j : Usize}
      {a b : Nat} {rest : List completion.Step} (low : i.val < g.bodies.val.length)
      (read : g.nodes.val[n.val]? = some e) (parts : children g e.term = some es) (small : es.length ≤ Usize.max)
      (trees : Trees g t R a ((es.map Prod.fst).drop j.val)) (more : Jobs g s t R b rest) :
      Jobs g s t R (1+4*a+b) (.Children i n j::rest)
  | report {e : completion.Event} {b : Nat} {rest : List completion.Step} (told : Told g t R e)
      (other : ∀ x, e ≠ .Enter x) (more : Jobs g s t R b rest) : Jobs g s t R (1+b) (.Report e::rest)

theorem Jobs.length {b : Nat} {xs : List completion.Step} (h : Jobs g s t R b xs) : xs.length ≤ b := by
  induction h with
  | nil => simp
  | body _ _ ih => simp; omega
  | rows _ _ _ _ ih => simp; omega
  | visit _ tree cost _ ih => have := tree.pos; simp; omega
  | slots _ _ _ _ ih => simp only [List.length_cons]; omega
  | arguments _ _ trees cost _ ih => have := trees.length; simp only [List.length_cons]; omega
  | children _ _ _ _ _ _ ih => simp; omega
  | report _ _ _ ih => simp; omega

/-- The bodies met so far, in order. -/
def Met (u : scope.Index Unit) (xs : List graph.Instance) : Prop :=
  Assoc.Holds u (xs.map fun i => ((i,0#usize),()))

/-- The walk between two events. `q` bounds the steps that remain. -/
structure Tour (g : graph.Graph) (s : scope.Scopes) (t : overlay.Map) (R : graph.Node → Prop)
    (D : graph.Instance → Nat) (T : Nat) (k : completion.Completion) (xs : List graph.Instance) (q : Nat) :
    Prop where
  met : Met k.seen xs
  low : ∀ i ∈ xs, i.val < g.bodies.val.length
  work : ∃ todo b, RustM4.Stack k.work todo ∧ Jobs g s t R b todo ∧ b + T ≤ q + (xs.map D).sum

theorem lowered (i : Usize) : (core.num.Usize.saturating_sub i 1#usize).val = i.val - 1 := by
  rw [RustM3.sub_val]
  rfl

/-- The bodies of a list are put on the stack in their order. -/
theorem enter_loop_runs (list : Slice scope.Inner) : ∀ (n : Nat) (i : Usize) (k : completion.Completion)
    (todo : List completion.Step), i.val = n → n ≤ list.val.length → RustM4.Stack k.work todo →
      todo.length + n ≤ Usize.max →
      completion.Completion.enter_loop k list i ⦃ z => z.seen = k.seen ∧
        RustM4.Stack z.work ((list.val.take n).map .Body ++ todo) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro i k todo zero low stack room
    rw [completion.Completion.enter_loop.eq_def]
    have : ¬ i > 0#usize := by scalar_tac
    simp only [this,ite_false]
    exact returns rfl ⟨rfl,by simpa using stack⟩
  | succ n ih =>
    intro i k todo size low stack room
    rw [completion.Completion.enter_loop.eq_def]
    have : i > 0#usize := by scalar_tac
    have next := lowered i
    rw [size,Nat.add_sub_cancel] at next
    obtain ⟨x,read⟩ : ∃ x, list.val[n]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    simp only [this,ite_true,lift,bind_ok,fetch,next,read]
    step with stacked stack (by omega) as ⟨y,pile⟩
    refine WP.spec_mono (ih _ {k with work := y} _ next (by omega) pile (by simp; omega)) ?_
    rintro z ⟨seen,pile⟩
    refine ⟨seen,?_⟩
    have split : list.val.take (n+1) = list.val.take n ++ [x] := by
      rw [List.take_add_one,read]; rfl
    rw [split]
    simpa using pile

theorem enter_runs (list : Slice scope.Inner) {k : completion.Completion} {todo : List completion.Step}
    (stack : RustM4.Stack k.work todo) (room : todo.length + list.val.length ≤ Usize.max) :
    completion.Completion.enter k list ⦃ z => z.seen = k.seen ∧
      RustM4.Stack z.work (list.val.map .Body ++ todo) ⦄ := by
  unfold completion.Completion.enter
  have := enter_loop_runs list list.val.length (Slice.len list) k todo (by simp) le_rfl stack room
  simpa using this

theorem Jobs.bodies {b : Nat} {rest : List completion.Step} (more : Jobs g s t R b rest) :
    ∀ xs : List scope.Inner, (∀ x ∈ xs, x.body.val < g.bodies.val.length) →
      Jobs g s t R (xs.length + b) (xs.map .Body ++ rest)
  | [], _ => by simpa using more
  | x::xs, low => by
    have := Jobs.body (low x (by simp)) (bodies more xs fun y h => low y (by simp [h]))
    rw [List.length_cons,Nat.add_comm xs.length 1,Nat.add_assoc]
    exact this

/-- Everything inside a body waits before the body is left. -/
theorem schedule_runs (f : Furnished g s t R D T) {i : graph.Instance} (low : i.val < g.bodies.val.length)
    {k : completion.Completion} {todo : List completion.Step} (stack : RustM4.Stack k.work todo) {b : Nat}
    (jobs : Jobs g s t R b todo) (room : b + D i ≤ Usize.max) :
    completion.Completion.schedule k g s i ⦃ z => z.seen = k.seen ∧ ∃ todo b', RustM4.Stack z.work todo ∧
      Jobs g s t R b' todo ∧ b' ≤ b + D i ⦄ := by
  obtain ⟨named,opened,v,w,run,run',inner,level,trees,size⟩ := f.body i low
  have few := jobs.length
  unfold completion.Completion.schedule
  step with stacked stack (by omega) as ⟨p,pile⟩
  step with stacked pile (by simp only [List.length_cons]; omega) as ⟨p1,pile1⟩
  step with stacked pile1 (by simp only [List.length_cons]; omega) as ⟨p2,pile2⟩
  step with stacked pile2 (by simp only [List.length_cons]; omega) as ⟨p3,pile3⟩
  rw [run,bind_ok]
  step with enter_runs (alloc.vec.Vec.deref named) (k := {k with work := p3}) pile3
    (by simp only [List.length_cons,deref_val]; omega) as ⟨z,seen,pile4⟩
  rw [run',bind_ok]
  refine WP.spec_mono (enter_runs (alloc.vec.Vec.deref opened) pile4
    (by simp only [List.length_append,List.length_map,List.length_cons,deref_val]; omega)) ?_
  rintro z' ⟨seen',pile5⟩
  have tail := Jobs.report (e := .Signature i) (by exact low) (by simp) (.rows (j := 0#usize) (late := false) low level trees
    (.rows (j := 0#usize) (late := true) low level trees (.report (e := .Marker i) (by exact low) (by simp) jobs)))
  refine ⟨seen'.trans seen,_,_,pile5,Jobs.bodies (Jobs.bodies tail _ ?_) _ ?_,?_⟩
  · intro x mem
    exact inner x (List.mem_append_right _ (by simpa only [deref_val] using mem))
  · intro x mem
    exact inner x (List.mem_append_left _ (by simpa only [deref_val] using mem))
  · have zero : (0#usize : Usize).val = 0 := rfl
    simp only [deref_val,zero,List.drop_zero]
    omega

/-- One step is done, and fewer than `n` steps remain. No body was entered. -/
def Shorter (g : graph.Graph) (s : scope.Scopes) (t : overlay.Map) (R : graph.Node → Prop)
    (k : completion.Completion) (n : Nat) (z : completion.Completion) : Prop :=
  z.seen = k.seen ∧ ∃ todo b, RustM4.Stack z.work todo ∧ Jobs g s t R b todo ∧ b + 1 ≤ n

theorem row_runs {i : graph.Instance} (low : i.val < g.bodies.val.length) {v : scope.Level}
    (level : s.levels.val[i.val]? = some v) {w : scope.Row → Nat}
    (trees : ∀ x ∈ v.written.val, ∃ p, t.places.val[x.value.val]? = some p ∧ Tree g t R (w x) p.detected)
    {k : completion.Completion} {todo : List completion.Step} (stack : RustM4.Stack k.work todo) {b : Nat}
    (jobs : Jobs g s t R b todo) (j : Usize) (late : Bool)
    (room : 1 + 4 * ((v.written.val.drop j.val).map w).sum + b < Usize.max) :
    completion.Completion.row k s t i j late
      ⦃ z => Shorter g s t R k (1 + 4 * ((v.written.val.drop j.val).map w).sum + b) z ⦄ := by
  have few := jobs.length
  unfold completion.Completion.row
  rw [(SourceScheduledTables.level_iff _).mpr level,bind_ok]
  simp only [deref_val,fetch,bind_ok]
  cases read : v.written.val[j.val]? with
  | none => exact returns rfl ⟨rfl,_,_,stack,jobs,by omega⟩
  | some x =>
    obtain ⟨less,at_j⟩ := List.getElem?_eq_some_iff.mp read
    have next := follows j less v.written.property
    obtain ⟨p,place,tree⟩ := trees x (List.mem_of_getElem? read)
    have pos := tree.pos
    have split : v.written.val.drop j.val = x :: v.written.val.drop (j.val+1) := by
      rw [List.drop_eq_getElem_cons less,at_j]
    rw [split,List.map_cons,List.sum_cons] at room ⊢
    simp only [lift,bind_ok]
    step with stacked stack (by omega) as ⟨y,pile⟩
    have rest := Jobs.rows (j := core.num.Usize.saturating_add j 1#usize) (late := late) low level trees jobs
    rw [next] at rest
    split
    · have spot : overlay.Map.at t x.value = .ok p := by simp [overlay.Map.at,deref_val,fetch,place]
      rw [spot,bind_ok]
      step with stacked pile (by simp only [List.length_cons]; omega) as ⟨y',pile'⟩
      exact ⟨rfl,_,_,pile',.visit (q := 4*w x-2) low tree (by omega) rest,by omega⟩
    · exact returns rfl ⟨rfl,_,_,pile,rest,by omega⟩

theorem tour_visit {i : graph.Instance} (low : i.val < g.bodies.val.length) {n : graph.Node} {a q : Nat}
    (tree : Tree g t R a n) (cost : q + 2 = 4 * a) {k : completion.Completion} {todo : List completion.Step}
    (stack : RustM4.Stack k.work todo) {b : Nat} (jobs : Jobs g s t R b todo) (room : q + b < Usize.max) :
    completion.Completion.visit k g i n ⦃ z => Shorter g s t R k (q + b) z ⦄ := by
  have few := jobs.length
  obtain ⟨e,es,p,read,parts,trees,size⟩ := tree.parts
  obtain ⟨e',read',known⟩ := tree.known
  cases Option.some.inj (read.symm.trans read')
  have short : es.length ≤ p := by simpa using trees.length
  have get : graph.Graph.expr g n = .ok e := (Admit.expr_iff ..).mpr read
  unfold completion.Completion.visit
  rw [get,bind_ok]
  cases term : e.term
  case Block body =>
    dsimp only
    step with stacked stack (by omega) as ⟨y,pile⟩
    exact ⟨rfl,_,_,pile,.body (known.block _ term) jobs,by omega⟩
  case Call function args =>
    simp only [term,children,Option.map_eq_some_iff] at parts
    obtain ⟨v,list,rfl⟩ := parts
    simp only [List.map_cons,arguments_fst] at trees
    obtain ⟨a₁,z,head,tail,sum⟩ := trees.uncons
    have pos := head.pos
    have count := tail.length
    dsimp only [tagged] at head ⊢
    have zero : v.val.drop (0#usize : Usize).val = v.val := by simp
    have last : Jobs g s t R (1 + 4 * z - v.val.length + b) (.Arguments i args 0#usize::todo) :=
      .arguments low list (by rw [zero]; exact tail) (by rw [zero]; omega) jobs
    have next := Jobs.slots (j := 0#usize) low list (by rw [zero]; exact tail) last
    rw [zero] at next
    step with stacked stack (by omega) as ⟨y,pile⟩
    step with stacked pile (by simp only [List.length_cons]; omega) as ⟨y1,pile1⟩
    step with stacked pile1 (by simp only [List.length_cons]; omega) as ⟨y2,pile2⟩
    exact ⟨rfl,_,_,pile2,.visit (q := 4*a₁-2) low head (by omega) next,by omega⟩
  case Dot receiver member caller args fallback =>
    dsimp only
    cases args with
    | none =>
      simp only [term,children,Option.some.injEq] at parts
      subst parts
      obtain ⟨a₁,z,head,tail,sum⟩ := trees.uncons
      have pos := head.pos
      dsimp only [tagged] at head ⊢
      step with stacked stack (by omega) as ⟨y,pile⟩
      exact ⟨rfl,_,_,pile,.visit (q := 4*a₁-2) low head (by omega) jobs,by omega⟩
    | some l =>
      simp only [term,children,Option.map_eq_some_iff] at parts
      obtain ⟨v,list,rfl⟩ := parts
      simp only [List.map_cons,arguments_fst] at trees
      obtain ⟨a₁,z,head,tail,sum⟩ := trees.uncons
      obtain ⟨a₂,z',head',tail',sum'⟩ := tail.uncons
      have pos := head.pos
      have pos' := head'.pos
      have count := tail'.length
      dsimp only [tagged] at head ⊢
      have zero : v.val.drop (0#usize : Usize).val = v.val := by simp
      have first : Jobs g s t R (4*a₁-2+b) (.Visit i receiver::todo) := .visit low head (by omega) jobs
      have last : Jobs g s t R (1 + 4 * z' - v.val.length + (4*a₁-2+b)) (.Arguments i l 0#usize::.Visit i receiver::todo) :=
        .arguments low list (by rw [zero]; exact tail') (by rw [zero]; omega) first
      have next := Jobs.slots (j := 0#usize) low list (by rw [zero]; exact tail') last
      rw [zero] at next
      step with stacked stack (by omega) as ⟨y,pile⟩
      step with stacked pile (by simp only [List.length_cons]; omega) as ⟨y1,pile1⟩
      step with stacked pile1 (by simp only [List.length_cons]; omega) as ⟨y2,pile2⟩
      step with stacked pile2 (by simp only [List.length_cons]; omega) as ⟨y3,pile3⟩
      exact ⟨rfl,_,_,pile3,.report (e := .Slot i receiver) ⟨low,_,head⟩ (by simp) next,by omega⟩
  all_goals
    dsimp only
    step with stacked stack (by omega) as ⟨y,pile⟩
    exact ⟨rfl,_,_,pile,.children low read parts (by omega) (by simpa using trees) jobs,by omega⟩

theorem before_runs (s : scope.Scopes) (i : graph.Instance) : scope.Scopes.before s i ⦃ _b => True ⦄ := by
  unfold scope.Scopes.before scope.Scopes.entered scope.Scopes.current
  simp only [deref_val,fetch,bind_ok]
  refine via (fun _ => True) (by repeat' first | split | exact returns rfl trivial) ?_
  intro b _
  split
  · refine via (fun _ => True) (by repeat' first | split | exact returns rfl trivial) ?_
    intro b _
    exact returns rfl trivial
  · exact returns rfl trivial

/-- One more event. A body is entered at most once. -/
def Goes (g : graph.Graph) (s : scope.Scopes) (t : overlay.Map) (R : graph.Node → Prop)
    (D : graph.Instance → Nat) (T : Nat) (xs : List graph.Instance) (q : Nat) (o : Option completion.Event)
    (z : completion.Completion) : Prop :=
  (∀ e, o = some e → Told g t R e) ∧ ∃ ys r, Tour g s t R D T z ys r ∧ r < q ∧
    ((ys = xs ∧ ∀ x, o ≠ some (.Enter x)) ∨
      ∃ x, o = some (.Enter x) ∧ x.body ∉ xs ∧ ys = xs ++ [x.body])

theorem Met.nodup {u : scope.Index Unit} {xs : List graph.Instance} (h : Met u xs) : xs.Nodup := by
  have := h.keys
  rw [List.map_map] at this
  exact List.Nodup.of_map _ this

theorem few_bodies (f : Furnished g s t R D T) : ∀ xs : List graph.Instance,
    (∀ i ∈ xs, i.val < g.bodies.val.length) → xs.length ≤ (xs.map D).sum
  | [], _ => by simp
  | i::xs, low => by
    have := few_bodies f xs fun j h => low j (by simp [h])
    obtain ⟨_,_,_,_,_,_,_,_,_,size⟩ := f.body i (low i (by simp))
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

theorem enters_runs (f : Furnished g s t R D T) (big : T < Usize.max) {k : completion.Completion}
    {xs : List graph.Instance} (met : Met k.seen xs) (low : ∀ i ∈ xs, i.val < g.bodies.val.length)
    {rest : List completion.Step} (stack : RustM4.Stack k.work rest) {b q : Nat} (jobs : Jobs g s t R b rest)
    {x : scope.Inner} (here : x.body.val < g.bodies.val.length) (left : 1 + b + T ≤ q + (xs.map D).sum)
    (room : q ≤ Usize.max) :
    completion.Completion.advance k g s t (.Body x) ⦃ o z => Goes g s t R D T xs q o z ⦄ := by
  have once := met.nodup
  have bound := f.total xs once low
  have few := few_bodies f xs low
  unfold completion.Completion.advance
  dsimp only
  step with before_runs as ⟨old⟩
  split
  · exact returns rfl ⟨by simp,xs,q-1,⟨met,low,_,_,stack,jobs,by omega⟩,by omega,.inl ⟨rfl,by simp⟩⟩
  obtain ⟨u,put,held⟩ := met.put x.body 0#usize () (by simp; omega)
  rw [put,bind_ok]
  simp only [uncurry_apply_pair]
  cases fresh : (Assoc.find (xs.map fun i => ((i,0#usize),())) x.body 0#usize).isNone with
  | false =>
    rw [fresh] at held
    simp only [Bool.false_eq_true,ite_false] at held ⊢
    exact returns rfl ⟨by simp,xs,q-1,⟨held,low,_,_,stack,jobs,by omega⟩,by omega,.inl ⟨rfl,by simp⟩⟩
  | true =>
    rw [fresh] at held
    simp only [ite_true] at held ⊢
    have new : x.body ∉ xs := by
      have := Assoc.unseen.mp (Option.isNone_iff_eq_none.mp fresh)
      intro mem
      exact this (by simp [mem])
    have low' : ∀ i ∈ xs ++ [x.body], i.val < g.bodies.val.length := by
      intro i mem
      rcases List.mem_append.mp mem with old | last
      · exact low i old
      · rw [List.mem_singleton.mp last]; exact here
    have total := f.total (xs ++ [x.body]) (by
      rw [List.nodup_append]
      exact ⟨once,by simp,by rintro a ha b hb rfl; exact new (List.mem_singleton.mp hb ▸ ha)⟩) low'
    simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil] at total
    step with schedule_runs f here (k := {k with seen := u}) stack jobs (by omega) as ⟨z,seen,todo,b',pile,work,size⟩
    refine ⟨by rintro _ ⟨⟩; exact here,xs ++ [x.body],q-1,⟨?_,low',todo,b',pile,work,?_⟩,by omega,
      .inr ⟨x,rfl,new,rfl⟩⟩
    · unfold Met
      rw [seen,List.map_append]
      exact held
    · simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil]
      omega

theorem Shorter.goes {k z : completion.Completion} {xs : List graph.Instance} (met : Met k.seen xs)
    (low : ∀ i ∈ xs, i.val < g.bodies.val.length) {n q : Nat} (h : Shorter g s t R k n z)
    (left : n + T ≤ q + (xs.map D).sum) (bound : (xs.map D).sum ≤ T) {o : Option completion.Event}
    (told : ∀ e, o = some e → Told g t R e) (same : ∀ x, o ≠ some (.Enter x)) :
    Goes g s t R D T xs q o z := by
  obtain ⟨seen,todo,b,pile,jobs,less⟩ := h
  exact ⟨told,xs,q-1,⟨seen ▸ met,low,todo,b,pile,jobs,by omega⟩,by omega,.inl ⟨rfl,same⟩⟩

private theorem slot_rows {l : graph.Rows} {v : alloc.vec.Vec graph.Node} (read : g.rows.val[l.val]? = some v) :
    graph.Graph.bundle_items g l = .ok (alloc.vec.Vec.deref v) := by
  unfold graph.Graph.bundle_items
  simp only [deref_val,fetch,read,bind_ok]

theorem advance_runs (f : Furnished g s t R D T) (big : T < Usize.max) {k : completion.Completion}
    {xs : List graph.Instance} (met : Met k.seen xs) (low : ∀ i ∈ xs, i.val < g.bodies.val.length)
    {x : completion.Step} {rest : List completion.Step} (stack : RustM4.Stack k.work rest) {b q : Nat}
    (jobs : Jobs g s t R b (x::rest)) (left : b + T ≤ q + (xs.map D).sum) (room : q < Usize.max) :
    completion.Completion.advance k g s t x ⦃ o z => Goes g s t R D T xs q o z ⦄ := by
  have bound := f.total xs met.nodup low
  cases jobs with
  | body here more => exact enters_runs f big met low stack more here (by omega) (by omega)
  | @rows i j late v w a _ here level trees more =>
    unfold completion.Completion.advance
    dsimp only
    step with row_runs here level trees stack more j late (by omega) as ⟨z,ok⟩
    exact ok.goes met low left bound (by simp) (by simp)
  | @visit i n a c _ _ here tree cost more =>
    unfold completion.Completion.advance
    dsimp only
    step with tour_visit here tree cost stack more (by omega) as ⟨z,ok⟩
    exact ok.goes met low left bound (by rintro _ ⟨⟩; exact ⟨here,_,tree⟩) (by simp)
  | @slots i l v j a c _ here read trees more =>
    have few := more.length
    unfold completion.Completion.advance
    dsimp only
    rw [slot_rows read,bind_ok]
    simp only [deref_val,fetch,bind_ok]
    cases at_j : v.val[j.val]? with
    | none =>
      exact returns rfl (Shorter.goes met low ⟨rfl,_,_,stack,more,by omega⟩ left bound (by simp) (by simp))
    | some n =>
      obtain ⟨less,same⟩ := List.getElem?_eq_some_iff.mp at_j
      have next := follows j less v.property
      have split : v.val.drop j.val = n :: v.val.drop (j.val+1) := by
        rw [List.drop_eq_getElem_cons less,same]
      rw [split] at trees left
      obtain ⟨a₁,a₂,head,tail,_⟩ := trees.uncons
      simp only [List.length_cons] at left
      simp only [lift,bind_ok]
      step with stacked stack (by omega) as ⟨y,pile⟩
      refine Shorter.goes (z := {k with work := y}) (o := some (.Slot i n)) met low ⟨rfl,_,_,pile,.slots here read (by rw [next]; exact tail) more,?_⟩ left bound
        (by rintro _ ⟨⟩; exact ⟨here,_,head⟩) (by simp)
      rw [next]
      omega
  | @arguments i l v j a c d _ here read trees cost more =>
    have few := more.length
    unfold completion.Completion.advance
    dsimp only
    rw [slot_rows read,bind_ok]
    simp only [deref_val,fetch,bind_ok]
    cases at_j : v.val[j.val]? with
    | none =>
      have none_left := List.getElem?_eq_none_iff.mp at_j
      have : (v.val.drop j.val).length = 0 := by simp; omega
      exact returns rfl (Shorter.goes met low ⟨rfl,_,_,stack,more,by omega⟩ left bound (by simp) (by simp))
    | some n =>
      obtain ⟨less,same⟩ := List.getElem?_eq_some_iff.mp at_j
      have next := follows j less v.property
      have split : v.val.drop j.val = n :: v.val.drop (j.val+1) := by
        rw [List.drop_eq_getElem_cons less,same]
      rw [split] at trees cost
      obtain ⟨a₁,a₂,head,tail,sum⟩ := trees.uncons
      have pos := head.pos
      have count := tail.length
      simp only [List.length_cons] at cost
      simp only [lift,bind_ok]
      step with stacked stack (by omega) as ⟨y,pile⟩
      step with stacked pile (by simp only [List.length_cons]; omega) as ⟨y1,pile1⟩
      exact Shorter.goes (z := {k with work := y1}) (o := none) met low ⟨rfl,_,_,pile1,.visit (q := 4*a₁-2) here head (by omega)
        (.arguments (q := 1+4*a₂-(v.val.drop (j.val+1)).length) here read (by rw [next]; exact tail)
          (by rw [next]; omega) more),by omega⟩ left bound (by simp) (by simp)
  | @children i n e es j a c _ here read parts small trees more =>
    have few := more.length
    have get : graph.Graph.expr g n = .ok e := (Admit.expr_iff ..).mpr read
    unfold completion.Completion.advance
    dsimp only
    rw [get,bind_ok]
    step with child_runs parts j as ⟨o,found⟩
    cases o with
    | none =>
      exact returns rfl (Shorter.goes met low ⟨rfl,_,_,stack,more,by omega⟩ left bound (by simp) (by simp))
    | some x =>
      obtain ⟨n',m⟩ := x
      obtain ⟨less,same⟩ := List.getElem?_eq_some_iff.mp found.symm
      have next := follows j (by simpa using less) small
      have split : (es.map Prod.fst).drop j.val = n' :: (es.map Prod.fst).drop (j.val+1) := by
        rw [List.drop_eq_getElem_cons less,same]
      rw [split] at trees
      obtain ⟨a₁,a₂,head,tail,sum⟩ := trees.uncons
      have pos := head.pos
      simp only [lift,bind_ok]
      step with stacked stack (by omega) as ⟨y,pile⟩
      step with stacked pile (by simp only [List.length_cons]; omega) as ⟨y1,pile1⟩
      exact Shorter.goes (z := {k with work := y1}) (o := none) met low ⟨rfl,_,_,pile1,.visit (q := 4*a₁-2) here head (by omega)
        (.children here read parts small (by rw [next]; exact tail) more),by omega⟩ left bound (by simp) (by simp)
  | @report e c _ told other more =>
    unfold completion.Completion.advance
    dsimp only
    exact returns rfl (Shorter.goes met low ⟨rfl,_,_,stack,more,by omega⟩ left bound (by rintro _ ⟨⟩; exact told)
      (by rintro x ⟨⟩; exact other x rfl))

/-- The walk reaches the next event or its end. -/
theorem next_loop_runs (f : Furnished g s t R D T) (big : T < Usize.max) : ∀ (q : Nat)
    (k : completion.Completion) (xs : List graph.Instance), Tour g s t R D T k xs q → q < Usize.max →
      completion.Completion.next_loop k g s t ⦃ o z => o = none ∨ Goes g s t R D T xs q o z ⦄ := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro k xs h room
    obtain ⟨todo,b,stack,jobs,left⟩ := h.work
    rw [completion.Completion.next_loop.eq_def]
    cases todo with
    | nil =>
      rw [stack.nil,bind_ok]
      exact returns rfl (.inl rfl)
    | cons x rest =>
      obtain ⟨p,run,pile⟩ := stack.pop
      rw [run,bind_ok]
      dsimp only
      step with advance_runs f big (k := {k with work := p}) h.met h.low pile jobs left room as ⟨o,z,goes⟩
      cases o with
      | some e => exact returns rfl (.inr goes)
      | none =>
        obtain ⟨_,ys,r,tour,less,kind⟩ := goes
        have same : ys = xs := by
          rcases kind with ⟨same,_⟩ | ⟨x,bad,_⟩
          · exact same
          · cases bad
        subst same
        simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
        refine WP.spec_mono (ih r less z ys tour (by omega)) ?_
        rintro ⟨o,z'⟩ (done | ⟨told,zs,r',tour',less',kind'⟩)
        · exact .inl done
        · exact .inr ⟨told,zs,r',tour',by omega,kind'⟩

theorem next_runs (f : Furnished g s t R D T) (big : T < Usize.max) {q : Nat} {k : completion.Completion}
    {xs : List graph.Instance} (h : Tour g s t R D T k xs q) (room : q < Usize.max) :
    completion.Completion.next k g s t ⦃ o z => o = none ∨ Goes g s t R D T xs q o z ⦄ :=
  next_loop_runs f big q k xs h room

/-- The walk starts at the first body of the order. -/
theorem tour_starts (first : ∀ i, s.order.val[0]? = some i → i.val < g.bodies.val.length) :
    completion.Completion.new s ⦃ k => Tour g s t R D T k [] (1+T) ⦄ := by
  obtain ⟨p,run,empty⟩ := RustM4.Stack.fresh completion.Step
  obtain ⟨u,run',seen⟩ := Assoc.fresh Unit
  unfold completion.Completion.new
  simp only [run,run',deref_val,fetch,bind_ok]
  cases read : s.order.val[0]? with
  | none =>
    have : s.order.val[(0#usize : Usize).val]? = none := read
    simp only [this,bind_ok]
    exact returns rfl ⟨seen,by simp,[],0,empty,.nil,by simp⟩
  | some i =>
    have : s.order.val[(0#usize : Usize).val]? = some i := read
    simp only [this]
    have space := RustM3.spaceForSource
    step with stacked empty (by simp only [List.length_nil]; omega) as ⟨y,pile⟩
    exact ⟨seen,by simp,_,_,pile,.body (first i read) .nil,by simp⟩

end RustM4.Configured.SourceChoosing
