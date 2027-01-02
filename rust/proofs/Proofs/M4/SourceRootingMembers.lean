import Proofs.M4.SourceRootingDirectory

/-! The members of a recursive group. Each lifted parameter of an answer becomes one vertex, and the
vertex is paid for before it is made. -/

namespace RustM4.Configured.SourceRooting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceReplaying

variable {g h : graph.Graph} {ns : List Nat} {m u : budget.Meter} {d : signature.origins.Directory} {M N H E n : Nat}
  {ks : List signature.Key} {c : signature.origins.Component} {xs : List signature.origins.Vertex} {t : overlay.Map}
  {y : signature.System} {cs : alloc.vec.Vec Bool} {S : catalog.Key → Prop} {p : signature.replay.Replay}

/-- An edge leads to a vertex of the component, or it carries a parameter from a stored list. -/
def Edged (ns : List Nat) (size : Nat) : signature.origins.Edge → Prop
  | .Leaf r => Leafy ns r.parameter
  | .Via v => v.val < size

/-- A vertex is a lifted parameter of one member, which is the key of its equation. -/
structure Node (g : graph.Graph) (ks : List signature.Key) (ns : List Nat) (size : Nat) (x : signature.origins.Vertex) :
    Prop where
  place : Placed g x.name x.at
  member : ks[x.member.val]? = some x.equation
  edges : ∀ e ∈ x.edges.val, Edged ns size e
  resolved : ∀ p, x.resolved = some p → Leafy ns p

/-- The edges of all vertices. -/
def links (xs : List signature.origins.Vertex) : Nat := (xs.map fun x => x.edges.val.length).sum

/-- The component of the members `ks`. All its vertices and edges are paid for. -/
structure Woven (g : graph.Graph) (m : budget.Meter) (ns : List Nat) (ks : List signature.Key)
    (c : signature.origins.Component) : Prop where
  table : Aligned c.addresses
  few : c.addresses.entries.val.length ≤ c.nodes.val.length
  known : ∀ a n x, Entry c.addresses a n x → x.val < c.nodes.val.length
  nodes : ∀ x ∈ c.nodes.val, Node g ks ns c.nodes.val.length x
  lifts : c.lifts.val.length = ks.length
  callees : ∀ ls ∈ c.lifts.val, ∀ z ∈ ls.val, z.callee.val < g.bodies.val.length
  paid : c.nodes.val.length + links c.nodes.val ≤ m.storage.val
  most : c.nodes.val.length + links c.nodes.val ≤ m.max_storage.val

theorem Edged.mono {a b : Nat} {e : signature.origins.Edge} (good : Edged ns a e) (le : a ≤ b) : Edged ns b e := by
  cases e with
  | Leaf r => exact good
  | Via v => exact lt_of_lt_of_le (show v.val < a from good) le

theorem Woven.later (w : Woven g m ns ks c) (a : Adds g h) (more : Later m u) : Woven h u ns ks c :=
  ⟨w.table,w.few,w.known,fun x mem => ⟨(w.nodes x mem).place.adds a,(w.nodes x mem).member,(w.nodes x mem).edges,
    (w.nodes x mem).resolved⟩,w.lifts,fun ls mem z hit => by rw [a.program]; exact w.callees ls mem z hit,w.paid.trans more.storage,
    by rw [more.max_storage]; exact w.most⟩

/-- A new component has no members. -/
theorem woven_new (g : graph.Graph) (m : budget.Meter) (ns : List Nat) :
    signature.origins.Component.new ⦃ c => Woven g m ns [] c ⦄ := by
  obtain ⟨i,run,ok,empty,none'⟩ := Ownership.empty Usize
  unfold signature.origins.Component.new
  rw [run,bind_ok]
  exact returns rfl ⟨ok,by simp [empty],fun a n x hit => (nomatch (none' a n x).mpr hit),by simp,by simp,by simp,by simp [links],
    by simp [links]⟩

/-- One more member, before its vertices. -/
private theorem Woven.member (w : Woven g m ns ks c) {k : signature.Key} {ls : alloc.vec.Vec signature.lists.Lift}
    {v : alloc.vec.Vec (alloc.vec.Vec signature.lists.Lift)} (eq : v.val = c.lifts.val ++ [ls])
    (good : ∀ z ∈ ls.val, z.callee.val < g.bodies.val.length) : Woven g m ns (ks ++ [k]) ⟨c.addresses,c.nodes,v⟩ := by
  refine ⟨w.table,w.few,w.known,fun x mem => ?_,by simp [eq,w.lifts],fun l mem z hit => ?_,w.paid,w.most⟩
  · have old := w.nodes x mem
    refine ⟨old.place,?_,old.edges,old.resolved⟩
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp old.member).1]
    exact old.member
  · simp only [eq,List.mem_append,List.mem_singleton] at mem
    rcases mem with mem | rfl
    · exact w.callees l mem z hit
    · exact good z hit

private theorem vertices_loop {o : budget.Meter} (e : Surveyed g o d) {k : signature.Key} {own : graph.Patterns} {j : Usize}
    {ls : alloc.vec.Vec (alloc.vec.Vec signature.lists.Lift)} (here : ks[j.val]? = some k) :
    ∀ (xs : List graph.Pattern) (z : walk.PatternWalk) (i : scope.Index Usize) (v : alloc.vec.Vec signature.origins.Vertex)
      (m : budget.Meter), Patterns.Ready g z xs → Woven g m ns ks ⟨i,v,ls⟩ →
      katlang_kernel.signature.origins.Component.add_loop1 g i v d m k own j z
        ⦃ i' w u => Woven g u ns ks ⟨i',w,ls⟩ ∧ Later m u ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro z i v m ready w
    rw [katlang_kernel.signature.origins.Component.add_loop1.eq_def]
    step with located_at ready as ⟨o,d,eq,_,_⟩
    cases o with
    | some x => simp at eq
    | none => exact returns rfl ⟨w,.refl m⟩
  | cons p xs ih =>
    intro z i v m ready w
    rw [katlang_kernel.signature.origins.Component.add_loop1.eq_def]
    step with located_at ready as ⟨o,z1,eq,rest,stands⟩
    cases o with
    | none => simp at eq
    | some t =>
      obtain ⟨a,i1,⟨kind,written,origin⟩⟩ := t
      simp only [Option.map_some,List.head?_cons,Option.some.injEq] at eq
      subst eq
      have place := stands a i1 _ rfl
      cases kind
      case Bind b =>
        refine WP.spec_bind (lookup_runs e own b.name) ?_
        intro o1 _
        split
        swap
        · exact ih z1 i v m rest w
        obtain ⟨o2,run,_⟩ := indexed w.table k b.name
        rw [run,bind_ok]
        split
        swap
        · exact ih z1 i v m rest w
        refine WP.spec_bind (SourceChoosing.allocate_runs m 1#usize) ?_
        rintro ⟨paid,m1⟩ ⟨later,yes,_⟩
        simp only [uncurry_apply_pair] at later yes ⊢
        have next := w.later (.refl g) later
        cases paid with
        | false =>
          simp only [Bool.false_eq_true,ite_false]
          refine WP.spec_mono (ih z1 i v m1 rest next) ?_
          rintro ⟨i',w',u⟩ ⟨a,b⟩
          exact ⟨a,later.trans b⟩
        | true =>
          simp only [ite_true]
          obtain ⟨_,grown,cap⟩ := yes rfl
          have cap := cap (by simp)
          have few : i.entries.val.length ≤ v.val.length := w.few
          have size : v.val.length + links v.val ≤ m.storage.val := w.paid
          have top := m1.storage.hmax
          have one : (1#usize).val = 1 := rfl
          have len : (alloc.vec.Vec.len v).val = v.val.length := by simp
          obtain ⟨fresh,i2,run,ok,_,change⟩ := Ownership.insert w.table k b.name (alloc.vec.Vec.len v)
            (show i.entries.val.length < Usize.max by scalar_tac)
          rw [run,bind_ok]
          simp only [uncurry_apply_pair]
          obtain ⟨v1,push,eq⟩ := RustM2.push v
            (⟨(a,i1),j,k,b.name,alloc.vec.Vec.new signature.origins.Edge,none⟩ : signature.origins.Vertex) (by scalar_tac)
          rw [push,bind_ok]
          have more : i2.entries.val.length ≤ i.entries.val.length + 1 ∧
              ∀ a n x, Entry i2 a n x → x.val < v.val.length + 1 := by
            cases fresh with
            | false =>
              have same : i2 = i := change
              subst same
              exact ⟨by omega,fun a n x hit => Nat.lt_succ_of_lt (w.known a n x hit)⟩
            | true =>
              refine ⟨by rw [change.1]; simp,fun a n x hit => ?_⟩
              rcases (change.2 ..).mp hit with old | ⟨_,_,rfl⟩
              · exact Nat.lt_succ_of_lt (w.known a n x old)
              · rw [len]; omega
          have grow : v1.val.length = v.val.length + 1 := by rw [eq]; simp
          have good : Woven g m1 ns ks ⟨i2,v1,ls⟩ := by
            have edges : links v1.val = links v.val := by rw [eq]; simp [links]
            refine ⟨ok,?_,?_,?_,w.lifts,w.callees,?_,?_⟩
            · simp only [grow]; omega
            · simp only [grow]; exact more.2
            · simp only [grow]
              intro x mem
              rw [eq,List.mem_append,List.mem_singleton] at mem
              rcases mem with mem | rfl
              · have old := w.nodes x mem
                exact ⟨old.place,old.member,fun e hit => (old.edges e hit).mono (Nat.le_succ _),old.resolved⟩
              · exact ⟨⟨_,b,place,rfl,rfl⟩,here,by simp,fun _ no => nomatch no⟩
            · simp only [grow]
              rw [edges]
              omega
            · simp only [grow]
              rw [edges,later.max_storage]
              omega
          refine WP.spec_mono (ih z1 i2 v1 m1 rest good) ?_
          rintro ⟨i',w',u⟩ ⟨a,b⟩
          exact ⟨a,later.trans b⟩
      all_goals exact ih z1 i v m rest w

private theorem visits_loop (shelf : Shelf g M N) (few : g.patterns.val.length < Usize.max) :
    ∀ (zs : List signature.lists.Lift) (it : core.slice.iter.Iter signature.lists.Lift) (d : signature.origins.Directory)
      (m : budget.Meter), Rest it zs → (∀ z ∈ zs, z.list.val < g.patterns.val.length) → Surveyed g m d →
      signature.origins.Component.add_loop0 it g d m ⦃ i u => Surveyed g u i ∧ Later m u ⦄ := by
  intro zs
  induction zs with
  | nil =>
    intro it d m rest _ e
    rw [signature.origins.Component.add_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨e,.refl m⟩
  | cons z zs ih =>
    intro it d m rest low e
    obtain ⟨j,next,rest'⟩ := more rest
    rw [signature.origins.Component.add_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (visit_runs shelf few e (low z List.mem_cons_self)) ?_
    rintro ⟨d1,m1⟩ ⟨good,later⟩
    simp only [uncurry_apply_pair] at good later ⊢
    refine WP.spec_mono (ih j d1 m1 rest' (fun x mem => low x (List.mem_cons_of_mem _ mem)) good) ?_
    rintro ⟨i,u⟩ ⟨a,b⟩
    exact ⟨a,later.trans b⟩

/-- One member enters the component. -/
private theorem add_runs (shelf : Shelf g M N) (few : g.patterns.val.length < Usize.max) (e : Surveyed g m d) (w : Woven g m ns ks c)
    (room : ks.length < Usize.max) {k : signature.Key} {own : graph.Patterns} {a : signature.Answer}
    (stored : own.val < g.patterns.val.length) (shelved : Shelved g a) (ls : alloc.vec.Vec signature.lists.Lift)
    (good : ∀ z ∈ ls.val, z.list.val < g.patterns.val.length ∧ z.callee.val < g.bodies.val.length) :
    katlang_kernel.signature.origins.Component.add c g d (k,own,a) ls m ⦃ c' d' u =>
      Woven g u ns (ks ++ [k]) c' ∧ Surveyed g u d' ∧ Later m u ⦄ := by
  have v : (alloc.vec.Vec.deref ls).val = ls.val := Slice.from_val _ _
  have len : (alloc.vec.Vec.len c.lifts).val = ks.length := by simp [w.lifts]
  unfold katlang_kernel.signature.origins.Component.add
  refine WP.spec_bind (visit_runs shelf few e stored) ?_
  rintro ⟨d1,m1⟩ ⟨e1,later1⟩
  simp only [uncurry_apply_pair,core.slice.Slice.iter,bind_ok] at e1 later1 ⊢
  refine WP.spec_bind (visits_loop shelf few ls.val _ d1 m1 (by rw [←v]; exact rest_start _) (fun z mem => (good z mem).1) e1) ?_
  rintro ⟨d2,m2⟩ ⟨e2,later2⟩
  simp only [uncurry_apply_pair] at e2 later2 ⊢
  have later := later1.trans later2
  obtain ⟨z,push,eq⟩ := RustM2.push c.lifts ls (by rw [w.lifts]; exact room)
  rw [push,bind_ok]
  have next := (w.later (.refl g) later).member (k := k) eq fun z mem => (good z mem).2
  split
  · obtain ⟨b,read⟩ : ∃ b, g.patterns.val[a.patterns.val]? = some b := ⟨_,List.getElem?_eq_getElem shelved.2⟩
    obtain ⟨xs,all,_⟩ := shelf.finite b (List.mem_of_getElem? read)
    obtain ⟨z1,run,ready⟩ := Patterns.start read all
    rw [run,bind_ok]
    refine WP.spec_bind (vertices_loop (ls := z) e2 (by rw [len]; simp) xs z1 c.addresses c.nodes m2 ready next) ?_
    rintro ⟨i,v1,m3⟩ ⟨w3,later3⟩
    simp only [uncurry_apply_pair] at w3 later3 ⊢
    exact returns rfl ⟨w3,e2.later (.refl g) later3,later.trans later3⟩
  · exact returns rfl ⟨next,e2,later⟩

private theorem members_loop (fit : Fit g y) (shelf : Shelf g M N) (few : g.patterns.val.length < Usize.max)
    (bodies : g.bodies.val.length < Usize.max) :
    ∀ (ks done : List signature.Key) (it : core.slice.iter.Iter signature.Key) (p : signature.replay.Replay) (m : budget.Meter)
      (c : signature.origins.Component), Rest it ks → Listing g N H S p.lists n → Celled g y p → p.classes = cs →
      (∀ k ∈ ks, k.val < y.equations.val.length) → (∀ k ∈ ks, Ready t g y cs (Has p.lists.views) k) →
      Surveyed g m p.first → Woven g m ns done c → done.length + ks.length ≤ Usize.max →
      katlang_kernel.signature.replay.Replay.seal_loop0 it p g t y m c ⦃ q h u d => h = g ∧ q = {p with first := q.first} ∧
        Surveyed g u q.first ∧ Woven g u ns (done ++ ks) d ∧ Later m u ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro done it p m c rest _ _ _ _ _ e w _
    rw [katlang_kernel.signature.replay.Replay.seal_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨rfl,rfl,e,by simpa using w,.refl m⟩
  | cons k ks ih =>
    intro done it p m c rest list cells same low ready e w room
    simp only [List.length_cons] at room
    obtain ⟨j,next,rest'⟩ := more rest
    have here := low k List.mem_cons_self
    obtain ⟨x,found,read,_,stored,reads⟩ := finishes (equation_fit fit here)
    rw [katlang_kernel.signature.replay.Replay.seal_loop0.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (lifts_again fit list cells read bodies (by rw [same]; exact ready k List.mem_cons_self x read)) ?_
    rintro ⟨ls,p1,g1,m1⟩ ⟨rfl,rfl,lifted,_,later1⟩
    simp only [uncurry_apply_pair] at lifted later1 ⊢
    refine WP.spec_bind (cell_runs cells here) ?_
    rintro a ⟨_,shelved⟩
    rw [found,bind_ok]
    refine WP.spec_bind (add_runs (k := k) shelf few (e.later (.refl _) later1) (w.later (.refl _) later1) (by omega) stored shelved ls
      fun z mem => ?_) ?_
    · obtain ⟨low',r,hit,eq⟩ := lifted z mem
      exact ⟨low',by rw [eq]; exact (reads r (List.mem_of_getElem? hit)).2.1⟩
    rintro ⟨c1,d1,m2⟩ ⟨w2,e2,later2⟩
    simp only [uncurry_apply_pair] at w2 e2 later2 ⊢
    refine WP.spec_mono (ih (done ++ [k]) j {p1 with first := d1} m2 c1 rest' list ⟨cells.count,cells.stored⟩ same
      (fun k mem => low k (List.mem_cons_of_mem _ mem)) (fun k mem => ready k (List.mem_cons_of_mem _ mem)) e2 w2
      (by simp only [List.length_append,List.length_singleton]; omega)) ?_
    rintro ⟨q,h,u,d⟩ ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,by simpa using d,(later1.trans later2).trans e⟩

/-- **The members of a group.** The second look at their callees changes neither the program nor the tables. Each
lifted parameter of a member becomes at most one vertex, and the vertices are paid for. -/
theorem source_members_added (fit : Fit g y) (shelf : Shelf g M N) (few : g.patterns.val.length < Usize.max)
    (bodies : g.bodies.val.length < Usize.max) (list : Listing g N H S p.lists n) (cells : Celled g y p)
    (ks : Slice signature.Key) (low : ∀ k ∈ ks.val, k.val < y.equations.val.length)
    (ready : ∀ k ∈ ks.val, Ready t g y p.classes (Has p.lists.views) k) (e : Surveyed g m p.first) (w : Woven g m ns [] c) :
    katlang_kernel.signature.replay.Replay.seal_loop0 ⟨ks,0⟩ p g t y m c ⦃ q h u d => h = g ∧ q = {p with first := q.first} ∧
      Surveyed g u q.first ∧ Woven g u ns ks.val d ∧ Later m u ⦄ :=
  members_loop fit shelf few bodies ks.val [] ⟨ks,0⟩ p m c (rest_start ks) list cells rfl low ready e w (by simp)

end RustM4.Configured.SourceRooting
