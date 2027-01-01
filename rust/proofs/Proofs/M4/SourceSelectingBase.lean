import Proofs.M4.SourceRounds
import Proofs.M4.SourceChoosingClose
import Proofs.M4.SourceChoosingOrders
import Proofs.M4.SourceChoosingZones
import Proofs.M4.SourceChoosingComposing
import Proofs.M4.SourceChoosingComparing

/-! What holds while an operation chooses its signatures, and how the facts
about the written program follow new parameter lists. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceRounds

/-- The parts of a selection that one operation may change while it chooses. -/
def Chose (c d : signature.Selection) : Prop :=
  d = {c with
    system := {c.system with uses := d.system.uses, equations := d.system.equations, rows := d.system.rows}
    gates := d.gates, answers := d.answers, refusals := d.refusals, ranges := d.ranges, rounds := d.rounds
    classifications := d.classifications, interrupted := d.interrupted} ∧
  d.system.equations.val.map (fun e => (e.owner,e.own,e.link)) =
    c.system.equations.val.map fun e => (e.owner,e.own,e.link)

/-- The units of an operation: one for the program and one for each clause that loads a module. They
name equations of the system, each once, and `own` lists the bodies of these equations. -/
structure Units (s : scope.Scopes) (y : signature.System) (own : List graph.Instance) : Prop where
  count : y.units.val.length = s.regions.val.length + 1
  once : (y.units.val.flatMap fun v => v.val.map fun k => k.val).Nodup
  owned : Owned y (y.units.val.flatMap fun v => v.val) own
  alone : own.Nodup

/-- A selection whose units can be chosen now. `W` and `D` count the places and the steps in a body,
`a` and `b` bound the gates and the reads that exist already. `M`, `N` and `P` are the bounds of
`Space`. The equations of the units have no reads yet (`fresh`): nothing else bounds the guard of a
stored read, and the choice panics at a guard that names no equation. -/
structure Begun (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map)
    (R : graph.Node → Prop) (W D : graph.Instance → Nat) (T M N P a b : Nat) (own : List graph.Instance)
    (c : signature.Selection) (m : budget.Meter) : Prop where
  world : World g s f t R
  planted : Planted g s t R W
  furnished : Furnished g s t R D T
  steps : T + 1 < Usize.max
  first : ∀ i, s.order.val[0]? = some i → i.val < g.bodies.val.length
  good : Good g c
  sole : Inferring g c.system
  filed : Filed g t R W c.system
  room : Room c a b
  gates : a + 4 * (own.map W).sum ≤ Usize.max
  reads : 4 * (b + 4 * (own.map W).sum) + 1 ≤ Usize.max
  units : Units s c.system own
  fresh : ∀ v ∈ c.system.units.val, ∀ k ∈ v.val, ∀ e, c.system.equations.val[k.val]? = some e → e.reads.val = []
  space : Space g c.system M N P
  shelf : Shelf g M N
  cap : Cap P g m
  once : c.system.order.val.Nodup
  order : ∀ i ∈ c.system.order.val, i.val < g.bodies.val.length ∧ i ∈ s.order.val
  answers : c.answers.val.length = c.system.equations.val.length
  plans : ∀ x ∈ c.plans.val, x.own.val < g.patterns.val.length ∧ x.parameters.val < g.patterns.val.length
  refusals : c.refusals.val = []
  ranges : c.ranges.val = []
  idle : c.finished = false ∧ c.interrupted = none

/-- What the choice leaves, whether it ends, refuses a unit or stops at a limit. -/
structure Picked (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) (W : graph.Instance → Nat)
    (M N P a b : Nat) (own : List graph.Instance) (c : signature.Selection) (m : budget.Meter)
    (d : signature.Selection) (h : graph.Graph) (u : budget.Meter) : Prop where
  adds : Adds g h
  later : Later m u
  shelf : Shelf h M N
  cap : Cap P h u
  good : Good h d
  filed : Filed h t R W d.system
  room : Room d (a + 4 * (own.map W).sum) (b + 4 * (own.map W).sum)
  chose : Chose c d
  answers : d.answers.val.length = c.answers.val.length
  refusals : d.refusals.val.length ≤ 2 * d.system.equations.val.length ∧ ∀ x ∈ d.refusals.val,
    (∀ k ∈ x.equations.val ++ x.links.val, k.val < d.system.equations.val.length) ∧
      x.equations.val.length ≤ d.system.equations.val.length
  stopped : d.interrupted ≠ none → u.failure ≠ none

/-- The child lists of the levels form a tree, and the order of the scopes contains the children of
its bodies. -/
structure Branching (s : scope.Scopes) : Prop where
  once : (s.levels.val.flatMap fun l => l.children.val).Nodup
  ranked : ∃ rank : graph.Instance → Nat, ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l →
    ∀ x ∈ l.children.val, rank i < rank x
  within : ∀ (i : graph.Instance) l, i ∈ s.order.val → s.levels.val[i.val]? = some l →
    ∀ x ∈ l.children.val, x ∈ s.order.val
  stored : ∀ i ∈ s.order.val, i.val < s.levels.val.length

/-- A selection between two operations. Its tables fit into the program `g`, which may have grown
since the last one. -/
structure Rested (g : graph.Graph) (t : overlay.Map) (R : graph.Node → Prop) (W : graph.Instance → Nat)
    (c : signature.Selection) (a b : Nat) : Prop where
  uses : c.system.uses.val.length ≤ g.nodes.val.length
  signatures : c.system.signatures.val.length ≤ g.bodies.val.length
  rows : c.system.rows.val.length = c.system.signatures.val.length
  known : ∀ x, .Known x ∈ c.system.signatures.val → Aimed g c.system.equations.val.length x
  callees : ∀ u ∈ c.system.uses.val, ∀ i, u.callee = some i → i.val < g.bodies.val.length
  owners : ∀ e ∈ c.system.equations.val, e.owner.val < g.bodies.val.length ∧ e.own.val < g.patterns.val.length
  reads : ∀ e ∈ c.system.equations.val, ∀ r ∈ e.reads.val, r.reference.val < g.nodes.val.length ∧
    r.identity.val < g.bodies.val.length ∧ Aimed g c.system.equations.val.length r.target
  sole : Inferring g c.system
  filed : Filed g t R W c.system
  room : Room c a b
  stored : ∀ x, some x ∈ c.answers.val → Shelved g x
  answers : c.answers.val.length ≤ c.system.equations.val.length
  plans : ∀ x ∈ c.plans.val, x.own.val < g.patterns.val.length ∧ x.parameters.val < g.patterns.val.length
  gates : Ownership.Aligned c.gates

/-- The part of `signature.complete` before the choice: the operation gets its equations. -/
def starting (c : signature.Selection) (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
    (m : budget.Meter) : Result (signature.Selection × graph.Graph × budget.Meter) := do
  let c1 ← signature.Selection.reopen c g
  let (y,h,u) ← signature.equations.System.analyze c1.system g s f m
  let d ← signature.Selection.prepare {c1 with system := y}
  ok (d,h,u)

variable {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {W D : graph.Instance → Nat} {T M N P : Nat} {c d : signature.Selection}
  {m u : budget.Meter} {y : signature.System}

/-! New parameter lists leave the written program alone. -/

theorem adds_listed (a : Adds g h) : ∃ p, h = {g with patterns := p} := ⟨_,a.program⟩

theorem tree_listed {p : alloc.vec.Vec (alloc.vec.Vec graph.Pattern)} {k : Nat} {n : graph.Node}
    (h : Tree g t R k n) : Tree {g with patterns := p} t R k n := by
  induction h with
  | intro kept read parts known _ size ih =>
    refine .intro kept read ?_ ⟨known.names,known.member,known.block⟩ ih size
    rw [←parts]
    rfl

theorem tree_adds (a : Adds g h) {k : Nat} {n : graph.Node} (q : Tree g t R k n) : Tree h t R k n := by
  obtain ⟨p,rfl⟩ := adds_listed a
  exact tree_listed q

theorem planted_adds (a : Adds g h) (q : Planted g s t R W) : Planted h s t R W := by
  refine ⟨fun i v read => ?_,q.total⟩
  obtain ⟨w,trees,sum⟩ := q.rows i v read
  exact ⟨w,fun x mem => by obtain ⟨p,at',tree⟩ := trees x mem; exact ⟨p,at',tree_adds a tree⟩,sum⟩

theorem filed_adds (a : Adds g h) (q : Filed g t R W y) : Filed h t R W y := by
  intro i v read
  obtain ⟨stored,few⟩ := q i v read
  exact ⟨fun n mem => by obtain ⟨k,tree⟩ := stored n mem; exact ⟨k,tree_adds a tree⟩,few⟩

private theorem opened_loop_listed (p : alloc.vec.Vec (alloc.vec.Vec graph.Pattern)) :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (v : alloc.vec.Vec scope.Inner), Rest it xs →
      scope.Scopes.opened_loop it s {g with patterns := p} v = scope.Scopes.opened_loop it s g v := by
  intro xs
  induction xs with
  | nil =>
    intro it v rest
    rw [scope.Scopes.opened_loop.eq_def,scope.Scopes.opened_loop.eq_def it s g,exhausted rest]
    simp only [bind_ok,uncurry_apply_pair]
  | cons x xs ih =>
    intro it v rest
    obtain ⟨it',next,rest'⟩ := more rest
    rw [scope.Scopes.opened_loop.eq_def,scope.Scopes.opened_loop.eq_def it s g,next]
    simp only [bind_ok,uncurry_apply_pair]
    have same : graph.Graph.expr {g with patterns := p} x = graph.Graph.expr g x := rfl
    rw [same]
    congr 1; funext e
    cases e.term
    case Block i =>
      dsimp only
      congr 1; funext o
      cases o with
      | none => simp only [bind_ok,uncurry_apply_pair,ih it' _ rest']
      | some q =>
        cases inside : q.in_open <;>
          simp only [inside,Bool.false_eq_true,ite_true,ite_false,bind_ok,uncurry_apply_pair,ih it' _ rest']
    all_goals exact ih it' _ rest'

private theorem named_loop_listed (p : alloc.vec.Vec (alloc.vec.Vec graph.Pattern)) :
    ∀ (xs : List graph.Member) (it : Iter graph.Member) (v : alloc.vec.Vec scope.Inner), Rest it xs →
      scope.named_loop it {g with patterns := p} v = scope.named_loop it g v := by
  intro xs
  induction xs with
  | nil =>
    intro it v rest
    rw [scope.named_loop.eq_def,scope.named_loop.eq_def it g,exhausted rest]
    simp only [bind_ok,uncurry_apply_pair]
  | cons x xs ih =>
    intro it v rest
    obtain ⟨it',next,rest'⟩ := more rest
    rw [scope.named_loop.eq_def,scope.named_loop.eq_def it g,next]
    simp only [bind_ok,uncurry_apply_pair]
    have one : graph.Graph.property {g with patterns := p} x = graph.Graph.property g x := rfl
    have two : ∀ i, graph.Graph.body {g with patterns := p} i = graph.Graph.body g i := fun _ => rfl
    rw [one]
    simp only [two]
    congr 1; funext q
    congr 1; funext a
    cases a.assignment with
    | none => simp only [bind_ok,uncurry_apply_pair,ih it' _ rest']
    | some d => cases d <;> simp only [bind_ok,uncurry_apply_pair,ih it' _ rest']

theorem furnished_adds (a : Adds g h) (q : Furnished g s t R D T) : Furnished h s t R D T := by
  obtain ⟨p,rfl⟩ := adds_listed a
  refine ⟨fun i low => ?_,q.total⟩
  obtain ⟨named,opened,v,w,one,two,inside,level,trees,sum⟩ := q.body i low
  refine ⟨named,opened,v,w,?_,?_,inside,level,
    fun x mem => by obtain ⟨p,at',tree⟩ := trees x mem; exact ⟨p,at',tree_listed tree⟩,sum⟩
  · obtain ⟨b,read⟩ : ∃ b, g.bodies.val[i.val]? = some b := ⟨_,List.getElem?_eq_getElem low⟩
    have here : graph.Graph.body g i = .ok b := (Admit.body_iff ..).mpr read
    have there : graph.Graph.body {g with patterns := p} i = .ok b := here
    rw [←one]
    unfold scope.declared scope.named
    rw [here,there]
    simp only [core.slice.Slice.iter,bind_ok]
    rw [named_loop_listed p _ _ _ (rest_start _)]
  · have here : scope.Scopes.level s i = .ok v := (SourceScheduledTables.level_iff _).mpr level
    rw [←two]
    unfold scope.Scopes.opened
    rw [here]
    simp only [core.slice.Slice.iter,bind_ok]
    rw [opened_loop_listed p _ _ _ (rest_start _)]

theorem good_adds (a : Adds g h) (q : Good g c) : Good h c :=
  ⟨q.system.adds a,fun x mem => Shelved.adds (q.answers x mem) a,q.gates⟩

theorem inferring_adds (a : Adds g h) (q : Inferring g y) : Inferring h y := by
  obtain ⟨p,rfl⟩ := adds_listed a
  exact q

theorem shelf_lists (q : Shelf g M N) : Lists g := fun v mem => by
  obtain ⟨xs,walk,_⟩ := q.finite v mem
  exact ⟨xs,walk⟩

theorem cap_later (q : Cap P g m) (l : Later m u) : Cap P g u := by
  refine ⟨fun clean => ?_,q.2⟩
  have few := q.1 (l.clean clean)
  have more := l.storage
  rw [l.max_storage]
  omega

end RustM4.Configured.SourceSelecting
