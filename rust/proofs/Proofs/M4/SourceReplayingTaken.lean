import Proofs.M4.SourceReplayingPrepare
import Proofs.M4.SourceSelectingStarting
import Proofs.M4.SourceSelectingTurns

/-! The state right after the choice, and what the preparation of a rewrite needs of it. The choice
may have ended, refused the program or stopped at a limit. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceSelecting
open SourceSealing
open SourceScheduledRewriting (Titled)

variable {g h k : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop}
  {W D : graph.Instance → Nat} {T L M N H P E B K n a b : Nat} {ns : List Nat} {c d e : signature.Selection}
  {m u v : budget.Meter} {own : List graph.Instance}
  {Q : graph.Graph → budget.Meter → signature.origins.Directory → alloc.vec.Vec signature.origins.Cycle → Prop}

/-- A selection whose units were tried. `L` bounds the own lists of the equations, `M` and `N` the
stored lists, `a` the gates and `b` the reads. -/
structure Taken (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map) (R : graph.Node → Prop)
    (W D : graph.Instance → Nat) (T L M N a b : Nat) (c : signature.Selection) : Prop where
  world : World g s f t R
  titled : Titled t g
  planted : Planted g s t R W
  furnished : Furnished g s t R D T
  steps : T + 1 < Usize.max
  first : ∀ i, s.order.val[0]? = some i → i.val < g.bodies.val.length
  listed : ∀ i ∈ s.order.val, i.val < s.levels.val.length
  good : Good g c
  sole : Inferring g c.system
  filed : Filed g t R W c.system
  shelf : Shelf g M N
  filled : 0 < g.patterns.val.length
  units : (c.system.units.val.flatMap fun v => v.val).Nodup
  inside : ∀ v ∈ c.system.units.val, ∀ k ∈ v.val, k.val < c.system.equations.val.length
  once : c.system.order.val.Nodup
  order : ∀ i ∈ c.system.order.val, i.val < g.bodies.val.length ∧ i ∈ s.order.val
  room : Room c a b
  registered : Registered g c.system
  flat : ∀ e ∈ c.system.equations.val, ∃ v, g.patterns.val[e.own.val]? = some v ∧ Bare v.val ∧ v.val.length ≤ L
  answers : c.answers.val.length = c.system.equations.val.length
  plans : ∀ x ∈ c.plans.val, Planned g x
  neat : ∀ x ∈ c.system.uses.val, Neat g x
  refusals : c.refusals.val.length ≤ 2 * c.system.equations.val.length ∧ ∀ x ∈ c.refusals.val,
    (∀ k ∈ x.equations.val ++ x.links.val, k.val < c.system.equations.val.length) ∧
      x.equations.val.length ≤ c.system.equations.val.length

/-- The own list of an inferred body holds only names. -/
def Naming (g : graph.Graph) : Prop := ∀ x ∈ g.bodies.val, x.kind = .Inferred →
  ∃ v, g.patterns.val[x.parameters.val]? = some v ∧ ∀ p ∈ v.val, ∃ b, p.kind = .Bind b

theorem naming_adds (x : Naming g) (a : Adds g h) : Naming h := by
  intro y mem kind
  obtain ⟨v,read,all⟩ := x y (by rw [a.program] at mem; exact mem) kind
  exact ⟨v,a.kept read,all⟩

theorem bound_bare {ps : List graph.Pattern} (x : ∀ p ∈ ps, ∃ b, p.kind = .Bind b) : Bare ps := fun p mem => by
  obtain ⟨b,eq⟩ := x p mem
  simp [Patterns.child,eq]

theorem registered_adds {y : signature.System} (x : Registered g y) (a : Adds g h) : Registered h y :=
  ⟨x.alone,fun e mem => by rw [a.program]; exact x.own e mem⟩

/-- Registration reads only the owners and the own lists. -/
theorem registered_same {y z : signature.System} (x : Registered g y)
    (same : z.equations.val.map (fun e => (e.owner,e.own,e.link)) = y.equations.val.map fun e => (e.owner,e.own,e.link)) :
    Registered g z := by
  constructor
  · have := x.alone
    have one : z.equations.val.map (fun e => e.owner) = (z.equations.val.map fun e => (e.owner,e.own,e.link)).map (·.1) := by
      rw [List.map_map]; rfl
    have two : y.equations.val.map (fun e => e.owner) = (y.equations.val.map fun e => (e.owner,e.own,e.link)).map (·.1) := by
      rw [List.map_map]; rfl
    rw [one,same,←two]
    exact this
  · intro e mem
    have : (e.owner,e.own,e.link) ∈ y.equations.val.map fun e => (e.owner,e.own,e.link) := by
      rw [←same]; exact List.mem_map_of_mem mem
    obtain ⟨o,hit,eq⟩ := List.mem_map.mp this
    obtain ⟨b,read,kind,list⟩ := x.own o hit
    simp only [Prod.mk.injEq] at eq
    exact ⟨b,by rw [←eq.1]; exact read,kind,by rw [←eq.2.1]; exact list⟩

/-- **The state after the choice.** -/
theorem taken_of (begun : Begun h s f t R W D T M N P a b own c m) (picked : Picked h t R W M N P a b own c m d k u)
    (listed : ∀ i ∈ s.order.val, i.val < s.levels.val.length) (titled : Titled t h) (names : Naming h) (short : Shelf h L N) (filled : 0 < h.patterns.val.length)
    (registered : Registered h c.system) (plans : ∀ x ∈ c.plans.val, Planned h x) (neat : ∀ x ∈ d.system.uses.val, Neat k x) :
    Taken k s f t R W D T L M N (a + 4 * (own.map W).sum) (b + 4 * (own.map W).sum) d := by
  have adds := picked.adds
  obtain ⟨frame,same⟩ := picked.chose
  have units : d.system.units = c.system.units := by rw [frame]
  have order : d.system.order = c.system.order := by rw [frame]
  have signatures : d.system.signatures = c.system.signatures := by rw [frame]
  have old : d.plans = c.plans := by rw [frame]
  have count : d.system.equations.val.length = c.system.equations.val.length := by
    have := congrArg List.length same
    simpa using this
  have bodies : k.bodies = h.bodies := by rw [adds.program]
  have known := registered_same (registered_adds registered adds) same
  refine ⟨begun.world.adds adds,titled_more titled adds,planted_adds adds begun.planted,furnished_adds adds begun.furnished,
    begun.steps,by rw [bodies]; exact begun.first,listed,picked.good,?_,picked.filed,picked.shelf,lt_of_lt_of_le filled adds.count,?_,?_,
    by rw [order]; exact begun.once,by rw [order,bodies]; exact begun.order,picked.room,known,?_,?_,?_,neat,picked.refusals⟩
  · intro i ⟨j,key⟩
    rw [signatures] at key
    exact inferring_adds adds begun.sole i ⟨j,key⟩
  · rw [units]
    have eq : (c.system.units.val.flatMap fun v => v.val.map fun k => k.val) =
        (c.system.units.val.flatMap fun v => v.val).map UScalar.val := by rw [List.map_flatMap]
    have := begun.units.once
    rw [eq] at this
    exact List.Nodup.of_map _ this
  · rw [units,count]
    exact fun v mem j hit => owned_low begun.units.owned j (List.mem_flatMap.mpr ⟨v,mem,hit⟩)
  · intro e mem
    obtain ⟨x,read,kind,list⟩ := known.own e mem
    obtain ⟨v,here,all⟩ := names x (by rw [bodies] at read; exact List.mem_of_getElem? read) kind
    obtain ⟨xs,walk,few⟩ := short.finite v (List.mem_of_getElem? here)
    have bare := bound_bare all
    rw [bare.walk walk] at few
    exact ⟨v,by rw [list]; exact adds.kept here,bare,few⟩
  · rw [picked.answers,begun.answers,count]
  · rw [old]
    exact fun x mem => plan_adds (plans x mem) adds

/-- The numbers of a replay from this state. -/
theorem Taken.scale (x : Taken g s f t R W D T L M N a b c) (home : Worded g K N ns) (less : M ≤ B)
    (walk : L + 2 * H + N + (4 * (P + g.bodies.val.length) + 10) ≤ K) (wide : 4 * K + 4 ≤ Usize.max)
    (table : E < Usize.max) (reads : 4 * b + 1 ≤ Usize.max) (few : 2 * c.system.equations.val.length ≤ Usize.max)
    (brief : H + N + P ≤ B) : Scale g c.system L K N H P E B := by
  have room := x.room.reads
  refine ⟨x.flat,walk,wide,table,by omega,few,x.filled,home.shelf,fun l low v xs read expansion => ?_,brief⟩
  obtain ⟨ys,walk',small⟩ := x.shelf.finite v (List.mem_of_getElem? read)
  rw [Patterns.Expansion.unique expansion walk']
  omega

/-- **What the preparation needs of this state.** -/
theorem Taken.poised (x : Taken g s f t R W D T L M N a b c) (scale : Scale g c.system L K N H P E B)
    (home : Worded g K N ns) (reads : b ≤ Usize.max) (gates : a + 536870912 ≤ Usize.max)
    (forms : Tabled c.forms (Headed g N H) n)
    (lists : g.patterns.val.length ≤ 4 * (P + g.bodies.val.length) + 10)
    (cap : m.failure = none → g.patterns.val.length + (m.max_storage.val - m.storage.val) +
      c.system.equations.val.length ≤ P)
    (entries : n + 7 * (m.max_work.val - m.work.val) ≤ E) (limit : m.max_storage.val ≤ H)
    (seals : ∀ cs, Sealing g t c.system cs K N H P E B ns Q)
    (start : signature.origins.Directory.new ⦃ i => Q g m i c.cycles ⦄) :
    Poised g s f t R W D T L K N H P E B n a b ns Q c m := by
  exact ⟨x.world,x.titled,x.planted,x.furnished,x.steps,x.first,x.listed,x.good,x.sole,x.filed,scale,home,x.units,x.inside,x.once,
    fun i mem => (x.order i mem).1,x.room,gates,reads,x.registered.alone,x.answers,forms,x.plans,x.neat,lists,cap,entries,
    limit,seals,start⟩

/-- The same words serve all stored lists, and the walks of a shelf stay under a larger bound. -/
theorem Taken.worded (x : Taken g s f t R W D T L M N a b c) (less : M ≤ K) : ∃ ns, Worded g K N ns := by
  obtain ⟨ns,count,low,all⟩ := x.shelf.names
  exact ⟨ns,⟨fun v mem => by
    obtain ⟨xs,walk,few⟩ := x.shelf.finite v mem
    exact ⟨xs,walk,few.trans less⟩,x.shelf.names⟩,count,low,all⟩

end RustM4.Configured.SourceReplaying
