import Proofs.M4.SourceReplayingTaken
import Proofs.M4.PlannedKernel
import Proofs.M4.SourceReplayingGroup

/-! The first operation of a selection returns for every meter. The numbers hold on a machine with
32 bits too, and they also leave room for the recovery of an interrupted selection. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing SourceSelecting
open SourceSealing
open SourceScheduledRewriting (Titled)

variable {g h k : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop}
  {W D : graph.Instance → Nat} {T : Nat} {c d e : signature.Selection} {m u v : budget.Meter}

/-- The groups of a replay can be sealed. This has no proof yet. -/
def Grouping : Prop := ∀ (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map) (R : graph.Node → Prop)
  (y : signature.System) (L M N H P E B : Nat) (ns : List Nat), World g s f t R → Titled t g → Fit g y →
  Scale g y L M N H P E B → Worded g M N ns → ∃ Q : graph.Graph → budget.Meter → signature.origins.Directory →
    alloc.vec.Vec signature.origins.Cycle → Prop, (∀ cs, Sealing g t y cs M N H P E B ns Q) ∧
      ∀ (m : budget.Meter) (v : alloc.vec.Vec signature.origins.Cycle), v.val = [] →
        7 * (m.max_work.val - m.work.val) ≤ E → signature.origins.Directory.new ⦃ i => Q g m i v ⦄

/-- The detected program and the meter before the first operation. -/
structure Awaited (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map) (R : graph.Node → Prop)
    (W D : graph.Instance → Nat) (T : Nat) (m : budget.Meter) : Prop where
  world : World g s f t R
  titled : Titled t g
  planted : Planted g s t R W
  furnished : Furnished g s t R D T
  steps : T + 1 < Usize.max
  bodies : Firm g
  tree : Branching s
  arms : Counted g
  names : Naming g
  shelf : Shelf g 134217728 150994944
  filled : 0 < g.patterns.val.length
  few : g.patterns.val.length ≤ 33554432
  size : g.bodies.val.length ≤ 33554432
  entered : s.order.val.length ≤ 2097152
  regions : s.regions.val.length + 1 ≤ Usize.max
  limit : m.max_storage.val ≤ 16777216
  work : 7 * m.max_work.val < Usize.max

/-- A selection after the choice of the first operation, before any replay. -/
structure Waiting (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map) (R : graph.Node → Prop)
    (W D : graph.Instance → Nat) (T : Nat) (c : signature.Selection) : Prop where
  taken : Taken g s f t R W D T 134217728 402653184 150994944 536870912 536870912 c
  few : g.patterns.val.length ≤ 104857602
  size : g.bodies.val.length ≤ 33554432
  count : c.system.equations.val.length ≤ 2097152
  forms : Aligned c.forms ∧ c.forms.entries.val = []
  cycles : c.cycles.val = []
  plans : ∀ x ∈ c.plans.val, ∃ e ∈ c.system.equations.val, x.parameters = e.own
  bundles : Filled c.bundles (fun _ _ => True) 0
  idle : c.finished = false

/-- The facts that later stages read of a selection. -/
structure Lasting (g : graph.Graph) (s : scope.Scopes) (t : overlay.Map) (R : graph.Node → Prop)
    (W : graph.Instance → Nat) (c : signature.Selection) : Prop where
  good : Good g c
  filed : Filed g t R W c.system
  sole : Inferring g c.system
  once : c.system.order.val.Nodup
  order : ∀ i ∈ c.system.order.val, i.val < g.bodies.val.length ∧ i ∈ s.order.val
  count : c.system.equations.val.length ≤ 2097152
  room : Room c 1073741824 536870912
  registered : Registered g c.system
  answers : c.answers.val.length = c.system.equations.val.length
  plans : ∀ x ∈ c.plans.val, Planned g x
  neat : ∀ x ∈ c.system.uses.val, Neat g x
  refusals : c.refusals.val.length ≤ 2 * c.system.equations.val.length ∧ ∀ x ∈ c.refusals.val,
    (∀ k ∈ x.equations.val ++ x.links.val, k.val < c.system.equations.val.length) ∧
      x.equations.val.length ≤ c.system.equations.val.length
  brief : ∀ x, some x ∈ c.answers.val → Brief g 402653184 x.patterns
  short : ∀ x ∈ c.plans.val, Brief g 402653184 x.parameters
  external : ∀ ps, .Known (.External ps) ∈ c.system.signatures.val → Brief g 402653184 ps
  asked : ∀ x ∈ c.system.uses.val, ∀ q, x.demand = some q → Brief g 402653184 q.patterns
  forms : Aligned c.forms
  bundles : ∃ n, Filled c.bundles (fun _ _ => True) n

/-- What the first operation leaves. A finished one never stopped at a clause that waits, and a
stopped one never reached the replay. -/
structure Operated (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts) (t : overlay.Map) (R : graph.Node → Prop)
    (W D : graph.Instance → Nat) (T : Nat) (m : budget.Meter) (h : graph.Graph) (d : signature.Selection)
    (u : budget.Meter) : Prop where
  adds : Adds g h
  later : Later m u
  home : ∃ ns, Worded h 1073741822 150994944 ns
  most : h.patterns.val.length ≤ 671088650
  few : u.failure = none → h.patterns.val.length ≤ 134217728
  finished : d.finished = true → m.failure = none ∧ u.failure = none ∧ d.interrupted = none ∧ Lasting h s t R W d
  stopped : d.interrupted ≠ none → m.failure = none ∧ u.failure ≠ none ∧ d.finished = false ∧ Waiting h s f t R W D T d

theorem reopened_fields (run : signature.Selection.reopen c g = .ok d) :
    d.forms = c.forms ∧ d.cycles = c.cycles ∧ Filled d.bundles (fun _ _ => True) 0 ∧ d.finished = false ∧
      d.interrupted = none := by
  unfold signature.Selection.reopen at run
  obtain ⟨y,_,run⟩ := returned run
  obtain ⟨x,table,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨x',again,full⟩ := finishes (Filled.fresh Bool fun _ _ => True)
  cases Result.ok_injective (table.symm.trans again)
  exact ⟨rfl,rfl,full,rfl,rfl⟩

/-- The tables of an empty selection. -/
theorem empty_fields (run : signature.Selection.empty = .ok c) : Aligned c.forms ∧ c.forms.entries.val = [] ∧
    c.cycles.val = [] ∧ c.plans.val = [] ∧ c.system.equations.val = [] ∧ c.system.uses.val = [] := by
  obtain ⟨v,start,table,none',_⟩ := Ownership.empty signature.lists.Form
  simp only [scope.Index.new,catalog.Catalog.new,bind_ok] at start
  cases Result.ok_injective start
  simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,catalog.Catalog.new,
    bind_ok] at run
  cases Result.ok_injective run
  exact ⟨table,none',by simp,by simp,by simp,by simp⟩

theorem shelf_brief {M N B : Nat} (q : Shelf g M N) (less : M ≤ B) (l : graph.Patterns) : Brief g B l := by
  intro v xs read expansion
  obtain ⟨ys,walk,few⟩ := q.finite v (List.mem_of_getElem? read)
  rw [Patterns.Expansion.unique expansion walk]
  omega

theorem Taken.wider {T L M N a b a' b' : Nat} (x : Taken g s f t R W D T L M N a b c) (one : a ≤ a') (two : b ≤ b') :
    Taken g s f t R W D T L M N a' b' c :=
  ⟨x.world,x.titled,x.planted,x.furnished,x.steps,x.first,x.good,x.sole,x.filed,x.shelf,x.filled,x.units,x.inside,
    x.once,x.order,⟨x.room.gates.trans one,x.room.reads.trans two⟩,x.registered,x.flat,x.answers,x.plans,x.neat,
    x.refusals⟩

/-- A selection that gets no replay. -/
theorem Waiting.lasting (x : Waiting g s f t R W D T c) : Lasting g s t R W c :=
  ⟨x.taken.good,x.taken.filed,x.taken.sole,x.taken.once,x.taken.order,x.count,
    ⟨x.taken.room.gates.trans (by omega),x.taken.room.reads⟩,x.taken.registered,x.taken.answers,x.taken.plans,
    x.taken.neat,x.taken.refusals,(fun y _ => shelf_brief x.taken.shelf le_rfl y.patterns),
    (fun y _ => shelf_brief x.taken.shelf le_rfl y.parameters),(fun ps _ => shelf_brief x.taken.shelf le_rfl ps),
    (fun _ _ q _ => shelf_brief x.taken.shelf le_rfl q.patterns),x.forms.1,⟨0,x.bundles⟩⟩

/-- A selection that the replay completed. -/
theorem Rendered.lasting {T M N H P E a b : Nat} {ns : List Nat} (x : Waiting g s f t R W D T c)
    (r : Rendered g t R W T M N H P E 402653184 a b ns c m h d u) (clean : u.failure = none) (gates : a ≤ 536870912)
    (reads : b ≤ 536870912) : Lasting h s t R W d := by
  have signatures : d.system.signatures = c.system.signatures := by rw [r.frame]
  have order : d.system.order = c.system.order := by rw [r.frame]
  have refusals : d.refusals = c.refusals := by rw [r.frame]
  have bodies : h.bodies = g.bodies := by rw [r.adds.program]
  have count : d.system.equations.val.length = c.system.equations.val.length := by
    have := congrArg List.length r.kept
    simpa using this
  have tabled := r.forms clean
  obtain ⟨n,_,table⟩ := tabled
  have external : ∀ ps, .Known (.External ps) ∈ c.system.signatures.val → Brief h 402653184 ps := fun ps known =>
    (shelf_brief x.taken.shelf le_rfl ps).adds (x.taken.good.system.known _ known) x.taken.shelf r.adds
  refine ⟨r.good,r.filed,?_,by rw [order]; exact x.taken.once,by rw [order,bodies]; exact x.taken.order,
    by rw [count]; exact x.count,⟨r.room.gates.trans (by omega),r.room.reads.trans reads⟩,registered_same (registered_adds x.taken.registered r.adds) r.kept,
    by rw [r.count,count]; exact x.taken.answers,r.plans,r.neat,by rw [refusals,count]; exact x.taken.refusals,
    r.brief clean,?_,by rw [signatures]; exact external,?_,table.table,?_⟩
  · intro i ⟨j,key⟩
    rw [signatures] at key
    exact inferring_adds r.adds x.taken.sole i ⟨j,key⟩
  · have flat : ∀ e ∈ c.system.equations.val, Brief h 402653184 e.own := by
      intro e hit
      obtain ⟨v,read,bare,few⟩ := x.taken.flat e hit
      intro w xs here expansion
      cases Option.some.inj ((r.adds.kept read).symm.trans here)
      rw [bare.walk expansion]
      omega
    intro y mem
    rcases r.drawn y mem with old | ⟨e,hit,_,way⟩
    · obtain ⟨e,hit,eq⟩ := x.plans y old
      rw [eq]
      exact flat e hit
    · rcases way with eq | ⟨z,stored,eq⟩
      · rw [eq]
        exact flat e hit
      · rw [eq]
        exact r.brief clean z stored
  · intro y mem q ask
    rcases r.asked y mem q ask with ⟨z,old,same⟩ | known | ⟨z,stored,eq⟩
    · exact (shelf_brief x.taken.shelf le_rfl q.patterns).adds ((x.taken.neat z old).2 q same).2.2 x.taken.shelf r.adds
    · exact external _ known
    · rw [eq]
      exact r.brief clean z stored
  · rcases r.bundles with same | full
    · exact ⟨0,by rw [same]; exact x.bundles⟩
    · exact ⟨_,full⟩

/-- **The operation up to its choice.** -/
theorem waiting_runs (beginning : Beginning) (keeping : Keeping) (x : Awaited g s f t R W D T m)
    (start : signature.Selection.empty = .ok c) (clean : m.failure = none) {c1 : signature.Selection} {y : signature.System}
    (one : signature.Selection.reopen c g = .ok c1)
    (two : signature.equations.System.analyze c1.system g s f m = .ok (y,h,u))
    (three : signature.Selection.prepare {c1 with system := y} = .ok d) (paid : u.failure = none) :
    signature.select.Selection.select d h s f t u ⦃ e k v => Adds g k ∧ Later m v ∧ Waiting k s f t R W D T e ∧
      (v.failure = none → k.patterns.val.length + (v.max_storage.val - v.storage.val) ≤ 52428800) ∧
      (e.interrupted ≠ none → v.failure ≠ none) ⦄ := by
  have big := RustM3.spaceForSource
  obtain ⟨table,blank,cycles,plans,equations,uses⟩ := empty_fields start
  have rest : Rested g t R W c 0 0 := source_selection_rested start
  have run : starting c g s f m = .ok (d,h,u) := by
    unfold starting
    rw [one,bind_ok,two,bind_ok]
    simp only [uncurry_apply_pair]
    rw [three,bind_ok]
  have total := x.planted.total
  have conflicts : c.system.conflicts.val = [] := by
    simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,catalog.Catalog.new,
      bind_ok] at start
    cases Result.ok_injective start
    simp
  have few := x.few
  have entered := x.entered
  have limit := x.limit
  obtain ⟨⟨d',h',u'⟩,run',adds,later,good,_⟩ := finishes (source_selection_begins (M := 402653184) (P := 52428800)
    x.world x.planted x.furnished x.steps x.bodies x.tree rest (by omega)
    (fun own alone _ => by have := total own alone; omega) (by rw [conflicts]; simp) (by rw [equations]; simp; omega)
    x.regions x.shelf (by omega) (by omega) (by omega) clean (by omega) x.arms)
  cases Result.ok_injective (run'.symm.trans run)
  obtain ⟨own,begun⟩ := good paid
  obtain ⟨⟨e,k,v⟩,choose,picked⟩ := finishes (source_selected begun)
  change Picked h t R W 402653184 150994944 52428800 0 0 own d u e k v at picked
  have sum := total own begun.units.alone
  obtain ⟨neat,planned,registered⟩ := beginning g h s f c c1 d y m u one two three
    (fun q mem => by rw [uses] at mem; simp at mem) (fun q mem => by rw [plans] at mem; simp at mem)
    ⟨by rw [equations]; simp,fun q mem => by rw [equations] at mem; simp at mem⟩ begun.once
    (fun i _ q mem => by rw [equations] at mem; simp at mem) begun.good
  have neat' := keeping h k s f t d e u v choose neat
  obtain ⟨c2,again,opened⟩ := finishes (reopen_runs rest x.bodies)
  cases Result.ok_injective (again.symm.trans one)
  obtain ⟨⟨y',h',u'⟩,again',_,opening,_⟩ := finishes (analyze_runs x.world x.bodies x.arms opened.fit opened.sole x.shelf
    x.tree opened.units x.regions (by rw [opened.equations,equations]; simp) (by omega)
    (by rw [opened.conflicts,conflicts]; simp) m)
  cases Result.ok_injective (again'.symm.trans two)
  have opening := opening paid
  have answers : c1.answers.val = [] := by
    rw [opened.answers]
    have := rest.answers
    rw [equations] at this
    exact List.length_eq_zero_iff.mp (by simpa using this)
  have early : y.earlier.val = 0 := by
    rw [opening.still.2,opened.earlier,equations]; rfl
  obtain ⟨d',again'',frame,_,listed⟩ := finishes (SourceSelecting.prepare_runs {c1 with system := y}
    (by change c1.answers.val.length ≤ _; rw [answers]; simp) (by change y.earlier.val ≤ _; rw [early]; simp))
  cases Result.ok_injective (again''.symm.trans three)
  change ∀ q ∈ d.plans.val, q ∈ c1.plans.val ∨ ∃ e ∈ y.equations.val, q.own = e.own ∧ q.parameters = e.own at listed
  obtain ⟨forms1,cycles1,bundles1,idle1,_⟩ := reopened_fields one
  have system : d.system = y := by rw [frame]
  have forms : d.forms = c.forms := by rw [frame]; exact forms1
  have cycle : d.cycles = c.cycles := by rw [frame]; exact cycles1
  have bundles : d.bundles = c1.bundles := by rw [frame]
  have idle : d.finished = c1.finished := by rw [frame]
  have small : d.system.equations.val.length ≤ 2097152 := by
    obtain ⟨es,made,sub,_⟩ := opening.made
    have less := sub.length_le
    have most := order_few opening.once opening.order
    rw [system,made,opened.equations,equations]
    rw [List.length_map] at less
    simp
    omega
  have taken := taken_of begun picked (titled_more x.titled adds) (naming_adds x.names adds) opening.shelf
    (lt_of_lt_of_le x.filled adds.count) registered planned neat'
  have room := picked.cap
  obtain ⟨frame',same⟩ := picked.chose
  have count : e.system.equations.val.length = d.system.equations.val.length := by
    have := congrArg List.length same
    simpa using this
  have bodies : k.bodies = g.bodies := by rw [(adds.trans picked.adds).program]
  have plans' : e.plans = d.plans := by rw [frame']
  have forms' : e.forms = d.forms := by rw [frame']
  have cycles' : e.cycles = d.cycles := by rw [frame']
  have bundles' : e.bundles = d.bundles := by rw [frame']
  have idle' : e.finished = d.finished := by rw [frame']
  refine returns choose ⟨adds.trans picked.adds,later.trans picked.later,
    ⟨taken.wider (by omega) (by omega),room.2.trans (by omega),by rw [bodies]; exact x.size,by omega,?_,?_,?_,?_,?_⟩,room.1,
    picked.stopped⟩
  · rw [forms',forms]
    exact ⟨table,blank⟩
  · rw [cycles',cycle]
    exact cycles
  · rw [plans']
    intro q mem
    have : ∃ e ∈ d.system.equations.val, q.parameters = e.own := by
      rcases listed q mem with old | ⟨e,hit,_,eq⟩
      · rw [opened.plans,plans] at old
        simp at old
      · exact ⟨e,by rw [system]; exact hit,eq⟩
    obtain ⟨o,hit,eq⟩ := this
    have : (o.owner,o.own,o.link) ∈ e.system.equations.val.map fun e => (e.owner,e.own,e.link) := by
      rw [same]; exact List.mem_map_of_mem hit
    obtain ⟨z,there,eq'⟩ := List.mem_map.mp this
    simp only [Prod.mk.injEq] at eq'
    exact ⟨z,there,by rw [eq,eq'.2.1]⟩
  · rw [bundles',bundles]
    exact bundles1
  · rw [idle',idle]
    exact idle1

/-- **A replay can start from this state** with every meter that has the limits of the program, the one
of the operation or a fresh one. -/
theorem Waiting.poised (grouping : Grouping) (x : Waiting g s f t R W D T c) (m : budget.Meter)
    (limit : m.max_storage.val ≤ 16777216) (work : 7 * m.max_work.val < Usize.max) :
    ∃ ns Q, Poised g s f t R W D T 134217728 1073741822 150994944 16777216 134217728
      (7 * m.max_work.val) 402653184 0 536870912 536870912 ns Q c m := by
  have big := RustM3.spaceForSource
  have few := x.few
  have size := x.size
  have count := x.count
  obtain ⟨ns,home⟩ := x.taken.worded (K := 1073741822) (by omega)
  have scale := x.taken.scale (H := 16777216) (P := 134217728) (B := 402653184) (E := 7 * m.max_work.val) home
    (by omega) (by omega) (by omega) work (by omega) (by omega) (by omega)
  obtain ⟨Q,seals,start⟩ := grouping g s f t R c.system _ _ _ _ _ _ _ ns x.taken.world x.taken.titled x.taken.good.system
    scale home
  refine ⟨ns,Q,x.taken.poised scale home (by omega) (by omega) ?_ (by omega) (fun _ => by omega) (by omega) limit seals
    (start m c.cycles x.cycles (by omega))⟩
  refine ⟨x.forms.1,by rw [x.forms.2]; simp,fun a y hit => ?_⟩
  have := SourceScheduledRewriting.entry_mem hit
  rw [x.forms.2] at this
  simp at this

theorem Lasting.flag (x : Lasting g s t R W c) (b : Bool) : Lasting g s t R W {c with finished := b} :=
  ⟨⟨x.good.system,x.good.answers,x.good.gates⟩,x.filed,x.sole,x.once,x.order,x.count,⟨x.room.gates,x.room.reads⟩,x.registered,
    x.answers,x.plans,x.neat,x.refusals,x.brief,x.short,x.external,x.asked,x.forms,x.bundles⟩

/-- **The first operation returns for every meter.** -/
theorem source_operation_runs (conclude : Concluding) (demand : Demanding) (beginning : Beginning) (keeping : Keeping)
    (grouping : Grouping) (x : Awaited g s f t R W D T m) (start : signature.Selection.empty = .ok c) :
    planned.signature.complete g s f t c m ⦃ h d u => Operated g s f t R W D T m h d u ⦄ := by
  have big := RustM3.spaceForSource
  have first := x.few
  have size := x.size
  have entered := x.entered
  have limit := x.limit
  have total := x.planted.total
  have rest : Rested g t R W c 0 0 := source_selection_rested start
  obtain ⟨_,_,_,_,equations,_⟩ := empty_fields start
  have conflicts : c.system.conflicts.val = [] := by
    simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,catalog.Catalog.new,
      bind_ok] at start
    cases Result.ok_injective start
    simp
  have home : ∃ ns, Worded g 1073741822 150994944 ns := by
    obtain ⟨ns,count,low,all⟩ := x.shelf.names
    exact ⟨ns,⟨fun v mem => by
      obtain ⟨xs,walk,few⟩ := x.shelf.finite v mem
      exact ⟨xs,walk,few.trans (by omega)⟩,x.shelf.names⟩,count,low,all⟩
  obtain ⟨c1,one,opened⟩ := finishes (reopen_runs rest x.bodies)
  obtain ⟨_,_,_,idle1,free1⟩ := reopened_fields one
  unfold planned.signature.complete
  rw [one,bind_ok]
  have still : Operated g s f t R W D T m g c1 m := ⟨.refl g,.refl m,home,by omega,(fun _ => by omega),
    (fun yes => by rw [idle1] at yes; cases yes),fun no => absurd free1 no⟩
  cases settled : f.settled with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    exact returns rfl still
  | true =>
    simp only [ite_true]
    by_cases clean : m.failure = none
    · have go : core.option.Option.is_some m.failure = false := by rw [clean]; rfl
      simp only [go,Bool.false_eq_true,ite_false]
      obtain ⟨⟨d,h,u⟩,run,adds,later,_,bad⟩ := finishes (source_selection_begins (M := 402653184) (P := 52428800)
        x.world x.planted x.furnished x.steps x.bodies x.tree rest (by omega)
        (fun own alone _ => by have := total own alone; omega) (by rw [conflicts]; simp) (by rw [equations]; simp; omega)
        x.regions x.shelf (by omega) (by omega) (by omega) clean (by omega) x.arms)
      unfold starting at run
      obtain ⟨c2,again,run⟩ := returned run
      cases Result.ok_injective (again.symm.trans one)
      obtain ⟨⟨y,h1,u1⟩,two,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      obtain ⟨d1,three,run⟩ := returned run
      cases Result.ok_injective run
      rw [two,bind_ok]
      simp only [uncurry_apply_pair]
      rw [three,bind_ok]
      refine via (fun z => Operated g s f t R W D T m z.1 {z.2.1 with finished := core.option.Option.is_none z.2.2.failure}
        z.2.2) ?_ (by rintro ⟨o,e,v⟩ done; exact returns rfl done)
      by_cases paid : u.failure = none
      · rw [ite_eq_left ((clean_iff _).mpr paid)]
        obtain ⟨⟨e,k,v⟩,choose,adds2,later2,wait,room,stop⟩ := finishes (waiting_runs beginning keeping x start clean
          one two three paid)
        rw [choose,bind_ok]
        simp only [uncurry_apply_pair]
        refine WP.spec_bind (refused_runs e 0#usize) ?_
        intro b _
        have rested : ∃ ns, Worded k 1073741822 150994944 ns := wait.taken.worded (by omega)
        have small := wait.few
        have plain : Operated g s f t R W D T m k {e with finished := core.option.Option.is_none v.failure} v := by
          refine ⟨adds2,later2,rested,by omega,fun clear => by have := room clear; omega,fun yes => ?_,fun no => ?_⟩
          · have clear := (clean_iff _).mp yes
            refine ⟨clean,clear,?_,wait.lasting.flag _⟩
            by_contra some
            exact stop some clear
          · have bad := stop no
            have flag : core.option.Option.is_none v.failure = false := by
              cases failed : v.failure with
              | none => exact absurd failed bad
              | some _ => rfl
            have same : {e with finished := core.option.Option.is_none v.failure} = e := by
              rw [flag,←wait.idle]
            rw [same]
            exact ⟨clean,bad,wait.idle,wait⟩
        cases b with
        | true =>
          simp only [ite_true]
          exact returns rfl plain
        | false =>
          simp only [Bool.false_eq_true,ite_false]
          by_cases clear : v.failure = none
          · rw [ite_eq_left ((clean_iff _).mpr clear)]
            obtain ⟨ns,Q,ready⟩ := wait.poised grouping v (by rw [later2.max_storage]; exact limit)
              (by rw [later2.max_work]; exact x.work)
            refine WP.spec_mono (prepare_runs conclude demand ready) ?_
            rintro ⟨o,e2,w⟩ r
            change Rendered k t R W _ _ _ _ _ _ _ _ _ ns e v o e2 w at r
            change Operated g s f t R W D T m o {e2 with finished := core.option.Option.is_none w.failure} w
            have most := r.most
            have bodies := wait.size
            have whole : e2.interrupted = none := by
              rw [r.frame]
              by_contra some
              exact stop some clear
            refine ⟨adds2.trans r.adds,later2.trans r.later,⟨ns,r.home⟩,by omega,
              (fun clear' => by have := r.few clear'; omega),fun yes => ?_,fun no => absurd whole no⟩
            have clear' := (clean_iff _).mp yes
            exact ⟨clean,clear',whole,(r.lasting wait clear' le_rfl le_rfl).flag _⟩
          · rw [ite_eq_right fun yes => clear ((clean_iff _).mp yes)]
            exact returns rfl plain
      · rw [ite_eq_right fun yes => paid ((clean_iff _).mp yes)]
        have same := bad paid
        subst same
        have whole : d.interrupted = none := by
          obtain ⟨⟨y',h',u'⟩,again1,_,_,kept⟩ := finishes (analyze_runs x.world x.bodies x.arms opened.fit opened.sole
            x.shelf x.tree opened.units x.regions (by rw [opened.equations,equations]; simp) (by omega)
            (by rw [opened.conflicts,conflicts]; simp) m)
          cases Result.ok_injective (again1.symm.trans two)
          have same := (kept paid).2
          have answers : c1.answers.val.length = 0 := by
            rw [opened.answers]
            have := rest.answers
            rw [equations] at this
            simpa using this
          have early : y.earlier.val = 0 := by rw [same,opened.earlier,equations]; rfl
          obtain ⟨d',again',frame,_⟩ := finishes (SourceSelecting.prepare_runs {c1 with system := y}
            (by change c1.answers.val.length ≤ _; omega) (by change y.earlier.val ≤ _; omega))
          cases Result.ok_injective (again'.symm.trans three)
          rw [frame]
          exact free1
        exact returns rfl ⟨.refl h,later,home,(show h.patterns.val.length ≤ 671088650 by omega),(fun yes => absurd yes paid),
          (fun yes => absurd ((clean_iff _).mp yes) paid),fun no => absurd whole no⟩
    · have stop : core.option.Option.is_some m.failure = true := by
        cases failed : m.failure with
        | none => exact absurd failed clean
        | some _ => rfl
      simp only [stop,ite_true]
      exact returns rfl still

end RustM4.Configured.SourceReplaying
