import Proofs.M4.SourceSelectingOpened

/-! The start of an operation. Its units can be chosen when the meter has paid. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop}
  {W D : graph.Instance → Nat} {y z : signature.System} {c d : signature.Selection} {m u : budget.Meter}
  {T L M N P a b : Nat}

/-- New equations without reads leave the number of reads alone. -/
private theorem reads_kept {es : List signature.Equation} (eq : z.equations.val = y.equations.val ++ es)
    (empty : ∀ e ∈ es, e.reads.val = []) : reads z = reads y := by
  have none' : ∀ es : List signature.Equation, (∀ e ∈ es, e.reads.val = []) →
      (es.map fun e => e.reads.val.length).sum = 0 := by
    intro es
    induction es with
    | nil => intro _; rfl
    | cons e es ih =>
      intro all
      simp [all e (by simp),ih fun x mem => all x (by simp [mem])]
  unfold reads
  rw [eq,List.map_append,List.sum_append,none' es empty]
  rfl

/-- A key of a new equation finds its body among the new owners. -/
private theorem home_new {es : List signature.Equation} (eq : z.equations.val = y.equations.val ++ es) {k : Key}
    (old : y.equations.val.length ≤ k.val) (low : k.val < z.equations.val.length) :
    (es.map fun e => e.owner)[k.val - y.equations.val.length]? = some (home z k) := by
  have less : k.val - y.equations.val.length < es.length := by
    rw [eq,List.length_append] at low; omega
  have read := List.getElem?_eq_getElem less
  have here : z.equations.val[k.val]? = some es[k.val - y.equations.val.length] := by
    rw [eq,List.getElem?_append_right old,read]
  rw [List.getElem?_map,read]
  simp [home,here]

/-- The units of an operation name its own equations. -/
private theorem opening_units (o : Opening g s y L N z h) :
    ∃ own, Units s z own ∧ ∀ i ∈ own, i ∈ s.order.val := by
  obtain ⟨es,eq,sub,_⟩ := o.made
  obtain ⟨once,fresh⟩ := o.keys
  have owners : (es.map fun e => e.owner).Nodup := o.once.sublist sub
  refine ⟨(named z.units).map (home z),⟨o.count,?_,homes_owned fun k mem => (fresh k mem).2,?_⟩,?_⟩
  · have same : (z.units.val.flatMap fun v => v.val.map fun k => k.val) = (named z.units).map UScalar.val := by
      unfold named
      rw [←List.flatMap_def,List.map_flatMap]
    rw [same]
    exact once.map fun a b eq => UScalar.eq_of_val_eq eq
  · refine once.map_on fun j hj k hk same => ?_
    obtain ⟨old,low⟩ := fresh j hj
    obtain ⟨old',low'⟩ := fresh k hk
    have left := home_new eq old low
    have right := home_new eq old' low'
    rw [same,←right] at left
    have less := (List.getElem?_eq_some_iff.mp right).1
    have less' : j.val - y.equations.val.length < (es.map fun e => e.owner).length := by
      rw [eq,List.length_append] at low
      rw [List.length_map]; omega
    have := (List.Nodup.getElem?_inj less' owners).mp left
    exact UScalar.eq_of_val_eq (by omega)
  · intro i mem
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
    obtain ⟨old,low⟩ := fresh k hk
    exact o.order _ (sub.subset (List.mem_of_getElem? (home_new eq old low)))

/-- **The start of an operation.** -/
theorem source_selection_begins (w : World g s f t R) (p : Planted g s t R W) (q : Furnished g s t R D T)
    (steps : T + 1 < Usize.max) (bodies : ∀ x ∈ g.bodies.val, Host.Bounds.Body g g.bodies.val.length x)
    (tree : Branching s) (rest : Rested g t R W c a b) (gates : a + 536870912 ≤ Usize.max)
    (reads : ∀ own : List graph.Instance, own.Nodup → (∀ i ∈ own, i ∈ s.order.val) →
      4 * (b + 4 * (own.map W).sum) + 1 ≤ Usize.max)
    (conflicts : c.system.conflicts.val.length + s.order.val.length ≤ Usize.max)
    (keys : 2 * (c.system.equations.val.length + s.order.val.length) ≤ Usize.max)
    (regions : s.regions.val.length + 1 ≤ Usize.max) (shelf : Shelf g L N) (big : L + N + P ≤ M)
    (walk : M < Usize.max) (few : 4 * P + 6 ≤ Usize.max) (_clean : m.failure = none)
    (cap : g.patterns.val.length + s.order.val.length + (m.max_storage.val - m.storage.val) ≤ P)
    (arms : Counted g) :
    starting c g s f m ⦃ d h u => Adds g h ∧ Later m u ∧
      (u.failure = none → ∃ own, Begun h s f t R W D T M N P a b own d u) ∧ (u.failure ≠ none → h = g) ⦄ := by
  unfold starting
  step with reopen_runs rest bodies as ⟨c1,o⟩
  step with analyze_runs w bodies arms o.fit o.sole shelf tree o.units regions (by rw [o.equations]; omega)
    (by omega) (by rw [o.conflicts]; omega) m as ⟨y,h,u,later,good,bad⟩
  have size : c1.answers.val.length ≤ c1.system.equations.val.length := by
    rw [o.answers,o.equations]; exact rest.answers
  have more : c1.system.equations.val.length ≤ y.equations.val.length ∧
      y.earlier.val ≤ y.equations.val.length := by
    have early := o.earlier
    rw [←o.equations] at early
    by_cases ok : u.failure = none
    · obtain ⟨es,eq,_⟩ := (good ok).made
      rw [(good ok).still.2,early,eq]; simp
    · rw [(bad ok).2,early]; simp
  step with prepare_runs {c1 with system := y} (size.trans more.1) more.2 as ⟨d,eq,answers,plans⟩
  change d.answers.val = c1.answers.val ++ List.replicate (y.equations.val.length - c1.answers.val.length) none
    at answers
  change ∀ x ∈ d.plans.val, x ∈ c1.plans.val ∨ ∃ e ∈ y.equations.val, x.own = e.own ∧ x.parameters = e.own at plans
  refine ⟨?_,later,fun ok => ?_,fun ok => (bad ok).1⟩
  · by_cases ok : u.failure = none
    · exact (good ok).adds
    · rw [(bad ok).1]; exact .refl g
  have begun := good ok
  have adds := begun.adds
  have same : h.bodies = g.bodies := by rw [adds.program]
  have system : d.system = y := by rw [eq]
  have gates' : d.gates = c.gates := by rw [eq]; exact o.gates
  have count := begun.adds.count
  have lists := begun.lists
  have most := order_few begun.once begun.order
  obtain ⟨es,made,sub,empty⟩ := begun.made
  have grown : y.equations.val.length ≤ c.system.equations.val.length + s.order.val.length := by
    rw [made,List.length_append,o.equations]
    have := sub.length_le
    rw [List.length_map] at this
    omega
  have total : SourceChoosing.reads y ≤ b := by
    rw [reads_kept made empty]
    unfold SourceChoosing.reads
    rw [o.equations]
    exact rest.room.reads
  obtain ⟨own,units,inside⟩ := opening_units begun
  have sum := p.total own units.alone
  have space := reads own units.alone inside
  refine ⟨own,⟨w.adds adds,planted_adds adds p,furnished_adds adds q,steps,?_,⟨?_,?_,?_⟩,?_,?_,⟨?_,?_⟩,?_,space,?_,?_,
    ⟨?_,walk,few,?_,?_⟩,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i read
    rw [same,←w.levels]
    exact tree.stored i (List.mem_of_getElem? read)
  · rw [system]; exact begun.fit
  · intro x mem
    rw [answers,o.answers] at mem
    rcases List.mem_append.mp mem with old | new
    · exact Shelved.adds (rest.stored x old) adds
    · cases List.eq_of_mem_replicate new
  · rw [gates']; exact rest.gates
  · rw [system]; exact begun.sole
  · rw [system]
    intro i v read
    rw [begun.still.1] at read
    exact filed_adds adds o.filed i v read
  · rw [gates']; exact rest.room.gates
  · rw [system]; exact total
  · omega
  · rw [system]; exact units
  · rw [system]
    intro v mem k hk e read
    have key := begun.keys.2 k (List.mem_flatten.mpr ⟨v.val,List.mem_map.mpr ⟨v,mem,rfl⟩,hk⟩)
    rw [made,List.getElem?_append_right key.1] at read
    exact empty e (List.mem_of_getElem? read)
  · rw [system]
    intro e mem v xs read expansion
    obtain ⟨ys,walk',less⟩ := begun.shelf.finite v (List.mem_of_getElem? read)
    rw [Patterns.Expansion.unique expansion walk']
    omega
  · rw [system]; omega
  · rw [system]; omega
  · obtain ⟨finite,names⟩ := begun.shelf
    exact ⟨fun v mem => by obtain ⟨xs,one,two⟩ := finite v mem; exact ⟨xs,one,by omega⟩,names⟩
  · intro _
    have := later.storage
    rw [later.max_storage]
    omega
  · omega
  · rw [system]; exact begun.once
  · rw [system]
    intro i mem
    have here := begun.order i mem
    exact ⟨by rw [same,←w.levels]; exact tree.stored i here,here⟩
  · rw [system,answers,List.length_append,List.length_replicate]
    have := more.1
    omega
  · intro x mem
    rcases plans x mem with old | ⟨e,here,one,two⟩
    · rw [o.plans] at old
      obtain ⟨one,two⟩ := rest.plans x old
      exact ⟨by omega,by omega⟩
    · rw [one,two]
      exact ⟨(begun.fit.owners e here).2,(begun.fit.owners e here).2⟩
  · rw [eq]; exact o.refusals
  · rw [eq]; exact o.ranges
  · rw [eq]; exact o.idle

/-- **The first operation.** An empty selection rests before any program. -/
theorem source_selection_rested (run : signature.Selection.empty = .ok c) : Rested g t R W c 0 0 := by
  obtain ⟨v,start,table,_⟩ := Ownership.empty Bool
  simp only [scope.Index.new,catalog.Catalog.new,bind_ok] at start
  cases Result.ok_injective start
  simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,catalog.Catalog.new,
    bind_ok] at run
  cases Result.ok_injective run
  exact ⟨by simp,by simp,by simp,by simp,by simp,by simp,by simp,fun i ⟨k,key⟩ => by simp at key,
    fun i v read => by simp at read,⟨by simp,by simp [SourceChoosing.reads]⟩,by simp,by simp,by simp,table⟩

end RustM4.Configured.SourceSelecting
