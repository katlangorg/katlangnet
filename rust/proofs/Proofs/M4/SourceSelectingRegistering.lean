import Proofs.M4.SourceSelectingCounts
import Proofs.M4.SourceSelectingOrdering
import Proofs.M4.SourceSelectingFamilies

/-! Registration. Each inferred body gets its equation, and a clause family gets
its flat list. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop}
  {y z : signature.System} {L N : Nat} {i : graph.Instance}

/-- Every body names stored lists, rows, bodies and levels. -/
def Firm (g : graph.Graph) : Prop := ∀ x ∈ g.bodies.val, Host.Bounds.Body g g.bodies.val.length x

/-- The lists of the clauses of a body have fewer than `Usize.max` items together. The vote of a clause
family keeps one entry for each name at each position, and one more entry than `Usize.max` panics. -/
def Counted (g : graph.Graph) : Prop := ∀ x ∈ g.bodies.val, voters g x < Usize.max

theorem firm_adds (a : Adds g h) (q : Firm g) : Firm h := by
  have more := a.count
  obtain ⟨p,rfl⟩ := adds_listed a
  intro x mem
  obtain ⟨opens,output,params,parent,kind,arms⟩ := q x mem
  exact ⟨opens,output,lt_of_lt_of_le params more,parent,kind,
    fun z hz => ⟨(arms z hz).1,lt_of_lt_of_le (arms z hz).2 more⟩⟩

/-- A pass that keeps the clauses of all bodies and only appends lists keeps the bound. -/
theorem counted_stable (same : Access.Placement.Stable g h) (grown : g.patterns.val <+: h.patterns.val)
    (firm : Firm g) (q : Counted g) : Counted h := by
  intro x mem
  obtain ⟨j,low,rfl⟩ := List.mem_iff_getElem.mp mem
  have low' : j < g.bodies.val.length := same.fixed.length ▸ low
  have eq := congrArg (fun l => l[j]?) same.fields
  simp only [List.getElem?_map,List.getElem?_eq_getElem low,List.getElem?_eq_getElem low',Option.map_some] at eq
  have arms : h.bodies.val[j].arms = g.bodies.val[j].arms := congrArg (·.arms) (Option.some.inj eq)
  have old := List.getElem_mem low'
  have size : voters h h.bodies.val[j] = voters g g.bodies.val[j] := by
    unfold voters ballots
    rw [arms]
    congr 1
    refine List.map_congr_left fun ps hps => ?_
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hps)
    obtain ⟨more,eq⟩ := grown
    simp only [items,←eq,List.getElem?_append_left ((firm _ old).2.2.2.2.2 z hz).2]
  rw [size]
  exact q _ old

theorem counted_adds (a : Adds g h) (firm : Firm g) (q : Counted g) : Counted h :=
  counted_stable (by rw [a.program]; exact ⟨rfl,rfl,rfl,rfl⟩) a.patterns firm q

/-- A bound for all stored lists together bounds the clauses of each body. -/
theorem counted_low (firm : Firm g) (few : (g.patterns.val.map fun v => v.val.length).sum < Usize.max) :
    Counted g := fun x mem =>
  lt_of_le_of_lt (picked_le (fun v => v.val.length) g.patterns.val (List.nodup_dedup _) fun ps hps => by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hps)
    exact ((firm x mem).2.2.2.2.2 z hz).2) few

/-- The size check at the entry bounds the lists of a loaded program. -/
theorem lists_low {l : Loaded} (input : Schedule.Input l) :
    (l.program.patterns.val.map fun v => v.val.length).sum < Usize.max := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,clear,_⟩ := input
  have size := (Absent.clear_iff.mp clear).2
  have := RustM3.spaceForSource
  simp only [Excess,bytes,HostRules.linkUnits] at size
  omega

private theorem algorithm_link_runs (w : World g s f t R) (firm : Firm g) (low : i.val < g.bodies.val.length) :
    signature.equations.algorithm_link g f i ⦃ _b => True ⦄ := by
  unfold signature.equations.algorithm_link
  step with summary_low w low as ⟨x,_,_,_,_,row⟩
  split
  · step with body_low w low as ⟨a,read,_⟩
    step with items_low (firm a (List.mem_of_getElem? read)).2.2.1 as ⟨xs⟩
    step with emptiness xs as ⟨b⟩
    split
    · cases eq : x.row with
      | none => exact returns rfl trivial
      | some n =>
        dsimp only
        step with expr_low (row n eq) as ⟨e⟩
        refine via (fun _ => True) ?_ fun b _ => ?_
        · cases e.term with
          | Dot a b c o d =>
            cases o with
            | none => dsimp only; split <;> exact returns rfl trivial
            | some _ => exact returns rfl trivial
          | _ => exact returns rfl trivial
        · split <;> exact returns rfl trivial
    · exact returns rfl trivial
  · exact returns rfl trivial

/-- What registration has found out before it writes the signature `x` of the body `i`. -/
private structure Ready (g : graph.Graph) (y : signature.System) (L N : Nat) (i : graph.Instance)
    (a : graph.Algorithm) (z : signature.System) (h : graph.Graph) (x : signature.Signature) : Prop where
  adds : Adds g h
  shelf : Shelf h L N
  lists : h.patterns.val.length ≤ g.patterns.val.length + 1
  still : z = {y with equations := z.equations, conflicts := z.conflicts}
  conflicts : z.conflicts.val.length ≤ y.conflicts.val.length + 1
  known : ∀ p, x = .Known (.External p) → p.val < h.patterns.val.length
  made : (z.equations = y.equations ∧ ∀ k, x ≠ .Known (.Equation k)) ∨
    ∃ e : signature.Equation, z.equations.val = y.equations.val ++ [e] ∧ e.owner = i ∧ e.own = a.parameters ∧
      e.reads.val = [] ∧ x = .Known (.Equation (alloc.vec.Vec.len y.equations)) ∧ a.kind = .Inferred

/-- One registered body. A new equation is the last one, and the signature of its body names it. -/
structure Registered (g : graph.Graph) (y : signature.System) (L N : Nat) (i : graph.Instance)
    (z : signature.System) (h : graph.Graph) : Prop where
  adds : Adds g h
  shelf : Shelf h L N
  lists : h.patterns.val.length ≤ g.patterns.val.length + 1
  fit : Fit h z
  sole : Inferring h z
  still : z = {y with signatures := z.signatures, equations := z.equations, conflicts := z.conflicts}
  conflicts : z.conflicts.val.length ≤ y.conflicts.val.length + 1
  made : (z.equations = y.equations ∧ ∀ k, z.signatures.val[i.val]? ≠ some (.Known (.Equation k))) ∨
    ∃ e : signature.Equation, z.equations.val = y.equations.val ++ [e] ∧ e.owner = i ∧ e.reads.val = [] ∧
      z.signatures.val[i.val]? = some (.Known (.Equation (alloc.vec.Vec.len y.equations)))

private theorem aimed_more {k n : Nat} {x : signature.Target} (le : k ≤ n) (h : Aimed g k x) : Aimed g n x := by
  cases x with
  | Equation e => exact lt_of_lt_of_le h le
  | External p => exact h

private theorem ready_external (shelf : Shelf g L N) {a : graph.Algorithm} {p : graph.Patterns}
    (low : p.val < g.patterns.val.length) : Ready g y L N i a y g (.Known (.External p)) :=
  ⟨.refl g,shelf,by omega,rfl,by omega,fun q eq => by cases eq; exact low,.inl ⟨rfl,by simp⟩⟩

/-- Writing the signature finishes the registration. -/
private theorem Ready.written {a : graph.Algorithm} {x : signature.Signature} (r : Ready g y L N i a z h x)
    (fit : Fit g y) (sole : Inferring g y) (read : g.bodies.val[i.val]? = some a)
    (params : a.parameters.val < g.patterns.val.length) :
    Registered g y L N i {z with signatures := RustM3.write y.signatures i x} h := by
  have low : i.val < g.bodies.val.length := (List.getElem?_eq_some_iff.mp read).1
  have here : i.val < y.signatures.val.length := fit.signatures ▸ low
  have bodies : h.bodies = g.bodies := by rw [r.adds.program]
  have more := r.adds.count
  have fit' := fit.adds r.adds
  have uses : z.uses = y.uses := by rw [r.still]
  have rows : z.rows = y.rows := by rw [r.still]
  have at' : (RustM3.write y.signatures i x).val[i.val]? = some x := by
    rw [RustM3.write_val,List.getElem?_set_self here]
  have old : ∀ z, z ∈ (RustM3.write y.signatures i x).val → z ∈ y.signatures.val ∨ z = x := by
    intro z mem
    rw [RustM3.write_val] at mem
    exact List.mem_or_eq_of_mem_set mem
  have grown : y.equations.val.length ≤ z.equations.val.length := by
    rcases r.made with ⟨eq,_⟩ | ⟨e,eq,_⟩
    · rw [eq]
    · rw [eq]; simp
  refine ⟨r.adds,r.shelf,r.lists,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,r.conflicts,?_⟩
  · show z.uses.val.length = _
    rw [uses]; exact fit'.uses
  · show (RustM3.write y.signatures i x).val.length = _
    rw [RustM3.write_val,List.length_set]; exact fit'.signatures
  · show z.rows.val.length = _
    rw [rows]; exact fit'.rows
  · intro q mem
    show Aimed h z.equations.val.length q
    rcases old _ mem with before | rfl
    · exact aimed_more grown (fit'.known q before)
    · cases q with
      | External p => exact r.known p rfl
      | Equation k =>
        rcases r.made with ⟨_,none'⟩ | ⟨e,eq,_,_,_,same,_⟩
        · exact absurd rfl (none' k)
        · cases same
          show y.equations.val.length < z.equations.val.length
          rw [eq]; simp
  · show ∀ u ∈ z.uses.val, _
    rw [uses]; exact fit'.callees
  · show ∀ e ∈ z.equations.val, _
    rcases r.made with ⟨eq,_⟩ | ⟨e,eq,own,parameters,_⟩
    · rw [eq]; exact fit'.owners
    · rw [eq]
      intro q mem
      rcases List.mem_append.mp mem with before | last
      · exact fit'.owners q before
      · rw [List.mem_singleton.mp last,own,parameters,bodies]
        exact ⟨low,by omega⟩
  · show ∀ e ∈ z.equations.val, ∀ r ∈ e.reads.val, _ ∧ _ ∧ Aimed h z.equations.val.length r.target
    intro q mem r' mem'
    have before : q ∈ y.equations.val := by
      rcases r.made with ⟨eq,_⟩ | ⟨e,eq,_,_,empty,_⟩
      · rwa [eq] at mem
      · rw [eq] at mem
        rcases List.mem_append.mp mem with before | last
        · exact before
        · rw [List.mem_singleton.mp last,empty] at mem'; cases mem'
    obtain ⟨one,two,three⟩ := fit'.reads q before r' mem'
    exact ⟨one,two,aimed_more grown three⟩
  · intro j ⟨k,key⟩
    rw [bodies]
    change (RustM3.write y.signatures i x).val[j.val]? = _ at key
    by_cases eq : i.val = j.val
    · rw [←eq,at'] at key
      rcases r.made with ⟨_,none'⟩ | ⟨e,_,_,_,_,_,kind⟩
      · exact absurd (Option.some.inj key) (none' k)
      · exact ⟨a,eq ▸ read,kind⟩
    · rw [RustM3.write_val,List.getElem?_set_ne eq] at key
      exact sole j ⟨k,key⟩
  · rw [r.still]
  · show (z.equations = y.equations ∧ ∀ k, (RustM3.write y.signatures i x).val[i.val]? ≠ _) ∨
      ∃ e : signature.Equation, z.equations.val = _ ∧ _ ∧ _ ∧ (RustM3.write y.signatures i x).val[i.val]? = _
    rw [at']
    rcases r.made with ⟨eq,none'⟩ | ⟨e,eq,own,_,empty,same,_⟩
    · exact .inl ⟨eq,fun k hit => none' k (Option.some.inj hit)⟩
    · exact .inr ⟨e,eq,own,empty,congrArg some same⟩

/-- **Registration of one body.** -/
theorem register_runs (w : World g s f t R) (firm : Firm g) (counted : Counted g) (fit : Fit g y)
    (sole : Inferring g y) (shelf : Shelf g L N) (low : i.val < g.bodies.val.length)
    (equations : y.equations.val.length < Usize.max) (patterns : g.patterns.val.length < Usize.max)
    (conflicts : y.conflicts.val.length < Usize.max) :
    signature.equations.System.register y g f i ⦃ z h => Registered g y L N i z h ⦄ := by
  unfold signature.equations.System.register
  obtain ⟨a,read⟩ : ∃ a, g.bodies.val[i.val]? = some a := ⟨_,List.getElem?_eq_getElem low⟩
  have body : graph.Graph.body g i = .ok a := (Admit.body_iff ..).mpr read
  have mem := List.mem_of_getElem? read
  have params : a.parameters.val < g.patterns.val.length := (firm a mem).2.2.1
  rw [body,bind_ok]
  refine via (fun p => Ready g y L N i a p.1 p.2.1 p.2.2) ?_ ?_
  · cases kind : a.kind with
    | Inferred =>
      dsimp only
      refine via (fun _ => True) (by split <;> [exact returns rfl trivial; split <;> exact returns rfl trivial])
        fun b _ => ?_
      cases b with
      | true =>
        simp only [ite_true,bind_ok,uncurry_apply_pair]
        exact returns (x := (y,g,_)) rfl (ready_external shelf params)
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        step with algorithm_link_runs w firm low as ⟨link⟩
        obtain ⟨v,push,grown⟩ := RustM2.push y.equations
          ({owner := i, own := a.parameters, link, reads := alloc.vec.Vec.new signature.Read} : signature.Equation) equations
        rw [push,bind_ok]
        exact returns (x := ({y with equations := v},g,_)) rfl ⟨.refl g,shelf,by simp,rfl,by simp,by simp,
          .inr ⟨_,grown,rfl,rfl,by simp,rfl,kind⟩⟩
    | Family =>
      dsimp only
      step with family_runs shelf body (fun z hz => ((firm a mem).2.2.2.2.2 z hz).2) (counted a mem) patterns conflicts
        as ⟨x,h,z,enlisted,noted⟩
      obtain ⟨still,few⟩ := noted
      refine ⟨enlisted.adds,enlisted.shelf,enlisted.count,?_,few,?_,.inl ⟨?_,?_⟩⟩
      · rw [still]
      · intro p eq
        obtain ⟨q,eq',low⟩ := enlisted.known _ eq
        cases eq'; exact low
      · rw [still]
      · intro k eq
        obtain ⟨q,eq',_⟩ := enlisted.known _ eq
        cases eq'
    | Branch => exact returns (x := (y,g,_)) rfl ⟨.refl g,shelf,by simp,rfl,by simp,by simp,.inl ⟨rfl,by simp⟩⟩
    | _ => exact returns (x := (y,g,_)) rfl (ready_external shelf params)
  · rintro ⟨z,h,x⟩ ready
    change Ready g y L N i a z h x at ready
    simp only [uncurry_apply_pair,lift,alloc.vec.Vec.deref_mut,bind_ok,held]
    have same : z.signatures = y.signatures := by rw [ready.still]
    have here : z.signatures.val[i.val]? = some _ :=
      List.getElem?_eq_getElem (by rw [same,fit.signatures]; exact low)
    rw [here]
    refine returns rfl ?_
    have done := Ready.written ready fit sole read params
    rw [←same] at done
    exact done

end RustM4.Configured.SourceSelecting
