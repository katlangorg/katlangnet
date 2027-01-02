import Proofs.M4.SourceClauseArrivalOld
import Proofs.M4.SourceKeepingCaptures

/-! Reprice the first build and carry the distinct charged list indices
through settlement and completion. Registering a new head adds its price
only if the old index did not yet have that mark. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceImage SourceAdmission.SourceBranches
open RustM3.Projection SourceEntering

variable {g : graph.Graph} {s t : scope.Scopes} {cost : Nat → Nat}

def Charges (g : graph.Graph) (cost : Nat → Nat) :=
  ∀ i, DeclaredHead g i → ∃ ps, NamesAt g i ps ∧ ps.length ≤ cost i.val

private abbrev owed := (prior% SourceScheduledChecksCover Configured.SourceScheduledChecks.owed)

private theorem raised {id : graph.Patterns} {v : scope.Index scope.Binding}
    (credit : BinderCredit s cost) (free : s.indexed.val[id.val]? = some false)
    (bound : v.entries.val.length ≤ s.captures.entries.val.length + cost id.val) :
    BinderCredit {flag s id with captures := v} cost := by
  obtain ⟨ids,once,seen,spent⟩ := credit
  have fresh : id.val ∉ ids := fun m => by have := seen _ m; rw [free] at this; contradiction
  refine ⟨id.val :: ids,List.nodup_cons.mpr ⟨fresh,once⟩,?_,?_⟩
  · intro j hit
    change (flag s id).indexed.val[j]? = _
    simp only [flag,RustM3.write_val]
    rcases List.mem_cons.mp hit with rfl | old
    · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp free).choose
    rw [List.getElem?_set_ne (by rintro rfl; contradiction)]
    exact seen _ old
  change v.entries.val.length ≤ _
  simp only [total,List.map_cons,List.sum_cons] at spent ⊢
  omega

private theorem mark_heads {ids : List graph.Instance} {j : Usize}
    {w : Nat → Nat} (prices : Charges g cost) (tail : s.order.val.drop j.val = ids)
    (heads : ∀ i ∈ ids, ∃ x v ys, g.bodies.val[i.val]? = some x ∧
      g.patterns.val[x.parameters.val]? = some v ∧ Patterns.Expansion g v.val ys ∧
      ys.length ≤ w x.parameters.val)
    (room : s.captures.entries.val.length + owed w s.indexed.val g.patterns.val.length ≤
      Usize.max)
    (aligned : Aligned s.captures) (credit : BinderCredit s cost)
    (even : s.indexed.val.length = g.patterns.val.length) :
    ∃ c bits, remap s g j = .ok (done {s with captures := c, indexed := bits}) ∧
      BinderCredit {s with captures := c, indexed := bits} cost := by
  induction ids generalizing s j with
  | nil =>
    exact ⟨s.captures,s.indexed,mapped (List.getElem?_eq_none (List.drop_eq_nil_iff.mp tail)),credit⟩
  | cons i xs ih =>
    obtain ⟨x,v,ys,body,read,tree,limit⟩ := heads i List.mem_cons_self
    obtain ⟨zs,⟨u,at_,same⟩,small⟩ := prices x.parameters
      ⟨x,List.mem_of_getElem? body,.inl rfl⟩
    cases Option.some.inj (at_.symm.trans read)
    cases tree.unique same
    have low := (List.getElem?_eq_some_iff.mp read).choose
    obtain ⟨bit,here⟩ : ∃ bit, s.indexed.val[x.parameters.val]? = some bit :=
      ⟨_,List.getElem?_eq_getElem (even ▸ low)⟩
    obtain ⟨next,later⟩ := Lifting.advance s.order tail
    have rest := fun i hit => heads i (List.mem_cons_of_mem _ hit)
    cases bit with
    | true =>
      obtain ⟨c,bits,run,ok⟩ := ih later rest room aligned credit even
      refine ⟨c,bits,?_,ok⟩
      rw [mapping next body here,mark,ite_eq_left rfl,bind_ok,flag_same here]
      exact run
    | false =>
      have paid := (prior% SourceScheduledChecksCover Configured.SourceScheduledChecks.owed_set)
        w s.indexed.val g.patterns.val.length here
      rw [ite_eq_left low] at paid
      have flags : (flag s x.parameters).indexed.val = s.indexed.val.set x.parameters.val true := by
        simp [flag,RustM3.write_val]
      unfold owed at room
      obtain ⟨t,run,ok,size,_⟩ := register_signature (s := flag s x.parameters)
        (id := x.parameters) (ps := ys) aligned ⟨v,read,tree⟩ (by change s.captures.entries.val.length + _ ≤ _; omega)
      have size : t.entries.val.length ≤ s.captures.entries.val.length + ys.length := size
      have fresh := raised (v := t) credit here (by omega)
      obtain ⟨c,bits,last,good⟩ := ih (s := {flag s x.parameters with captures := t})
        later rest (by
          change t.entries.val.length + owed w (flag s x.parameters).indexed.val _ ≤ _
          rw [flags]; unfold owed; omega) ok fresh (by simpa [flag,RustM3.write_val] using even)
      refine ⟨c,bits,?_,good⟩
      rw [mapping next body here,mark,ite_eq_right Bool.false_ne_true,run,bind_ok]
      exact last

private theorem covered_credit {w : Nat → Nat} (prices : Charges g cost)
    (run : scope.Scopes.complete s g = .ok t)
    (aligned : Aligned s.captures) (known : Directory g s)
    (levels : g.bodies.val.length = s.levels.val.length)
    (fit : s.indexed.val.length ≤ g.patterns.val.length)
    (heads : ∀ i ∈ s.order.val, ∃ x v ys, g.bodies.val[i.val]? = some x ∧
      g.patterns.val[x.parameters.val]? = some v ∧ Patterns.Expansion g v.val ys ∧
      ys.length ≤ w x.parameters.val)
    (room : s.captures.entries.val.length + total w (List.range g.patterns.val.length) ≤ Usize.max)
    (credit : BinderCredit s cost) : BinderCredit t cost := by
  obtain ⟨ls,build,size⟩ := new_levels g s rfl
  obtain ⟨sites,init,_⟩ := new_sites g s.sites
  obtain ⟨bits,base,_,length,kept⟩ := pad known (Nat.add_sub_of_le fit)
  have same : ls = s.levels := by
    apply alloc.vec.Vec.ext
    simp [size,levels]
  subst same
  have extended : scope.Scopes.extend s g = .ok {s with sites := sites, indexed := bits} := by
    simp [scope.Scopes.extend,build,padded,init,base]
  have paid : BinderCredit {s with sites := sites, indexed := bits} cost := by
    obtain ⟨ids,once,seen,spent⟩ := credit
    refine ⟨ids,once,?_,spent⟩
    intro j mem
    have le := ((List.getElem?_eq_some_iff.mp (seen _ mem)).choose).trans_le s.indexed.property
    obtain ⟨i,rfl⟩ : ∃ i : Usize, i.val = j := ⟨Usize.ofNatCore j (by
      simp [Usize.max,Usize.numBits] at le ⊢
      omega),rfl⟩
    exact kept i (seen _ mem)
  obtain ⟨c,last,walk,found⟩ := mark_heads (j := 0#usize)
    (s := {s with sites := sites, indexed := bits}) prices (by simp) heads (by
      have := (prior% SourceScheduledChecksCover Configured.SourceScheduledChecks.owed_le)
        w bits.val g.patterns.val.length
      change s.captures.entries.val.length + owed w bits.val _ ≤ _
      unfold total at room
      unfold owed
      omega) aligned paid length
  have goal : scope.Scopes.complete s g =
      .ok {s with sites := sites, captures := c, indexed := last} := by
    unfold remap done at walk
    simp [scope.Scopes.complete,extended,walk]
  cases Result.ok_injective (run.symm.trans goal)
  exact found

private theorem built_credit {p : prelude.Prelude} {i : graph.Instance}
    {a base math : graph.Algorithm} {other : Nat → Nat}
    (budget : HeadBudget g cost) (space : TraversalSpace g other) (data : Outer g p base math)
    (read : g.bodies.val[i.val]? = some a) (call : scope.build g p (some i) = .ok s) :
    BinderCredit s cost := by
  obtain ⟨first,w,init,_,pending,run⟩ := Ownership.start data read
  have room : TraversalSpace g cost := {space with heads := budget}
  obtain ⟨t,done,credit,_⟩ :=
    (prior% SourceKeepingCaptures Configured.SourceKeeping.run_credit) room init.initial data read
      .refl init.initial.credit init.tables init.directory pending
  have whole : scope.build g p (some i) = inspected t g p := by rw [run,done,bind_ok]; rfl
  have same := inspection_keeps_sites (s := t) (p := p) (g := g) (whole.symm.trans call)
  unfold BinderCredit
  rwa [same.captures,same.indexed]

private theorem begin_credit {l : Loaded} {a : Analysis} {old} (input : Schedule.Input l)
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) :
    HeadBudget l.program cost → BinderCredit a.scopes cost := by
  intro budget
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_parser_actions.documents
  obtain ⟨t,cap,profile,ops,policy,inputs,d,j,fit,legal,read,root,run,image,_,active⟩ := input
  have built := (SourceScheduledSettlement.opened start).2.2
  have entry : l.root = some j := by
    obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := image
    exact same.trans root
  obtain ⟨_,_,outer⟩ := image.outer read ParserRoom.Meter.parser_storage fit
  obtain ⟨_,_,_,get⟩ := image.position read entry
  rw [entry] at built
  by_cases localOnly : Unloaded.Local l inputs
  · obtain ⟨_,room⟩ := Unloaded.space read fit run image localOnly active.1
      (Unloaded.local_shape read fit run image localOnly)
    exact built_credit budget room outer get built
  cases inputs with
  | none => exact (localOnly (.inl rfl)).elim
  | some table =>
    obtain ⟨_,room⟩ := (single.single.imported live fit legal read run
      (fun h => localOnly (.inr h))).2 policy active.1
    exact built_credit budget room outer get built

/-- Credit with one common price function on the two actual snapshots. -/
theorem accepted_credit (facts : SourceScheduledChecks.Standings) {t cap profile ops policy table}
    (fit : CallerTables.Fits ops (some table)) (legal : ¬Loading.Over t (some table)) {a : Analysis}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (admitted : a.admission = some .Admitted) :
    ∀ {f : Nat → Nat} (loaded : Loaded), acquire t a.document profile ops policy (some table) = .ok loaded →
    HeadBudget loaded.program f → (∀ i, i < loaded.program.patterns.val.length → f i ≤ cost i) →
    Charges a.program cost → BinderCredit a.scopes cost := by
  intro f prior acquired firstBudget grow finalBudget
  have actions := Expansion.ParserJobs.source_parser_actions
  have read := (Route.entry call legal).1
  obtain ⟨_,_,l,b,_,_,_,load,pass,ok,pub,root,_,_,_,check⟩ := Access.source_entry call admitted
  have eq := Result.ok_injective (load.symm.trans acquired)
  subst prior
  obtain ⟨_,_,_,_,eq,_⟩ := Route.on_root pub ok root
  have document : a.document = b.document := by rw [eq]
  have scopes : a.scopes = b.scopes := by rw [eq]
  rw [document] at read
  have input := passes_input fit legal read (by rw [← document]; exact load) pass ok
  obtain ⟨x,r,d,P⟩ := SourceRecording.passed actions input pass ok
  have clear := P.trace.clear
  obtain ⟨old,start⟩ := P.start
  have state : SourceScheduledChecks.Stamped l x r d b.program :=
    ⟨⟨input,P.start,P.run,clear,facts _ input _ old start _ P.run clear⟩,P.stamped⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,settle,_⟩ := P.trace.stages
  have updates := Settlement.updates settle
  have marks := (prior% SourceEnteringIndex Configured.SourceEntering.updated_marks) updates
  have captures := (updates.tracks (.refl _)).captures
  obtain ⟨_,_,again,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (again.symm.trans start)
  have same := (SourceScheduledSettlement.opened start).1
  have slots := Schedule.identity_storage P.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  have lists : l.program.patterns.val <+: b.program.patterns.val := by
    rw [← slots.2.2.1,← same]
    exact state.facts.patterns
  have known : Directory b.program r.scopes := by
    intro id
    have here := first.directory.grow lists id
    unfold Ownership.Recorded at here ⊢
    rw [← marks,← captures] at here
    exact here
  have paid : BinderCredit r.scopes cost := by
    unfold BinderCredit
    rw [marks,captures]
    obtain ⟨ids,once,seen,spent⟩ := begin_credit input start firstBudget
    refine ⟨ids,once,seen,spent.trans (List.sum_le_sum fun i hit => grow i ?_)⟩
    rw [← (prior% SourceEnteringIndex Configured.SourceEntering.first_marks) first.owners]
    exact (List.getElem?_eq_some_iff.mp (seen i hit)).choose
  have stamp := (Access.Placement.identity_stamp P.stamped).stable.fixed.length
  have budget : Charges b.program cost := by
    rw [(Access.admission_frame check).2.2.1] at finalBudget
    intro i h
    obtain ⟨ps,⟨v,read,tree⟩,le⟩ := finalBudget i h
    exact ⟨ps,extend_heads (r := b.program)
      (g := {b.program with nodes := a.program.nodes, levels := a.program.levels})
      ⟨[],List.append_nil _⟩ ⟨v,read,tree⟩,le⟩
  obtain ⟨w,heads,room⟩ := state.lists
  rw [scopes]
  exact covered_credit budget P.covered state.facts.ground.captures known
    (by rw [state.facts.ground.levels,stamp,state.facts.stable.fixed.length])
    (by rw [marks,(prior% SourceEnteringIndex Configured.SourceEntering.first_marks) first.owners]
        exact lists.length_le) heads room paid

end RustM4.Configured.SourceClauseArrival
