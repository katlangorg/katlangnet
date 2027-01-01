import Proofs.M4.LiftIndex
import Proofs.M4.SourceEnteringStanding
import Proofs.M4.SourceEnteringTallied
import Proofs.M4.SourceScheduledChecksCover

/-! The index of the parameter lists after `complete`. The stages give each list of an entered body
its names and the room for them. Completion marks each list once and records exactly these names,
so the directory of the first build stays right in the accepted program. -/

namespace RustM4.Configured.SourceEntering

open Aeneas Aeneas.Std Result katlang_kernel Ownership
open SourceAdmission.SourceBranches
open SourceScheduledChecks (Standings Stamped)

variable {g : graph.Graph} {s t : scope.Scopes} {w : Nat → Nat}

/-- Names still to be recorded for the lists without a mark. -/
private def unlisted (w : Nat → Nat) (flags : List Bool) (n : Nat) : Nat :=
  ((List.range n).map fun k => if flags[k]? = some true then 0 else w k).sum

private theorem unlisted_succ (w flags n) : unlisted w flags (n+1) =
    unlisted w flags n + if flags[n]? = some true then 0 else w n := by
  simp [unlisted,List.range_succ]

private theorem unlisted_le (w flags n) : unlisted w flags n ≤ ((List.range n).map w).sum := by
  induction n with
  | zero => simp [unlisted]
  | succ n ih =>
    rw [unlisted_succ,List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    split <;> omega

private theorem unlisted_set (w flags n) {p : Nat} (free : flags[p]? = some false) :
    unlisted w (flags.set p true) n + (if p < n then w p else 0) = unlisted w flags n := by
  have low := (List.getElem?_eq_some_iff.mp free).choose
  induction n with
  | zero => simp [unlisted]
  | succ n ih =>
    rw [unlisted_succ,unlisted_succ]
    by_cases same : p = n
    · subst p
      simp only [lt_irrefl,↓reduceIte,Nat.add_zero] at ih
      simp [List.getElem?_set_self low,free,ih]
    rw [List.getElem?_set_ne same]
    split_ifs at ih ⊢ <;> omega

private theorem indexed_all {ids : List graph.Instance} {j : Usize}
    (tail : s.order.val.drop j.val = ids)
    (heads : ∀ i ∈ ids, ∃ x v ys, g.bodies.val[i.val]? = some x ∧
      g.patterns.val[x.parameters.val]? = some v ∧ Patterns.Expansion g v.val ys ∧
      ys.length ≤ w x.parameters.val)
    (aligned : Aligned s.captures) (known : Directory g s)
    (even : s.indexed.val.length = g.patterns.val.length)
    (room : s.captures.entries.val.length + unlisted w s.indexed.val g.patterns.val.length ≤
      Usize.max) :
    ∃ c bits, remap s g j = .ok (done {s with captures := c, indexed := bits}) ∧
      bits.val.length = g.patterns.val.length ∧
        Directory g {s with captures := c, indexed := bits} := by
  induction ids generalizing s j with
  | nil =>
    exact ⟨s.captures,s.indexed,mapped (List.getElem?_eq_none (List.drop_eq_nil_iff.mp tail)),
      even,known⟩
  | cons i xs ih =>
    obtain ⟨x,v,ys,body,read,tree,small⟩ := heads i List.mem_cons_self
    have low := (List.getElem?_eq_some_iff.mp read).choose
    obtain ⟨bit,here⟩ : ∃ bit, s.indexed.val[x.parameters.val]? = some bit :=
      ⟨_,List.getElem?_eq_getElem (even ▸ low)⟩
    obtain ⟨next,later⟩ := Lifting.advance s.order tail
    have rest := fun i hit => heads i (List.mem_cons_of_mem _ hit)
    cases bit with
    | true =>
      obtain ⟨c,bits,run,ok⟩ := ih later rest aligned known even room
      refine ⟨c,bits,?_,ok⟩
      rw [mapping next body here,mark,ite_eq_left rfl,bind_ok,flag_same here]
      exact run
    | false =>
      have paid := unlisted_set w s.indexed.val g.patterns.val.length here
      rw [ite_eq_left low] at paid
      have flags : (flag s x.parameters).indexed.val = s.indexed.val.set x.parameters.val true := by
        simp [flag,RustM3.write_val]
      obtain ⟨t,run,ok,size,added⟩ := register_signature (s := flag s x.parameters)
        (id := x.parameters) (ps := ys) aligned ⟨v,read,tree⟩ (by
          change s.captures.entries.val.length + _ ≤ _
          omega)
      have size : t.entries.val.length ≤ s.captures.entries.val.length + ys.length := size
      obtain ⟨c,bits,last,good⟩ := ih (s := {flag s x.parameters with captures := t}) later rest ok
        (introduce known here ⟨v,read,tree⟩ added) (by simpa [flags] using even) (by
          change t.entries.val.length + unlisted w (flag s x.parameters).indexed.val _ ≤ _
          rw [flags]
          omega)
      refine ⟨c,bits,?_,good⟩
      rw [mapping next body here,mark,ite_eq_right Bool.false_ne_true,run,bind_ok]
      exact last

private theorem completed_index (run : scope.Scopes.complete s g = .ok t)
    (aligned : Aligned s.captures) (known : Directory g s)
    (levels : g.bodies.val.length = s.levels.val.length)
    (fit : s.indexed.val.length ≤ g.patterns.val.length)
    (heads : ∀ i ∈ s.order.val, ∃ x v ys, g.bodies.val[i.val]? = some x ∧
      g.patterns.val[x.parameters.val]? = some v ∧ Patterns.Expansion g v.val ys ∧
      ys.length ≤ w x.parameters.val)
    (room : s.captures.entries.val.length +
      ((List.range g.patterns.val.length).map w).sum ≤ Usize.max) :
    t.indexed.val.length = g.patterns.val.length ∧ Directory g t := by
  obtain ⟨ls,build,size⟩ := new_levels g s rfl
  obtain ⟨sites,init,_⟩ := new_sites g s.sites
  obtain ⟨bits,base,directory,length,_⟩ := pad known (Nat.add_sub_of_le fit)
  have same : ls = s.levels := by
    apply alloc.vec.Vec.ext
    simp [size,levels]
  subst same
  have extended : scope.Scopes.extend s g = .ok {s with sites := sites, indexed := bits} := by
    simp [scope.Scopes.extend,build,padded,init,base]
  obtain ⟨c,last,walk,even,found⟩ := indexed_all (g := g) (w := w) (j := 0#usize)
    (s := {s with sites := sites, indexed := bits}) (by simp) heads aligned directory length (by
      have := unlisted_le w bits.val g.patterns.val.length
      dsimp only
      omega)
  have goal : scope.Scopes.complete s g =
      .ok {s with sites := sites, captures := c, indexed := last} := by
    unfold remap done at walk
    simp [scope.Scopes.complete,extended,walk]
  cases Result.ok_injective (run.symm.trans goal)
  exact ⟨even,found⟩

/-- Settlement marks no parameter list. -/
private theorem updated_marks (steps : Settlement.Updates t s) : t.indexed = s.indexed := by
  induction steps with
  | refl => rfl
  | promoted _ _ ih | excluded _ _ ih | flag _ _ ih => exact ih

/-- Settlement enters no clause that waits for its modules. -/
private theorem updated_regions (steps : Settlement.Updates t s) : t.regions = s.regions := by
  induction steps with
  | refl => rfl
  | promoted _ _ ih | excluded _ _ ih | flag _ _ ih => exact ih

/-- The first build has one mark for each parameter list. -/
private theorem first_marks {l : Loaded}
    (origins : Completion.ScopeOrigins l.program l.prelude l.root s) :
    s.indexed.val.length = l.program.patterns.val.length := by
  obtain ⟨_,_,first,last,_,start,_,_,_,path,_,_,index,_⟩ := origins
  rw [index,← start.flags]
  cases root : l.root with
  | none =>
    rw [root] at path
    cases path
    rfl
  | some i =>
    rw [root] at path
    obtain ⟨_,_,path⟩ := path
    exact stable_size path

/-- The index of an accepted program, from the facts of the stages. -/
theorem tallies_of (facts : Standings) : Tallies := by
  intro t cap profile ops policy table fit legal a call verdict ready
  have actions := Expansion.ParserJobs.source_parser_actions
  have read := (Route.entry call legal).1
  obtain ⟨_,_,l,b,_,_,_,load,pass,ok,pub,root,_,_,_,check⟩ := Access.source_entry call verdict
  obtain ⟨_,_,_,_,eq,_⟩ := Route.on_root pub ok root
  have document : a.document = b.document := by rw [eq]
  have scopes : a.scopes = b.scopes := by rw [eq]
  rw [document] at read
  have input := passes_input fit legal read (by rw [← document]; exact load) pass ok
  obtain ⟨x,r,d,P⟩ := SourceRecording.passed actions input pass ok
  have clear := P.trace.clear
  obtain ⟨old,start⟩ := P.start
  have stand := facts l input x old start r P.run clear
  have state : Stamped l x r d b.program :=
    ⟨⟨input,P.start,P.run,clear,stand⟩,P.stamped⟩
  obtain ⟨w,heads,room⟩ := state.lists
  obtain ⟨_,_,_,_,_,_,_,_,_,settle,_⟩ := P.trace.stages
  have updates := Settlement.updates settle
  have marks := updated_marks updates
  have captures := (updates.tracks (.refl _)).captures
  obtain ⟨_,_,again,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (again.symm.trans start)
  have same := (SourceScheduledSettlement.opened start).1
  have slots := Schedule.identity_storage P.stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  have lists : l.program.patterns.val <+: b.program.patterns.val := by
    rw [← slots.2.2.1,← same]
    exact stand.patterns
  have known : Directory b.program r.scopes := by
    intro id
    have here := first.directory.grow lists id
    unfold Recorded at here ⊢
    rw [← marks,← captures] at here
    exact here
  have stamp := (Access.Placement.identity_stamp P.stamped).stable.fixed.length
  obtain ⟨even,found⟩ := completed_index P.covered stand.ground.captures known
    (by rw [stand.ground.levels,stamp,stand.stable.fixed.length])
    (by rw [marks,first_marks first.owners]; exact lists.length_le) heads room
  obtain ⟨_,shape,_⟩ := Access.admission_gate check
  have patterns : a.program.patterns = b.program.patterns := by rw [shape]
  have slight := first_slight first.owners
  obtain ⟨u,cover,whole⟩ := state.covered
  cases Result.ok_injective (cover.symm.trans P.covered)
  have older : ∀ y ∈ b.scopes.levels.val, ∃ z ∈ x.scopes.levels.val,
      z.occurrences = y.occurrences ∧ z.children = y.children := by
    intro y mem
    rw [show b.scopes.levels = r.scopes.levels by rw [whole.frame]] at mem
    have moved : Settlement.position y ∈ x.scopes.levels.val.map Settlement.position := by
      rw [← (updates.tracks (.refl _)).levels]
      exact List.mem_map_of_mem mem
    obtain ⟨z,was,eq⟩ := List.mem_map.mp moved
    have uses := congrArg scope.Level.occurrences eq
    have kids := congrArg scope.Level.children eq
    exact ⟨z,was,uses,kids⟩
  have nodes : l.program.nodes.val.length ≤ a.program.nodes.val.length := by
    have one := stand.nodes.length_le
    rw [same,slots.1] at one
    have two := congrArg List.length (Access.admission_gate check).1
    rw [List.length_append] at two
    omega
  have bodies : a.program.bodies.val.length = l.program.bodies.val.length := by
    rw [shape,← same]
    exact stamp.trans stand.stable.fixed.length
  have regions : b.scopes.regions = x.scopes.regions := by
    rw [show b.scopes.regions = r.scopes.regions by rw [whole.frame]]
    exact updated_regions updates
  rw [scopes]
  refine ⟨by rw [patterns]; exact Nat.le_of_eq even,found.grow (by rw [patterns]),?_,?_,?_⟩
  · intro y mem
    obtain ⟨z,was,uses,_⟩ := older y mem
    rw [← uses]
    exact (slight.uses z was).trans nodes
  · intro y mem
    obtain ⟨z,was,_,kids⟩ := older y mem
    rw [← kids,bodies]
    exact slight.children z was
  rw [regions,bodies]
  exact slight.regions

end RustM4.Configured.SourceEntering
