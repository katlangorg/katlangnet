import Proofs.M4.SourceSheetProgramsOrder
import Proofs.M4.RootComplete

/-! The written places of a worksheet. Every registered expression is one
of its tame nodes, and none of them is the target of an open declaration.
The levels of the prelude stay outermost. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 Ownership

variable {g h : graph.Graph} {k : graph.Name} {p : prelude.Prelude} {s r u v : scope.Scopes}
  {x : graph.Algorithm} {row : graph.Node} {c : Option Cast}

structure Placid (g : graph.Graph) (k : graph.Name) (p : prelude.Prelude) (s : scope.Scopes) :
    Prop where
  nodes : ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, Tame g k n
  sites : ∀ (n : Nat) r, s.sites.val[n]? = some (some r) → r.position ≠ .Open
  top : ∃ l, s.levels.val[p.owner.val]? = some l ∧ l.parent = none ∧ l.ingress = some .Prelude

/-- The task visits no open target. -/
def Shut : scope.Task → Prop
  | .Visit _ r => r.position ≠ .Open
  | _ => True

private theorem written_places {i rows} (wr : Written g i rows) : ∀ r ∈ rows, r.position ≠ .Open := by
  obtain ⟨_,_,_,left,right,_,_,weave,tail,rfl⟩ := wr
  have each : ∀ {j xs rs}, Consecutive i j xs rs → ∀ r ∈ rs, r.position ≠ .Open := by
    intro j xs rs run
    induction run with
    | endAt => simp
    | next _ ih =>
      intro r hit
      rcases List.mem_cons.mp hit with rfl|rest
      · exact fun bad => by cases bad
      exact ih r rest
  have before : ∀ {ns ms a b rs}, Woven g i ns ms a b rs → ∀ r ∈ rs, r.position ≠ .Open := by
    intro ns ms a b rs run
    induction run with
    | nil => simp
    | skip _ _ _ _ ih => exact ih
    | holder _ _ _ _ part _ ih =>
      intro r hit
      rcases List.mem_append.mp hit with hit|hit
      · rcases List.mem_append.mp hit with hit|hit
        · exact each part r hit
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
        exact fun bad => by cases bad
      exact ih r hit
  intro r hit
  rcases List.mem_append.mp hit with hit|hit
  · exact before weave r hit
  exact each tail r hit

private theorem never_open {e : graph.Term} {xs} (order : children g e = some xs) (n : graph.Node) :
    (n,Sum.inr walk.Position.Open) ∉ xs := by
  cases e
  case Dot a _ args _ =>
    cases args with
    | none => cases order; simp [tagged]
    | some r =>
      obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp order
      simp [tagged,arguments]
  all_goals first
    | (cases order; simp [tagged])
    | (obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp order; simp [tagged,arguments])

theorem Placid.step {y ts us} (way : Route g k x row c) (old : Phase g p s x k c u (y :: ts))
    (calm : Placid g k p u) (shut : ∀ z ∈ y :: ts, Shut z) (event : Event g p u ts y v us) :
    Placid g k p v ∧ ∀ z ∈ us, Shut z := by
  have rest : ∀ z ∈ ts, Shut z := fun z hit => shut z (List.mem_cons_of_mem _ hit)
  cases event with
  | shared | present | last => exact ⟨calm,rest⟩
  | @openLevel e a l outer t jobs slot placed registered =>
    have plain : Bundle g a.opens [] ∧ a.kind ≠ .Family := by
      generalize tasks : scope.Task.Enter e :: ts = js at old
      cases old with
      | start =>
        cases tasks
        cases Option.some.inj (way.body.symm.trans slot.body)
        exact ⟨way.opens,by rw [way.kind]; exact fun bad => by cases bad⟩
      | wait clause =>
        cases tasks
        obtain ⟨_,body,proc,_⟩ := way.inner _ clause
        cases Option.some.inj (body.symm.trans slot.body)
        exact ⟨proc.opens,by rw [proc.kind]; exact fun bad => by cases bad⟩
      | done _ _ _ _ calm' =>
        subst tasks
        cases calm' _ List.mem_cons_self
    obtain ⟨v',k',cs,_,_,levels,rows,tasks⟩ := registered.placed
    have inside : l ∈ u.levels.val := List.mem_of_getElem? slot.level
    have above : outer ∈ u.levels.val := List.mem_of_getElem? slot.ancestor
    refine ⟨⟨?_,by rw [registered.sites]; exact calm.sites,?_⟩,?_⟩
    · rw [levels]
      intro l' hit n mem
      rcases List.mem_or_eq_of_mem_set hit with hit|rfl
      · rcases List.mem_or_eq_of_mem_set hit with hit|rfl
        · exact calm.nodes l' hit n mem
        exact calm.nodes l inside n mem
      exact calm.nodes outer above n mem
    · obtain ⟨l0,at_,up,way'⟩ := calm.top
      have apart : e.body.val ≠ p.owner.val := by
        intro same
        rw [← same] at at_
        cases Option.some.inj (slot.level.symm.trans at_)
        rw [slot.unset] at way'
        cases way'
      rw [levels]
      by_cases same : (container u e).val = p.owner.val
      · have there := slot.ancestor
        rw [same] at there
        cases Option.some.inj (there.symm.trans at_)
        refine ⟨{outer with children := cs},?_,up,way'⟩
        rw [same]
        exact List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp at_).1)
      exact ⟨l0,by rw [List.getElem?_set_ne same,List.getElem?_set_ne apart]; exact at_,up,way'⟩
    · intro z hit
      rcases List.mem_append.mp hit with hit|hit
      · unfold adopted at tasks
        split at tasks
        · next fam => exact (plain.2 fam).elim
        obtain ⟨targets,opens,rfl⟩ := tasks
        obtain ⟨o,one,nil'⟩ := plain.1
        obtain ⟨o',two,rfl⟩ := opens
        cases Option.some.inj (one.symm.trans two)
        simp only [orderTasks,nil',List.map_nil,List.nil_append,List.mem_append,List.mem_filterMap,
          List.mem_map] at hit
        rcases hit with ⟨m,_,eq⟩|⟨r,mem,rfl⟩
        · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
          obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
          split at eq <;> cases eq
          trivial
        exact written_places rows r mem
      exact rest z hit
  | @occurrence n e l r t next read openSite here bound record =>
    have tame : Tame g k n := by
      generalize tasks : scope.Task.Visit n r :: ts = js at old
      cases old with
      | start | wait => cases tasks
      | done _ _ _ _ calm' =>
        subst tasks
        cases calm' _ List.mem_cons_self with
        | visit h => exact h
    obtain ⟨ns,eq,levels⟩ := record.levels
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · rw [levels]
      intro l' hit m mem
      rcases List.mem_or_eq_of_mem_set hit with hit|rfl
      · exact calm.nodes l' hit m mem
      simp only [eq] at mem
      rcases List.mem_append.mp mem with mem|mem
      · exact calm.nodes l (List.mem_of_getElem? here) m mem
      cases List.mem_singleton.mp mem
      exact tame
    · rw [record.sites]
      intro m r' hit
      by_cases same : n.val = m
      · subst same
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp openSite).1] at hit
        cases hit
        exact shut _ List.mem_cons_self
      rw [List.getElem?_set_ne same] at hit
      exact calm.sites m r' hit
    · obtain ⟨l0,at_,up,way'⟩ := calm.top
      rw [levels]
      by_cases same : r.owner.val = p.owner.val
      · rw [← same] at at_ ⊢
        cases Option.some.inj (here.symm.trans at_)
        exact ⟨_,List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1,up,way'⟩
      exact ⟨l0,(List.getElem?_set_ne same).trans at_,up,way'⟩
    · intro z hit
      rcases List.mem_cons.mp hit with rfl|hit
      · unfold continues at bound
        split at bound
        · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp bound
          unfold below
          split <;> trivial
        · cases bound
          trivial
      exact rest z hit
  | @child n e xs y' pos r i j read order index advance =>
    refine ⟨calm,?_⟩
    intro z hit
    rcases List.mem_cons.mp hit with rfl|hit
    · show pos ≠ .Open
      rintro rfl
      exact never_open order y' (List.mem_of_getElem? index)
    rcases List.mem_cons.mp hit with rfl|hit
    · trivial
    exact rest z hit

/-- The first scopes of a worksheet. -/
theorem Started.placid {l : Loaded} {m : budget.Meter} {a : Analysis} (begun : Started l m a)
    (root : l.root = some 0#usize) (way : Route l.program k x row c)
    (blank : ∃ u, l.program.patterns.val[0]? = some u ∧ u.val = []) :
    Placid l.program k l.prelude a.scopes := by
  obtain ⟨base,math,initial,entered,outer,start,_,_,_,path,_,_,_,_,sites,_,_,levels⟩ :=
    begun.look.owners
  rw [root] at path
  obtain ⟨x',body,path⟩ := path
  cases Option.some.inj (way.body.symm.trans body)
  have first : Placid l.program k l.prelude initial := by
    obtain ⟨l',u',v',_,_,_,none_,_,levels⟩ := start.levels
    refine ⟨?_,?_,?_⟩
    · rw [levels]
      intro l'' hit n mem
      rcases List.mem_or_eq_of_mem_set hit with hit|rfl
      · rcases List.mem_or_eq_of_mem_set hit with hit|rfl
        · cases List.eq_of_mem_replicate hit
          rw [none_] at mem
          cases mem
        simp only [none_] at mem
        cases mem
      simp only [none_] at mem
      cases mem
    · rw [start.sites]
      intro n r hit
      cases List.eq_of_mem_replicate (List.mem_of_getElem? hit)
    · have inside := (List.getElem?_eq_some_iff.mp outer.bindings.1).1
      rw [levels,List.getElem?_set_ne (fun same => outer.separate (UScalar.eq_of_val_eq same.symm)),
        List.getElem?_set_self (by simpa using inside)]
      exact ⟨_,rfl,rfl,rfl⟩
  have last : ∀ {js u ts}, Prefix l.program l.prelude initial js u ts →
      js = firstTask l.prelude 0#usize x → Phase l.program l.prelude initial x k c u ts ∧
        Placid l.program k l.prelude u ∧ ∀ z ∈ ts, Shut z := by
    intro js u ts path eq
    induction path with
    | refl => subst eq; exact ⟨.start,first,by simp [firstTask,Shut]⟩
    | next _ event ih =>
      obtain ⟨phase,calm,shut⟩ := ih
      have step := calm.step way phase shut event
      exact ⟨phase_step outer start way blank phase event,step.1,step.2⟩
  obtain ⟨_,calm,_⟩ := last path rfl
  refine ⟨?_,by rw [sites]; exact calm.sites,?_⟩
  · intro l' hit n mem
    obtain ⟨old,was,eq⟩ := partner levels l' hit
    rw [eq] at mem
    exact calm.nodes old was n mem
  · obtain ⟨l0,at_,up,way'⟩ := calm.top
    obtain ⟨l1,hit,eq⟩ := paired levels at_
    exact ⟨l1,hit,by rw [eq]; exact up,by rw [eq]; exact way'⟩

/-- Settlement adds no occurrence. -/
theorem Placid.settled (calm : Placid g k p s) (steps : Settlement.Updates r s) : Placid g k p r := by
  revert calm
  induction steps with
  | refl => exact id
  | promoted _ _ ih | excluded _ _ ih => exact fun h => ⟨(ih h).nodes,(ih h).sites,(ih h).top⟩
  | @flag s _ id old _ read ih =>
    intro h
    have prior := ih h
    refine ⟨?_,prior.sites,?_⟩
    · intro l' hit n mem
      simp only [locate,RustM3.write_val] at hit
      rcases List.mem_or_eq_of_mem_set hit with hit|rfl
      · exact prior.nodes l' hit n mem
      exact prior.nodes old (List.mem_of_getElem? read) n mem
    · obtain ⟨l0,at_,up,way⟩ := prior.top
      simp only [locate,RustM3.write_val]
      by_cases same : id.val = p.owner.val
      · rw [← same] at at_ ⊢
        cases Option.some.inj (read.symm.trans at_)
        exact ⟨_,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1,up,way⟩
      exact ⟨l0,(List.getElem?_set_ne same).trans at_,up,way⟩

/-- New bodies and new nodes of the final graph have no occurrences. -/
theorem Placid.completed (calm : Placid g k p r) (done : scope.Scopes.complete r h = .ok u) :
    Placid g k p u := by
  refine ⟨?_,?_,?_⟩
  · rw [completed_levels done]
    intro l hit n mem
    rcases List.mem_append.mp hit with hit|hit
    · exact calm.nodes l hit n mem
    cases List.eq_of_mem_replicate hit
    simp [vacant] at mem
  · rw [completed_sites done]
    intro n r' hit
    by_cases low : n < r.sites.val.length
    · rw [List.getElem?_append_left low] at hit
      exact calm.sites n r' hit
    rw [List.getElem?_append_right (by omega)] at hit
    cases List.eq_of_mem_replicate (List.mem_of_getElem? hit)
  · obtain ⟨l,at_,up,way⟩ := calm.top
    exact ⟨l,by rw [completed_levels done,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_,up,way⟩

end RustM4.Sheet.SourceSheetPrograms
