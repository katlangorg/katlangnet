import Proofs.M4.SourceSheetMovesReporting

/-! Any level with member ingress was entered while the root was
waiting for its single private declaration. This concerns all levels,
independently of the completion iterator. -/

namespace RustM4.Sheet.SourceSheetMoves.Emission

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Access.Root reports.formation

variable {o : Opening} {a : Settled o} {q : Edited o} {id : graph.Instance}
  {d v : reports.Reports} {g : graph.Graph} {sel : signature.Selection}
  {f : Formation} {job : completion.Event} {n : graph.Node}

open Ownership

private def Plain (o : Opening) (l : scope.Level) :=
  ∀ m, l.ingress = some (.Member m) → ∃ d, o.c = some d ∧ m = d.member

private theorem next {initial u v : scope.Scopes} {ts us y}
    (phase : Phase o.l.program o.l.prelude initial o.x (Cast.key o.c 0#usize) o.c u (y :: ts))
    (ok : ∀ l ∈ u.levels.val, Plain o l)
    (event : Event o.l.program o.l.prelude u ts y v us) : ∀ l ∈ v.levels.val, Plain o l := by
  cases event with
  | @openLevel e x l outer t jobs slot _ reg =>
    obtain ⟨_,_,_,_,_,levels,_⟩ := reg.placed
    intro w hit
    rw [levels] at hit
    rcases List.mem_or_eq_of_mem_set hit with mem|rfl
    · rcases List.mem_or_eq_of_mem_set mem with prev|rfl
      · exact ok _ prev
      generalize task : scope.Task.Enter e :: ts = todo at phase
      cases phase with
      | start => cases task; intro m eq; cases eq
      | wait eq =>
        cases task
        intro m same
        cases same
        exact ⟨_,eq,rfl⟩
      | done _ _ _ _ quiet =>
        rw [←task] at quiet
        cases quiet _ List.mem_cons_self
    exact ok outer (List.mem_of_getElem? slot.ancestor)
  | @occurrence n e l r t step _ vacant here cont record =>
    obtain ⟨_,_,levels⟩ := record.levels
    intro w hit
    rw [levels] at hit
    rcases List.mem_or_eq_of_mem_set hit with mem|rfl
    · exact ok _ mem
    exact ok l (List.mem_of_getElem? here)
  | _ => exact ok

private theorem plain (a : Settled o) : ∀ l ∈ a.u.levels.val, Plain o l := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  obtain ⟨_,_,initial,_,outer,start,_,_,_,path,_,_,_,_,_,_,_,pairs⟩ := o.start.look.owners
  rw [load.root] at path
  obtain ⟨_,get,path⟩ := path
  cases Option.some.inj (get.symm.trans (way o).body)
  have init : ∀ l ∈ initial.levels.val, Plain o l := by
    obtain ⟨_,_,_,_,_,off,_,_,levels⟩ := start.levels
    intro l mem
    rw [levels] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem|rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem|rfl
      · cases List.eq_of_mem_replicate mem
        simp [Plain,off]
      intro m eq; cases eq
    intro m eq; cases eq
  have all : ∀ {u ts}, Prefix o.l.program o.l.prelude initial
      (firstTask o.l.prelude 0#usize o.x) u ts →
      Phase o.l.program o.l.prelude initial o.x (Cast.key o.c 0#usize) o.c u ts ∧
        ∀ l ∈ u.levels.val, Plain o l := by
    intro u ts pre
    induction pre with
    | refl => exact ⟨.start,init⟩
    | next _ ev ih =>
      exact ⟨phase_step outer start (way o) load.blank ih.1 ev,next ih.1 ih.2 ev⟩
  intro l mem
  have hit := List.mem_map_of_mem (f := Settlement.position) mem
  rw [(Settlement.tracks a.settle).levels] at hit
  obtain ⟨j,at_,same⟩ := List.mem_map.mp hit
  obtain ⟨w,entered,eq⟩ := partner pairs j at_
  have ingress := congrArg scope.Level.ingress same
  change j.ingress = l.ingress at ingress
  rw [eq] at ingress
  exact fun m get => (all path).2 w entered m (ingress.trans get)

theorem marker {l m p} (get : q.u.levels.val[id.val]? = some l)
    (way : l.ingress = some (.Member m)) (read : graph.Graph.property q.z m = .ok p) :
    p.marker = none := by
  obtain ⟨c,eq,rfl⟩ := plain q.toSettled _ (List.mem_of_getElem? get) _ way
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have scene := load.scene
  rw [eq] at scene
  generalize o.p.worksheet = w at scene
  cases scene with
  | call _ _ clause =>
    have same := (q.toDetected.kept.stable.trans q.toPicked.lists.spine.stable).trans q.kept.stable
    simp [graph.Graph.property,fetch,same.members,clause.member] at read
    subst p
    exact clause.mark

end RustM4.Sheet.SourceSheetMoves.Emission
