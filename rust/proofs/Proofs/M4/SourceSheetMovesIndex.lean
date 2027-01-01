import Proofs.M4.SourceSheetMovesTree

/-! Indexed occurrences and their original sites. The proof follows
the enter, visit and child jobs, retaining the level index at which
each occurrence was appended. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

variable {o : Opening} {s : Settled o}

open Ownership

def Indexed (o : Opening) (u : scope.Scopes) : Prop :=
  ∀ (i : Nat) l, u.levels.val[i]? = some l → ∀ n ∈ l.occurrences.val,
    Owned o i n ∧ ∃ r, u.sites.val[n.val]? = some (some r) ∧ r.owner.val = i

private def Due (o : Opening) : scope.Task → Prop
  | .Visit n r | .Children n r _ => Owned o r.owner.val n
  | .Enter _ => True

private theorem next {initial u v : scope.Scopes} {ts us y}
    (phase : Phase o.l.program o.l.prelude initial o.x (Cast.key o.c 0#usize) o.c u (y :: ts))
    (ok : Indexed o u) (jobs : ∀ task ∈ y :: ts, Due o task)
    (event : Event o.l.program o.l.prelude u ts y v us) : Indexed o v ∧ ∀ z ∈ us, Due o z := by
  have rest : ∀ z ∈ ts, Due o z := fun z hit => jobs z (List.mem_cons_of_mem _ hit)
  have first := jobs _ List.mem_cons_self
  cases event with
  | shared | present | last => exact ⟨ok,rest⟩
  | @openLevel e a l outer t jobs slot _ reg =>
    obtain ⟨vs,k,cs,_,_,levels,rows,tasks⟩ := reg.placed
    have facts : Bundle o.l.program a.opens [] ∧ a.kind ≠ .Family ∧
        ∀ r ∈ vs.val, Owned o e.body.val r.value := by
      generalize task : scope.Task.Enter e :: ts = todo at phase
      cases phase with
      | start =>
        cases task
        cases Option.some.inj (slot.body.symm.trans (way o).body)
        obtain ⟨one,loose⟩ := top o
        refine ⟨one.opens,by rw [(way o).kind]; nofun,?_⟩
        rw [written_single one loose rows]
        intro r hit
        cases List.mem_singleton.mp hit
        exact .top (outer_root o)
      | wait eq =>
        cases task
        obtain ⟨_,body,proc,_⟩ := (way o).inner _ eq
        cases Option.some.inj (slot.body.symm.trans body)
        obtain ⟨one,loose⟩ := inner eq
        refine ⟨one.opens,by rw [proc.kind]; nofun,?_⟩
        rw [written_single one loose rows]
        intro r hit
        cases List.mem_singleton.mp hit
        exact .inner eq
      | done _ _ _ _ quiet =>
        rw [←task] at quiet
        cases quiet _ List.mem_cons_self
    constructor
    · intro i l' read
      rw [levels,List.getElem?_set] at read
      rw [reg.sites]
      split at read
      · next eq =>
        split at read <;> cases read
        subst i
        exact ok _ outer slot.ancestor
      rw [List.getElem?_set] at read
      split at read
      · next eq =>
        split at read <;> cases read
        subst i
        exact ok _ l slot.level
      exact ok _ _ read
    intro z hit
    rcases List.mem_append.mp hit with hit|hit
    · unfold adopted at tasks
      split at tasks
      · next fam => exact (facts.2.1 fam).elim
      obtain ⟨_,opens,rfl⟩ := tasks
      obtain ⟨_,get,nil⟩ := facts.1
      obtain ⟨_,look,rfl⟩ := opens
      cases Option.some.inj (get.symm.trans look)
      simp only [orderTasks,nil,List.map_nil,List.nil_append,List.mem_append,List.mem_filterMap,
        List.mem_map] at hit
      rcases hit with ⟨_,_,eq⟩|⟨r,mem,rfl⟩
      · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
        obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
        split at eq <;> cases eq
        trivial
      exact facts.2.2 _ mem
    exact rest _ hit
  | @occurrence n e l r t step _ vacant here cont record =>
    obtain ⟨ns,eq,levels⟩ := record.levels
    constructor
    · intro i l' read m mem
      have prior : ∀ w, u.levels.val[i]? = some w → m ∈ w.occurrences.val →
          Owned o i m ∧ ∃ x, v.sites.val[m.val]? = some (some x) ∧ x.owner.val = i := by
        intro w hit inside
        obtain ⟨own,x,get,owner⟩ := ok _ _ hit _ inside
        have ne : n.val ≠ m.val := fun same => by rw [←same,vacant] at get; cases get
        exact ⟨own,x,by rw [record.sites,List.getElem?_set_ne ne,get],owner⟩
      rw [levels,List.getElem?_set] at read
      split at read
      · next same =>
        split at read <;> cases read
        subst i
        simp only [eq] at mem
        rcases List.mem_append.mp mem with old|last
        · exact prior l here old
        cases List.mem_singleton.mp last
        exact ⟨first,r,by rw [record.sites,List.getElem?_set_self
          (List.getElem?_eq_some_iff.mp vacant).choose],rfl⟩
      exact prior _ read mem
    intro z hit
    rcases List.mem_cons.mp hit with rfl|later
    · unfold continues at cont
      split at cont
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp cont
        unfold below; split <;> trivial
      cases cont
      exact first
    exact rest _ later
  | @child n e cs x pos r i j read order index _ =>
    have tame : Tame o.l.program (Cast.key o.c 0#usize) n := by
      generalize tasks : scope.Task.Children n r i :: ts = js at phase
      cases phase with
      | start | wait => cases tasks
      | done _ _ _ _ calm =>
        subst tasks
        cases calm _ List.mem_cons_self with
        | children h => exact h
    refine ⟨ok,?_⟩
    intro z hit
    rcases List.mem_cons.mp hit with rfl|later
    · have h : Owned o r.owner.val n := first
      have mem := List.mem_of_getElem? index
      cases pos <;> exact h.below x (child tame read order mem)
    rcases List.mem_cons.mp later with rfl|later
    · exact first
    exact rest _ later

theorem indexed (s : Settled o) : Indexed o s.u := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  obtain ⟨_,_,initial,_,outer,start,_,_,_,path,_,_,_,_,sites,_,_,pairs⟩ := o.start.look.owners
  rw [load.root] at path
  obtain ⟨_,get,path⟩ := path
  cases Option.some.inj (get.symm.trans (way o).body)
  have init : Indexed o initial := by
    obtain ⟨_,_,_,_,_,_,empty,_,levels⟩ := start.levels
    intro i l read n hit
    have mem := List.mem_of_getElem? read
    rw [levels] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem|rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem|rfl
      · cases List.eq_of_mem_replicate mem
        rw [empty] at hit
        cases hit
      simp only [empty] at hit
      cases hit
    simp only [empty] at hit
    cases hit
  have all : ∀ {u ts}, Prefix o.l.program o.l.prelude initial
      (firstTask o.l.prelude 0#usize o.x) u ts →
      Phase o.l.program o.l.prelude initial o.x (Cast.key o.c 0#usize) o.c u ts ∧
      Indexed o u ∧ ∀ j ∈ ts, Due o j := by
    intro u ts pre
    induction pre with
    | refl => exact ⟨.start,init,by simp [firstTask,Due]⟩
    | next _ ev ih =>
      exact ⟨phase_step outer start (way o) load.blank ih.1 ev,next ih.1 ih.2.1 ih.2.2 ev⟩
  have tr := Settlement.tracks s.settle
  intro i l read n mem
  have eq := congrArg (fun ls => ls[i]?) tr.levels
  simp only [List.getElem?_map,read,Option.map_some] at eq
  obtain ⟨v,prev,same⟩ := Option.map_eq_some_iff.mp eq.symm
  have oc := congrArg scope.Level.occurrences same
  change v.occurrences = l.occurrences at oc
  obtain ⟨j,at_,match_⟩ := paired pairs.flip prev
  rw [←oc,match_] at mem
  rw [tr.sites,sites]
  exact (all path).2.1 _ _ at_ _ mem

end RustM4.Sheet.SourceSheetMoves
