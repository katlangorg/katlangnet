import Proofs.M4.SourceSheetMovesParents

/-! Child positions are later in the forward list. When a fresh site
is attached, any previous visit to a child would have required the
current site to be present already. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

variable {o : Opening} {s : Settled o}
  {ns : graph.Node → Prop} {up : graph.Node → Option SourceImage.Discovery.Job}

open Ownership Configured.SourceSettling

private def Earlier (up : graph.Node → Option SourceImage.Discovery.Job)
    (u : scope.Scopes) (n : graph.Node) := ∀ j, up n = some (.row j) → Seen u j

private def Due (ns : graph.Node → Prop) (up : graph.Node → Option SourceImage.Discovery.Job)
    (u : scope.Scopes) : scope.Task → Prop
  | .Visit n _ => ns n ∧ Earlier up u n
  | .Children n _ _ => ns n ∧ Seen u n
  | .Enter _ => True

private def Past (b : graph.Graph) (ns : graph.Node → Prop) (up : graph.Node → Option SourceImage.Discovery.Job)
    (u : scope.Scopes) :=
  ∀ l ∈ u.levels.val, InOrder b l.occurrences.val ∧
    ∀ n ∈ l.occurrences.val, Seen u n ∧ Earlier up u n ∧ ns n

theorem inOrder_snoc (old : InOrder b xs) (new : ∀ i ∈ kids b n, i ∉ xs ++ [n]) :
    InOrder b (xs ++ [n]) := by
  intro pre j post eq
  cases post using List.reverseRecOn with
  | nil =>
    cases List.append_inj_left' eq rfl
    cases List.append_cancel_left eq
    exact new
  | append_singleton ys a =>
    rw [←List.cons_append,←List.append_assoc] at eq
    exact old pre j ys (List.append_inj_left' eq rfl)

private theorem advance {initial u v : scope.Scopes} {ts us y}
    (own : Parents o ns up)
    (phase : Phase o.l.program o.l.prelude initial o.x (Cast.key o.c 0#usize) o.c u (y :: ts))
    (ok : Past o.l.program ns up u) (jobs : ∀ task ∈ y :: ts, Due ns up u task)
    (event : Event o.l.program o.l.prelude u ts y v us) : Past o.l.program ns up v ∧
      ∀ z ∈ us, Due ns up v z := by
  have rest : ∀ z ∈ ts, Due ns up u z := fun z hit => jobs z (List.mem_cons_of_mem _ hit)
  have first := jobs _ List.mem_cons_self
  have later : ∀ z ∈ ts, (∀ n, Seen u n → Seen v n) → Due ns up v z := by
    intro z hit lift
    have old := rest z hit
    cases z with
    | Enter => trivial
    | Visit => exact ⟨old.1,fun j eq => lift j (old.2 j eq)⟩
    | Children => exact ⟨old.1,lift _ old.2⟩
  cases event with
  | shared | present | last => exact ⟨ok,rest⟩
  | @openLevel e a l outer t jobs slot _ reg =>
    obtain ⟨vs,k,cs,_,_,levels,rows,tasks⟩ := reg.placed
    have still : ∀ n, Seen u n → Seen v n := by unfold Seen; rw [reg.sites]; exact fun _ h => h
    have facts : Bundle o.l.program a.opens [] ∧ a.kind ≠ .Family ∧
        ∀ r ∈ vs.val, ns r.value ∧ up r.value = some (.body e.body) := by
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
        exact own.top
      | wait eq =>
        cases task
        obtain ⟨_,body,proc,_⟩ := (way o).inner _ eq
        cases Option.some.inj (slot.body.symm.trans body)
        obtain ⟨one,loose⟩ := inner eq
        refine ⟨one.opens,by rw [proc.kind]; nofun,?_⟩
        rw [written_single one loose rows]
        intro r hit
        cases List.mem_singleton.mp hit
        exact own.inner _ eq
      | done _ _ _ _ quiet =>
        rw [←task] at quiet
        cases quiet _ List.mem_cons_self
    constructor
    · intro l' hit
      rw [levels] at hit
      unfold Earlier Seen
      rw [reg.sites]
      rcases List.mem_or_eq_of_mem_set hit with hit|rfl
      · rcases List.mem_or_eq_of_mem_set hit with hit|rfl
        · exact ok _ hit
        exact ok l (List.mem_of_getElem? slot.level)
      exact ok outer (List.mem_of_getElem? slot.ancestor)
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
      obtain ⟨live,key⟩ := facts.2.2 _ mem
      exact ⟨live,fun _ e => by cases key.symm.trans e⟩
    exact later _ hit still
  | @occurrence n e l r t step _ vacant here cont record =>
    have init : ns n ∧ Earlier up u n := first
    have tame : Tame o.l.program (Cast.key o.c 0#usize) n := by
      generalize tasks : scope.Task.Visit n r :: ts = js at phase
      cases phase with
      | start | wait => cases tasks
      | done _ _ _ _ calm =>
        subst tasks
        cases calm _ List.mem_cons_self with
        | visit h => exact h
    have absent : ¬Seen u n := by rintro ⟨_,get⟩; rw [vacant] at get; cases get
    have still : ∀ m, Seen u m → Seen v m := by
      rintro m ⟨x,hit⟩
      have ne : n.val ≠ m.val := fun same => by rw [←same,vacant] at hit; cases hit
      exact ⟨x,by rw [record.sites,List.getElem?_set_ne ne,hit]⟩
    have new : Seen v n := ⟨r,by rw [record.sites,List.getElem?_set_self
      (List.getElem?_eq_some_iff.mp vacant).choose]⟩
    have prev : ∀ l ∈ u.levels.val, ∀ i ∈ l.occurrences.val, Seen v i ∧ Earlier up v i ∧ ns i := by
      intro w hit i mem
      obtain ⟨seen,earlier,live⟩ := (ok w hit).2 i mem
      exact ⟨still i seen,fun j eq => still j (earlier _ eq),live⟩
    constructor
    · obtain ⟨vs,eq,levels⟩ := record.levels
      intro w hit
      rw [levels] at hit
      rcases List.mem_or_eq_of_mem_set hit with hit|rfl
      · exact ⟨(ok w hit).1,prev w hit⟩
      simp only [eq]
      have inside := List.mem_of_getElem? here
      refine ⟨inOrder_snoc (ok _ inside).1 ?_,?_⟩
      · intro i mem found
        have key := (own.step n init.1 tame i mem).2
        apply absent
        rcases List.mem_append.mp found with before|last
        · exact ((ok _ inside).2 _ before).2.1 n key
        cases List.mem_singleton.mp last
        exact init.2 _ key
      intro i mem
      rcases List.mem_append.mp mem with old|last
      · exact prev _ inside i old
      cases List.mem_singleton.mp last
      exact ⟨new,fun j key => still j (init.2 _ key),init.1⟩
    intro z hit
    rcases List.mem_cons.mp hit with rfl|hit
    · unfold continues at cont
      split at cont
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp cont
        unfold below; split <;> trivial
      cases cont
      exact ⟨init.1,new⟩
    exact later z hit still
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
    · have h : ns n ∧ Seen u n := first
      have mem := List.mem_of_getElem? index
      have inside : x ∈ kids o.l.program n := by cases pos <;> exact child tame read order mem
      obtain ⟨live,key⟩ := own.step n h.1 tame _ inside
      refine ⟨live,?_⟩
      intro j eq
      cases key.symm.trans eq
      exact h.2
    rcases List.mem_cons.mp later with rfl|later
    · exact first
    exact rest _ later

private theorem past (s : Settled o) (own : Parents o ns up) : ∀ l ∈ s.u.levels.val,
    InOrder o.l.program l.occurrences.val ∧ ∀ n ∈ l.occurrences.val, ns n := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  obtain ⟨_,_,initial,_,outer,start,_,_,_,path,_,_,_,_,_,_,_,pairs⟩ := o.start.look.owners
  rw [load.root] at path
  obtain ⟨_,get,path⟩ := path
  cases Option.some.inj (get.symm.trans (way o).body)
  have init : Past o.l.program ns up initial := by
    obtain ⟨_,_,_,_,_,_,empty,_,levels⟩ := start.levels
    intro l mem
    rw [levels] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem|rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem|rfl
      · cases List.eq_of_mem_replicate mem
        simp [InOrder,empty]
      simp [InOrder,empty]
    simp [InOrder,empty]
  have all : ∀ {u ts}, Prefix o.l.program o.l.prelude initial
      (firstTask o.l.prelude 0#usize o.x) u ts →
      Phase o.l.program o.l.prelude initial o.x (Cast.key o.c 0#usize) o.c u ts ∧
      Past o.l.program ns up u ∧ ∀ j ∈ ts, Due ns up u j := by
    intro u ts pre
    induction pre with
    | refl => exact ⟨.start,init,by simp [firstTask,Due]⟩
    | next _ ev ih =>
      exact ⟨phase_step outer start (way o) load.blank ih.1 ev,advance own ih.1 ih.2.1 ih.2.2 ev⟩
  intro l mem
  have found := List.mem_map_of_mem (f := Settlement.position) mem
  rw [(Settlement.tracks s.settle).levels] at found
  obtain ⟨v,prev,same⟩ := List.mem_map.mp found
  have oc := congrArg scope.Level.occurrences same
  change v.occurrences = l.occurrences at oc
  obtain ⟨j,at_,match_⟩ := partner pairs _ prev
  rw [←oc,match_]
  have ok := (all path).2.1 j at_
  exact ⟨ok.1,fun n hit => (ok.2 n hit).2.2⟩

theorem placed_live {s : Settled o} (own : Parents o ns up) (here : Placed s.u n) : ns n := by
  obtain ⟨l,hit,mem⟩ := here
  exact (past s own _ hit).2 _ mem

theorem ordered (s : Settled o) : ∀ l ∈ s.u.levels.val, InOrder o.l.program l.occurrences.val := by
  obtain ⟨_,_,own⟩ := (parents s).2
  exact fun l hit => (past s own l hit).1

theorem not_item {d : Cast} (at_ : o.c = some d) (here : Placed s.u n)
    (hit : j ∈ kids o.l.program n) : j ≠ d.item := by
  obtain ⟨_,_,own⟩ := (parents s).2
  obtain ⟨l,mem,inside⟩ := here
  have live := (past s own _ mem).2 _ inside
  have key := (own.step n live (s.order.2.2.2.2.nodes l mem n inside) _ hit).2
  rintro rfl
  cases key.symm.trans (own.inner _ at_).2

theorem row_ne {d : Cast} (s : Settled o) (at_ : o.c = some d) : o.row ≠ d.item := by
  obtain ⟨_,_,own⟩ := (parents s).2
  intro eq
  have root := own.top.2
  rw [eq,(own.inner _ at_).2] at root
  exact ((way o).inner _ at_).2.2.2.2.1 (by simpa using root)

end RustM4.Sheet.SourceSheetMoves
