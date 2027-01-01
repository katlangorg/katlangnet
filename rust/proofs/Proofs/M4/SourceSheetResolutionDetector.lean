import Proofs.M4.SourceSheetResolutionMoves
import Proofs.M4.SourceLocatingCopies

/-! No operation under a worksheet row is in an open. In particular
the detector uses the ordinary parameter path even for a formal whose
spelling also occurs in the prelude. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

section
open Ownership

private def Local : scope.Task → Prop
  | .Visit _ r | .Children _ r _ => r.in_open = false
  | .Enter _ => True

private def LocalSites (s : scope.Scopes) : Prop :=
  ∀ (i : Nat) r, s.sites.val[i]? = some (some r) → r.in_open = false

private theorem localStep {g k p s x row c u v y ts us}
    (way : Route g k x row c) (before : Phase g p s x k c u (y :: ts))
    (ok : LocalSites u) (jobs : ∀ task ∈ y :: ts, Local task) (ev : Event g p u ts y v us) :
    LocalSites v ∧ ∀ task ∈ us, Local task := by
  have rest : ∀ z ∈ ts, Local z := fun z hit => jobs z (List.mem_cons_of_mem _ hit)
  have first := jobs _ List.mem_cons_self
  cases ev with
  | shared | present | last => exact ⟨ok,rest⟩
  | @openLevel e a _ _ _ _ slot _ enrolled =>
    have plain : Bundle g a.opens [] ∧ a.kind ≠ .Family := by
      generalize task : scope.Task.Enter e :: ts = todo at before
      cases before with
      | start =>
        cases task
        cases Option.some.inj (way.body.symm.trans slot.body)
        exact ⟨way.opens,by rw [way.kind]; nofun⟩
      | wait eq =>
        cases task
        obtain ⟨_,body,proc,_⟩ := way.inner _ eq
        cases Option.some.inj (body.symm.trans slot.body)
        exact ⟨proc.opens,by rw [proc.kind]; nofun⟩
      | done _ _ _ _ quiet =>
        rw [←task] at quiet
        cases quiet _ List.mem_cons_self
    refine ⟨by unfold LocalSites; rw [enrolled.sites]; exact ok,?_⟩
    obtain ⟨_,_,_,_,_,_,_,tasks⟩ := enrolled.placed
    unfold adopted at tasks
    split at tasks
    · next fam => exact (plain.2 fam).elim
    obtain ⟨_,⟨_,look,rfl⟩,rfl⟩ := tasks
    obtain ⟨_,read,nil⟩ := plain.1
    cases Option.some.inj (look.symm.trans read)
    intro z hit
    simp only [orderTasks,nil,List.map_nil,List.nil_append,List.mem_append,List.mem_filterMap,
      List.mem_map] at hit
    rcases hit with (⟨m,_,eq⟩|⟨_,_,rfl⟩)|later
    · obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp eq
      split at eq <;> cases eq
      trivial
    · rfl
    exact rest _ later
  | @occurrence n e l r t next _ vacant _ step record =>
    constructor
    · intro i edge get
      rw [record.sites] at get
      by_cases eq : n.val = i
      · subst i
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp vacant).1] at get
        cases get
        exact first
      rw [List.getElem?_set_ne eq] at get
      exact ok i edge get
    intro z hit
    rcases List.mem_cons.mp hit with rfl|later
    · unfold continues at step
      split at step
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp step
        unfold below; split <;> trivial
      cases step
      exact first
    exact rest z later
  | child =>
    refine ⟨ok,?_⟩
    intro z hit
    rcases List.mem_cons.mp hit with rfl|later
    · exact first
    rcases List.mem_cons.mp later with rfl|later
    · exact first
    exact rest z later

variable {o : Opening}

theorem Settled.localSites (a : Settled o) :
    ∀ (i : Nat) r, a.u.sites.val[i]? = some (some r) → r.in_open = false := by
  rw [(Settlement.tracks a.settle).sites]
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have way := load.scene.route (k := Cast.key o.c 0#usize) (by intro _ eq; rw [eq]; rfl)
  obtain ⟨_,_,initial,_,outer,start,_,_,_,path,_,_,_,_,sites,_⟩ := o.start.look.owners
  rw [load.root] at path
  obtain ⟨_,get,path⟩ := path
  cases Option.some.inj (get.symm.trans way.body)
  have all : ∀ {s ts}, Prefix o.l.program o.l.prelude initial
      (firstTask o.l.prelude 0#usize o.x) s ts →
      Phase o.l.program o.l.prelude initial o.x (Cast.key o.c 0#usize) o.c s ts ∧
      LocalSites s ∧ ∀ j ∈ ts, Local j := by
    intro s ts pre
    induction pre with
    | refl =>
      refine ⟨.start,?_,by simp [firstTask,Local]⟩
      intro i r at_
      rw [start.sites] at at_
      cases List.eq_of_mem_replicate (List.mem_of_getElem? at_)
    | next _ ev ih =>
      exact ⟨phase_step outer start way load.blank ih.1 ev,
        localStep way ih.1 ih.2.1 ih.2.2 ev⟩
  rw [sites]
  exact (all path).2.1

end

open Configured.SourceLocating

variable {o : Opening} {a : Settled o} {q : Detected o} {u : Move}
  {m v : overlay.Map} {g h : graph.Graph} {i j : graph.Node}

theorem Written.later (w : Written m i j) (along : Origins m v) : Written v i j := by
  obtain ⟨p,get,way⟩ := w
  obtain ⟨x,hit,origin⟩ := along _ _ get
  exact ⟨x,hit,origin.trans way⟩

theorem Detected.initial (q : Detected o) {x} (get : o.l.program.nodes.val[i.val]? = some x) :
    Written q.empty i i := by
  obtain ⟨_,again,place⟩ := Configured.fresh_map o.s.program o.start.fields.map
  cases Result.ok_injective (again.symm.trans q.extendMap)
  have init := o.start.fields.map
  have none : o.s.map.places.val = [] := by
    unfold overlay.Map.empty at init
    obtain ⟨_,_,init⟩ := returned init
    rw [←Result.ok_injective init]
    rfl
  rw [←o.start.fields.table] at get
  exact ⟨_,place.fresh i (by simp [none]) (List.getElem?_eq_some_iff.mp get).1,rfl⟩

private theorem fromNode {term x} (get : g.nodes.val[i.val]? = some x)
    (w : Written m i i) (run : overlay.Map.from m g i term = .ok (j,v,h)) :
    Written v j i ∧ h.nodes.val[j.val]? = some {x with term} := by
  obtain ⟨p,hit,origin⟩ := w
  simp only [overlay.Map.from,graph.Graph.expr,overlay.Map.at,fetch,deref_val,get,hit,bind_ok] at run
  obtain ⟨_,push,run⟩ := returned run
  obtain ⟨_,associate,run⟩ := returned run
  obtain ⟨_,stamp,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨_,_,_,_,read,_,_,eq⟩ := associated associate
  refine ⟨Written.later ⟨_,read,eq.trans origin⟩ (stamped stamp).2.origins,?_⟩
  simp only [Host.pushedAny push,alloc.vec.Vec.len_val,List.getElem?_concat_length]

theorem detector_direct {k n} (read : Reads g i k) (direct : Points a.f i (.Direct n))
    (m : overlay.Map) : overlay.Map.detector m g a.f a.u i = .ok (i,m,g) := by
  obtain ⟨_,get,form⟩ := read
  obtain ⟨_,hit,role⟩ := direct
  simp [overlay.Map.detector,overlay.Map.children,graph.Graph.expr,«structure».Facts.reference,
    fetch,get,form,hit,role]

theorem detector_formal {k b} (read : Reads g i k) (param : Points a.f i (.Parameter b))
    (m : overlay.Map) : overlay.Map.detector m g a.f a.u i = overlay.Map.from m g i (.Parameter k) := by
  obtain ⟨_,get,form⟩ := read
  obtain ⟨_,hit,role⟩ := param
  simp only [overlay.Map.detector,graph.Graph.expr,«structure».Facts.reference,scope.Scopes.site,
    fetch,deref_val,bind_ok,get,form,hit,role,↓reduceIte]
  cases site : a.u.sites.val[i.val]? with
  | none => simp
  | some edge =>
    cases edge with
    | none => simp
    | some e => simp [a.localSites _ _ site]

/-- A visit to the expression, with the old and new graph prefixes
and written origins on each side of the visit. No output term or role
is specified. -/
def Visit (q : Detected o) (i j : graph.Node) : Prop :=
  ∃ g m h v, Kept o.l.program g ∧ Origins q.empty m ∧
    overlay.Map.detector m g q.f q.u i = .ok (j,v,h) ∧ Kept h q.h ∧ Origins v q.map

theorem roles_of_visits (visits : ∀ i k, Reads o.l.program i k → Visit q i (u.node i)) :
    Roles q u := by
  constructor
  · intro n k member read role
    obtain ⟨before,map,after,last,one,first,run,two,final⟩ := visits n k read
    obtain ⟨x,get,form⟩ := read
    have now : Reads before n k := ⟨x,one.tables.1 _ _ get,form⟩
    rw [detector_direct (a := q.toSettled) now role] at run
    obtain ⟨eq,same⟩ := Prod.mk.inj (Result.ok_injective run)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    rw [←eq]
    exact ⟨((q.initial get).later first).later final,x,two.tables.1 _ _ (one.tables.1 _ _ get),form⟩
  intro n k body read role
  obtain ⟨before,map,after,last,one,first,run,two,final⟩ := visits n k read
  obtain ⟨x,get,form⟩ := read
  have now : Reads before n k := ⟨x,one.tables.1 _ _ get,form⟩
  rw [detector_formal (a := q.toSettled) now role] at run
  obtain ⟨origin,hit⟩ := fromNode (one.tables.1 _ _ get) ((q.initial get).later first) run
  exact ⟨origin.later final,_,two.tables.1 _ _ hit,rfl⟩

end RustM4.Sheet.SourceSheetResolution
