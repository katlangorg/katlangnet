import Proofs.M4.SourceScheduledChecksTargets
import Proofs.M4.RootSettle

/-! The scope builder lists only stored bodies: as the children of a level
and as the container of a recorded expression. Settlement keeps both. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas.Std katlang_kernel Ownership

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}

/-- A level is entered through a stored declaration or expression. -/
def Seat (g : graph.Graph) : Option scope.Ingress → Prop
  | some (.Member m) => m.val < g.members.val.length
  | some (.Block n) => n.val < g.nodes.val.length
  | some (.Inline n) => n.val < g.nodes.val.length
  | _ => True

/-- What the scopes name is stored. -/
structure Homes (g : graph.Graph) (s : scope.Scopes) : Prop where
  children : ∀ l ∈ s.levels.val, ∀ c ∈ l.children.val, c.val < g.bodies.val.length
  sites : ∀ (n : Nat) r, s.sites.val[n]? = some (some r) →
    r.container.val < g.bodies.val.length
  seats : ∀ l ∈ s.levels.val, Seat g l.ingress
  owners : ∀ (n : Nat) r, s.sites.val[n]? = some (some r) → r.owner.val < s.levels.val.length

private def Rooted (g : graph.Graph) : scope.Task → Prop
  | .Enter e => Seat g (some e.ingress)
  | .Visit _ r => r.container.val < g.bodies.val.length
  | .Children _ r _ => r.container.val < g.bodies.val.length

private theorem sequence {owner : graph.Instance} {i xs rows}
    (run : Consecutive owner i xs rows) : ∀ r ∈ rows, r.container = owner := by
  induction run with
  | endAt => simp
  | next _ ih =>
    intro r hit
    rcases List.mem_cons.mp hit with rfl | rest
    · rfl
    exact ih r rest

private theorem woven {owner : graph.Instance} {nodes ms i j rows}
    (low : owner.val < g.bodies.val.length) (w : Woven g owner nodes ms i j rows) :
    ∀ r ∈ rows, r.container.val < g.bodies.val.length := by
  induction w with
  | nil => simp
  | skip _ _ _ _ ih => exact ih
  | holder _ body _ _ part _ ih =>
    intro r hit
    rcases List.mem_append.mp hit with front | rest
    · rcases List.mem_append.mp front with before | side
      · rw [sequence part r before]
        exact low
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp side
      exact (List.getElem?_eq_some_iff.mp body).choose
    exact ih r rest

private theorem rows {owner : graph.Instance} {xs} (w : Written g owner xs) :
    ∀ r ∈ xs, r.container.val < g.bodies.val.length := by
  obtain ⟨_,_,_,_,_,read,_,early,late,rfl⟩ := w
  have low := (List.getElem?_eq_some_iff.mp read).choose
  intro r hit
  rcases List.mem_append.mp hit with one | two
  · exact woven low early r one
  rw [sequence late r two]
  exact low

private theorem queued {e : scope.Entry} {a xs work} (low : e.body.val < g.bodies.val.length)
    (w : Written g e.body xs) (new : adopted g e xs a work) : ∀ x ∈ work, Rooted g x := by
  intro x hit
  unfold adopted at new
  split at new
  · obtain ⟨len,each⟩ := new
    obtain ⟨j,atX⟩ := List.mem_iff_getElem?.mp hit
    have less : j < a.arms.val.length := len ▸ (List.getElem?_eq_some_iff.mp atX).choose
    have cap := less.trans_le a.arms.property
    obtain ⟨k,rfl⟩ : ∃ k : Usize, k.val = j := ⟨Usize.ofNatCore j (by
      simp [Usize.max,Usize.numBits] at cap ⊢
      omega),rfl⟩
    cases Option.some.inj (atX.symm.trans (each k _ (List.getElem?_eq_getElem less)))
    trivial
  obtain ⟨targets,_,rfl⟩ := new
  rcases List.mem_append.mp hit with front | row
  · rcases List.mem_append.mp front with head | prop
    · obtain ⟨n,_,rfl⟩ := List.mem_map.mp head
      exact low
    obtain ⟨m,_,made⟩ := List.mem_filterMap.mp prop
    obtain ⟨_,declared,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
    split at made
    · cases made
    cases Option.some.inj made
    exact (List.getElem?_eq_some_iff.mp declared).choose
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp row
  exact rows w r mem

private theorem advance {x ts u us} (old : Homes g s) (due : ∀ y ∈ x :: ts, Rooted g y)
    (event : Event g p s ts x u us) : Homes g u ∧ ∀ y ∈ us, Rooted g y := by
  have first := due x List.mem_cons_self
  have rest : ∀ y ∈ ts, Rooted g y := fun y hit => due y (List.mem_cons_of_mem _ hit)
  cases event with
  | shared | present | last => exact ⟨old,rest⟩
  | @openLevel e a l outer _ jobs slot _ registered =>
    obtain ⟨v,w,cs,_,more,levels,written,work⟩ := registered.placed
    have low := (List.getElem?_eq_some_iff.mp slot.body).choose
    refine ⟨⟨?_,by rw [registered.sites]; exact old.sites,?_,by
      rw [registered.sites,levels,List.length_set,List.length_set]; exact old.owners⟩,?_⟩
    · intro l' mem c hit
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
        · exact old.children l' mem c hit
        exact old.children l (List.mem_of_getElem? slot.level) c hit
      change c ∈ cs.val at hit
      rw [more] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact old.children outer (List.mem_of_getElem? slot.ancestor) c hit
      cases List.mem_singleton.mp hit
      exact low
    · intro l' mem
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
        · exact old.seats l' mem
        exact first
      exact old.seats outer (List.mem_of_getElem? slot.ancestor)
    intro y hit
    rcases List.mem_append.mp hit with new | hit
    · exact queued low written work y new
    exact rest y hit
  | @occurrence n e l r _ next read free here bound record =>
    obtain ⟨v,_,levels⟩ := record.levels
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
    · intro l' mem c hit
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact old.children l' mem c hit
      exact old.children l (List.mem_of_getElem? here) c hit
    · intro m r' atM
      rw [record.sites] at atM
      by_cases same : n.val = m
      · subst same
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp free).choose] at atM
        cases Option.some.inj (Option.some.inj atM)
        exact first
      rw [List.getElem?_set_ne same] at atM
      exact old.sites m r' atM
    · intro l' mem
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact old.seats l' mem
      exact old.seats l (List.mem_of_getElem? here)
    · intro m r' atM
      rw [levels,List.length_set]
      rw [record.sites] at atM
      by_cases same : n.val = m
      · subst same
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp free).choose] at atM
        cases Option.some.inj (Option.some.inj atM)
        exact (List.getElem?_eq_some_iff.mp here).choose
      rw [List.getElem?_set_ne same] at atM
      exact old.owners m r' atM
    intro y hit
    rcases List.mem_cons.mp hit with rfl | hit
    · unfold continues at bound
      split at bound
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp bound
        have low := (List.getElem?_eq_some_iff.mp read).choose
        unfold below
        split <;> exact low
      cases Option.some.inj bound
      exact first
    exact rest y hit
  | child =>
    refine ⟨old,?_⟩
    intro y hit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact first
    rcases List.mem_cons.mp hit with rfl | hit
    · exact first
    exact rest y hit

private theorem along {xs ts} (start : Homes g s) (due : ∀ y ∈ xs, Rooted g y)
    (path : Prefix g p s xs t ts) : Homes g t ∧ ∀ y ∈ ts, Rooted g y := by
  induction path with
  | refl => exact ⟨start,due⟩
  | next _ event ih => exact advance ih.1 ih.2 event

/-- Every finished scope table names stored bodies. -/
theorem homes {entry} (source : Completion.ScopeOrigins g p entry s) : Homes g s := by
  obtain ⟨base,math,start,last,_,fresh,_,_,_,history,_,_,_,_,sites,_,_,flags⟩ := source
  have before : Homes g start := by
    obtain ⟨l,u,v,_,_,free,_,none,levels⟩ := fresh.levels
    refine ⟨?_,?_,?_,fun n r read => by
      rw [fresh.sites] at read
      cases List.eq_of_mem_replicate (List.mem_of_getElem? read)⟩
    · intro l' mem c hit
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
        · cases List.eq_of_mem_replicate mem
          simp [none] at hit
        simp [none] at hit
      simp [none] at hit
    · intro n r read
      rw [fresh.sites] at read
      cases List.eq_of_mem_replicate (List.mem_of_getElem? read)
    intro l' mem
    rw [levels] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · cases List.eq_of_mem_replicate mem
        rw [free]
        trivial
      trivial
    trivial
  have after : Homes g last := by
    cases entry with
    | none =>
      change last = start at history
      rw [history]
      exact before
    | some i =>
      obtain ⟨a,_,path⟩ := history
      refine (along before (fun y hit => ?_) path).1
      cases List.mem_singleton.mp hit
      trivial
  refine ⟨?_,by rw [sites]; exact after.sites,?_,by rw [sites,← flags.length_eq]; exact after.owners⟩
  · intro l mem c hit
    obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp mem
    have one := (List.forall₂_iff_get.mp flags).2 i (by rw [flags.length_eq]; exact low) low
    simp only [List.get_eq_getElem] at one
    rw [one] at hit
    exact after.children _ (List.getElem_mem _) c hit
  intro l mem
  obtain ⟨i,low,rfl⟩ := List.mem_iff_getElem.mp mem
  have low' : i < last.levels.val.length := by rw [flags.length_eq]; exact low
  have one := (List.forall₂_iff_get.mp flags).2 i low' low
  simp only [List.get_eq_getElem] at one
  have seat := after.seats _ (List.getElem_mem low')
  rw [one]
  exact seat

/-- A settlement moves no child and no recorded expression. -/
theorem Homes.settled (h : Homes g s) (track : Settlement.Tracks t s) : Homes g t := by
  have earlier : ∀ l ∈ t.levels.val, ∃ u ∈ s.levels.val, Settlement.position u = Settlement.position l := by
    intro l mem
    have map : Settlement.position l ∈ t.levels.val.map Settlement.position :=
      List.mem_map_of_mem mem
    rw [track.levels] at map
    exact List.mem_map.mp map
  refine ⟨?_,by rw [track.sites]; exact h.sites,?_,by rw [track.sites,track.length]; exact h.owners⟩
  · intro l mem c hit
    obtain ⟨u,old,same⟩ := earlier l mem
    have equal : (Settlement.position u).children = (Settlement.position l).children := by rw [same]
    change u.children = l.children at equal
    exact h.children u old c (equal ▸ hit)
  intro l mem
  obtain ⟨u,old,same⟩ := earlier l mem
  have equal : (Settlement.position u).ingress = (Settlement.position l).ingress := by rw [same]
  change u.ingress = l.ingress at equal
  exact equal ▸ h.seats u old

end RustM4.Configured.SourceScheduledReports
