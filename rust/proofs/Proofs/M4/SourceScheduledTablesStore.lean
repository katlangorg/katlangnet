import Proofs.M4.IdleOffers
import Proofs.M4.SourceScheduledTablesReturns
import Proofs.Unicode

/-! Publish and count the enrolled bodies. Repeated names, lookups that
find an earlier member and entries already present only save space. One
visit costs at most the body's own properties and occurrences. -/

namespace RustM4.Configured.SourceScheduledTables

open Aeneas.Std katlang_kernel RustM2 Ownership

/-- An aligned index with at most `n` entries. -/
structure Filled {α : Type} (t : scope.Index α) (n : Nat) : Prop where
  aligned : Aligned t
  size : t.entries.val.length ≤ n

theorem Filled.weaken {α : Type} {t : scope.Index α} {n k : Nat} (h : Filled t n) (le : n ≤ k) :
    Filled t k := ⟨h.aligned,h.size.trans le⟩

theorem Filled.insert {α : Type} {t : scope.Index α} {n : Nat} (h : Filled t n)
    (room : n < Usize.max) (a b : Usize) (x : α) :
    ∃ fresh u, scope.Index.insert t a b x = .ok (fresh,u) ∧ Filled u (n+1) := by
  obtain ⟨fresh,u,run,ok,_,change⟩ := Ownership.insert h.aligned a b x (h.size.trans_lt room)
  refine ⟨fresh,u,run,ok,?_⟩
  have old := h.size
  cases fresh with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at change
    rw [change]
    omega
  | true =>
    simp only [↓reduceIte] at change
    rw [change.1,List.length_append,List.length_singleton]
    omega

/-- Name lookups return and select only stored members. -/
structure Lookups (g : graph.Graph) (s : scope.Scopes) : Prop where
  aligned : Aligned s.properties
  stored : ∀ i n m, Entry s.properties i n m → ∃ x, g.members.val[m.val]? = some x
  names : ∀ x ∈ g.members.val, x.name.val < g.names.words.val.length

/-- Tables after publishing `o` properties, counting `n` properties and
reading `k` expressions. -/
structure Stored (g : graph.Graph) (f : «structure».Facts) (o n k : Nat) : Prop where
  summaries : f.summaries.val.length = g.bodies.val.length
  offers : Idle.OfferSpace g f.offers o
  recovered : Filled f.recovered n
  offered : Filled f.offered n
  branches : Filled f.branch_names n
  candidates : Filled f.candidates k

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {i : graph.Instance}
  {a : graph.Algorithm} {l : scope.Level} {o n k : Nat}

theorem Stored.weaken {o' n' k' : Nat} (h : Stored g f o n k) (one : o ≤ o') (two : n ≤ n')
    (three : k ≤ k') : Stored g f o' n' k' :=
  ⟨h.summaries,h.offers.weaken one,h.recovered.weaken two,h.offered.weaken two,
    h.branches.weaken two,h.candidates.weaken three⟩

theorem Lookups.member (look : Lookups g s) (i : graph.Instance) (n : graph.Name) :
    ∃ hit, scope.Scopes.member s i n = .ok hit ∧
      ∀ m, hit = some m → ∃ x, g.members.val[m.val]? = some x := by
  obtain ⟨hit,get,found⟩ := indexed look.aligned i n
  cases hit with
  | none => exact ⟨none,by simp [scope.Scopes.member,get],by simp⟩
  | some m =>
    refine ⟨some m,by simp [scope.Scopes.member,get],?_⟩
    intro k eq
    cases Option.some.inj eq
    exact look.stored i n m ((found m).mp rfl)

theorem Lookups.exported (look : Lookups g s) (offered : Aligned f.offered)
    (i : graph.Instance) (n : graph.Name) :
    Halts («structure».Facts.public_member f g s i n) := by
  obtain ⟨hit,read,valid⟩ := look.member i n
  obtain ⟨other,found,_⟩ := indexed offered i n
  unfold «structure».Facts.public_member
  refine .after read ?_
  cases hit with
  | none => exact .value none
  | some m =>
    obtain ⟨x,get⟩ := valid m rfl
    refine .after ((Admit.property_iff ..).mpr get) ?_
    have offer : Halts (scope.Index.get f.offered i n) := ⟨other,found⟩
    repeat' halt_step

private theorem publishList (look : Lookups g s) {xs : List graph.Member}
    {it : Iter graph.Member} (pending : Rest it xs)
    (members : ∀ m ∈ xs, m.val < g.members.val.length) (h : Stored g f o n k)
    (room : o + xs.length ≤ Usize.max) :
    ∃ v, «structure».Facts.publish_loop it f g s i = .ok v ∧
      Stored g v (o + xs.length) n k := by
  induction xs generalizing it f o with
  | nil =>
    rw [«structure».Facts.publish_loop,exhausted pending,bind_ok]
    exact ⟨f,rfl,h⟩
  | cons m ms ih =>
    obtain ⟨next,get,left⟩ := RustM2.more pending
    have low := members m List.mem_cons_self
    have more : ∀ x ∈ ms, x.val < g.members.val.length :=
      fun x hit => members x (List.mem_cons_of_mem _ hit)
    have read := (Admit.property_iff g m _).mpr (List.getElem?_eq_getElem low)
    obtain ⟨hit,found⟩ := look.exported h.offered.aligned i (g.members.val[m.val]).name
    rw [List.length_cons] at room ⊢
    have rest {v} (ok : Stored g v (o+1) n k) :
        ∃ w, «structure».Facts.publish_loop next v g s i = .ok w ∧
          Stored g w (o + (ms.length + 1)) n k := by
      obtain ⟨w,run,done⟩ := ih left more ok (by omega)
      exact ⟨w,run,done.weaken (by omega) le_rfl le_rfl⟩
    rw [«structure».Facts.publish_loop,get,bind_ok]
    simp only [uncurry_apply_pair,read,bind_ok,found]
    cases hit with
    | none => exact rest (h.weaken (Nat.le_succ _) le_rfl le_rfl)
    | some first =>
      by_cases eq : first = m
      · obtain ⟨z,add,grown⟩ := h.offers.declare _ (look.names _ (List.getElem_mem low))
          (by omega) i
        simp only [ite_eq_left eq,add,bind_ok]
        exact rest {h with offers := grown}
      simp only [ite_eq_right eq]
      exact rest (h.weaken (Nat.le_succ _) le_rfl le_rfl)

theorem published (look : Lookups g s) (read : g.bodies.val[i.val]? = some a)
    (members : ∀ m ∈ a.properties.val, m.val < g.members.val.length) (h : Stored g f o n k)
    (room : o + a.properties.val.length ≤ Usize.max) :
    ∃ v, «structure».Facts.publish f g s i = .ok v ∧
      Stored g v (o + a.properties.val.length) n k := by
  simp only [«structure».Facts.publish,(Admit.body_iff ..).mpr read,core.slice.Slice.iter,bind_ok]
  exact publishList look (by simp [Rest]) members h room

private theorem recoverBack (look : Lookups g s) (ms : alloc.vec.Vec graph.Member)
    (members : ∀ m ∈ ms.val, m.val < g.members.val.length) : ∀ c (j : Usize), j.val = c →
    ∀ (f : «structure».Facts) n repeated, Filled f.recovered n → n + c ≤ Usize.max →
      ∃ t r, «structure».Facts.duplicates_loop0 f g s i ms repeated j =
        .ok ({f with recovered := t},i,r) ∧ Filled t (n + c) := by
  intro c
  induction c with
  | zero =>
    intro j zero f n repeated h _
    have stop : ¬ j > 0#usize := by
      change ¬ 0 < j.val
      omega
    rw [«structure».Facts.duplicates_loop0,ite_eq_right stop]
    exact ⟨f.recovered,repeated,rfl,h⟩
  | succ c ih =>
    intro j size f n repeated h room
    have go : j > 0#usize := by
      change 0 < j.val
      omega
    have back : (core.num.Usize.saturating_sub j 1#usize).val = c := by
      rw [RustM3.sub_val,size]
      rfl
    have rest {t} (ok : Filled t (n+1)) (r) :
        ∃ u r', «structure».Facts.duplicates_loop0 {f with recovered := t} g s i ms r
          (core.num.Usize.saturating_sub j 1#usize) = .ok ({f with recovered := u},i,r') ∧
            Filled u (n + (c + 1)) := by
      obtain ⟨u,r',run,done⟩ := ih _ back {f with recovered := t} (n+1) r ok (by omega)
      exact ⟨u,r',run,done.weaken (by omega)⟩
    rw [«structure».Facts.duplicates_loop0,ite_eq_left go]
    simp only [lift,bind_ok,fetch,deref_val]
    cases get : ms.val[(core.num.Usize.saturating_sub j 1#usize).val]? with
    | none => exact rest (h.weaken (Nat.le_succ _)) repeated
    | some m =>
      have low := members m (List.mem_of_getElem? get)
      have read := (Admit.property_iff g m _).mpr (List.getElem?_eq_getElem low)
      obtain ⟨hit,found,_⟩ := look.member i (g.members.val[m.val]).name
      simp only [read,bind_ok,found]
      cases hit with
      | none => exact rest (h.weaken (Nat.le_succ _)) repeated
      | some first =>
        by_cases same : first = m
        · simp only [same,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
          exact rest (h.weaken (Nat.le_succ _)) repeated
        obtain ⟨_,t,add,ok⟩ := h.insert (by omega) i (g.members.val[m.val]).name m
        have other : (first != m) = true := by simp [same]
        simp only [other,↓reduceIte,add,bind_ok]
        exact rest ok true

private theorem offerList {xs : List graph.Member} {it : Iter graph.Member} (pending : Rest it xs)
    (members : ∀ m ∈ xs, m.val < g.members.val.length) (h : Filled f.offered n)
    (room : n + xs.length ≤ Usize.max) :
    ∃ t, «structure».Facts.duplicates_loop1 it f g i = .ok {f with offered := t} ∧
      Filled t (n + xs.length) := by
  induction xs generalizing it f n with
  | nil =>
    rw [«structure».Facts.duplicates_loop1,exhausted pending,bind_ok]
    exact ⟨_,rfl,h⟩
  | cons m ms ih =>
    obtain ⟨next,get,left⟩ := RustM2.more pending
    have low := members m List.mem_cons_self
    have more : ∀ x ∈ ms, x.val < g.members.val.length :=
      fun x hit => members x (List.mem_cons_of_mem _ hit)
    have read := (Admit.property_iff g m _).mpr (List.getElem?_eq_getElem low)
    rw [List.length_cons] at room ⊢
    rw [«structure».Facts.duplicates_loop1,get,bind_ok]
    simp only [uncurry_apply_pair,read,bind_ok]
    cases (g.members.val[m.val]).public with
    | false =>
      obtain ⟨u,run,done⟩ := ih left more (h.weaken (Nat.le_succ n)) (by omega)
      exact ⟨u,run,done.weaken (by omega)⟩
    | true =>
      obtain ⟨_,t,add,ok⟩ := h.insert (by omega) i (g.members.val[m.val]).name m
      obtain ⟨u,run,done⟩ := ih (f := {f with offered := t}) left more ok (by omega)
      simp only [↓reduceIte,add,bind_ok]
      exact ⟨u,run,done.weaken (by omega)⟩

private theorem branchList {xs : List graph.Member} {it : Iter graph.Member} (pending : Rest it xs)
    (members : ∀ m ∈ xs, m.val < g.members.val.length) (h : Filled f.branch_names n)
    (room : n + xs.length ≤ Usize.max) :
    ∃ t, «structure».Facts.census_loop it f g i = .ok {f with branch_names := t} ∧
      Filled t (n + xs.length) := by
  induction xs generalizing it f n with
  | nil =>
    rw [«structure».Facts.census_loop,exhausted pending,bind_ok]
    exact ⟨_,rfl,h⟩
  | cons m ms ih =>
    obtain ⟨next,get,left⟩ := RustM2.more pending
    have low := members m List.mem_cons_self
    have read := (Admit.property_iff g m _).mpr (List.getElem?_eq_getElem low)
    rw [List.length_cons] at room ⊢
    obtain ⟨_,t,add,ok⟩ := h.insert (by omega) i (g.members.val[m.val]).name ()
    obtain ⟨u,run,done⟩ := ih (f := {f with branch_names := t}) left
      (fun x hit => members x (List.mem_cons_of_mem _ hit)) ok (by omega)
    rw [«structure».Facts.census_loop,get,bind_ok]
    simp only [uncurry_apply_pair,read,bind_ok,add]
    exact ⟨u,run,done.weaken (by omega)⟩

private theorem readList {xs : List graph.Node} {it : Iter graph.Node} (pending : Rest it xs)
    (uses : ∀ x ∈ xs, x.val < g.nodes.val.length) (h : Filled f.candidates n)
    (room : n + xs.length ≤ Usize.max) :
    ∃ t, «structure».Facts.collect_candidates_loop it f g s i = .ok {f with candidates := t} ∧
      Filled t (n + xs.length) := by
  induction xs generalizing it f n with
  | nil =>
    rw [«structure».Facts.collect_candidates_loop,exhausted pending,bind_ok]
    exact ⟨_,rfl,h⟩
  | cons x xs ih =>
    obtain ⟨next,get,left⟩ := RustM2.more pending
    have more : ∀ y ∈ xs, y.val < g.nodes.val.length :=
      fun y hit => uses y (List.mem_cons_of_mem _ hit)
    have read := (Admit.expr_iff g x _).mpr (List.getElem?_eq_getElem (uses x List.mem_cons_self))
    rw [List.length_cons] at room ⊢
    have skip : ∃ t, «structure».Facts.collect_candidates_loop next f g s i =
        .ok {f with candidates := t} ∧ Filled t (n + (xs.length + 1)) := by
      obtain ⟨u,run,done⟩ := ih left more (h.weaken (Nat.le_succ n)) (by omega)
      exact ⟨u,run,done.weaken (by omega)⟩
    rw [«structure».Facts.collect_candidates_loop,get,bind_ok]
    simp only [uncurry_apply_pair,read,bind_ok]
    cases (g.nodes.val[x.val]'(uses x List.mem_cons_self)).term
    case Read key =>
      obtain ⟨site,seen⟩ := site_halts s x
      simp only [seen,bind_ok]
      cases site with
      | none => exact skip
      | some r =>
        cases opened : r.in_open with
        | true =>
          simp only [opened,↓reduceIte]
          exact skip
        | false =>
          obtain ⟨_,t,add,ok⟩ := h.insert (by omega) i key ()
          obtain ⟨u,run,done⟩ := ih (f := {f with candidates := t}) left more ok (by omega)
          simp only [opened,Bool.false_eq_true,↓reduceIte,add,bind_ok]
          exact ⟨u,run,done.weaken (by omega)⟩
    all_goals exact skip

private theorem duplicates (look : Lookups g s) (read : g.bodies.val[i.val]? = some a)
    (members : ∀ m ∈ a.properties.val, m.val < g.members.val.length) (h : Stored g f o n k)
    (room : n + a.properties.val.length ≤ Usize.max) :
    ∃ v, «structure».Facts.duplicates f g s i = .ok v ∧ v.branch_names = f.branch_names ∧
      (Filled v.branch_names (n + a.properties.val.length) →
        Stored g v o (n + a.properties.val.length) k) := by
  obtain ⟨t,r,run,ok⟩ := recoverBack (i := i) look a.properties members _
    (alloc.vec.Vec.len a.properties) rfl f n false h.recovered room
  unfold «structure».Facts.duplicates
  simp only [(Admit.body_iff ..).mpr read,bind_ok,run]
  cases r with
  | false =>
    exact ⟨_,rfl,rfl,fun rest => ⟨h.summaries,h.offers,ok,h.offered.weaken (by omega),rest,
      h.candidates⟩⟩
  | true =>
    obtain ⟨w,offer,done⟩ := offerList (f := {f with recovered := t}) (i := i)
      (it := ⟨alloc.vec.Vec.deref a.properties,0⟩) (by simp [Rest]) members h.offered room
    simp only [core.slice.Slice.iter,bind_ok]
    exact ⟨_,offer,rfl,fun rest => ⟨h.summaries,h.offers,ok,done,rest,h.candidates⟩⟩

private theorem candidates (here : s.levels.val[i.val]? = some l)
    (uses : ∀ x ∈ l.occurrences.val, x.val < g.nodes.val.length)
    (low : i.val < g.bodies.val.length) (h : Stored g f o n k)
    (room : k + l.occurrences.val.length ≤ Usize.max) :
    ∃ v, (do
      let x ← «structure».Facts.summary f i
      if x.inferred then «structure».Facts.collect_candidates f g s i else .ok f) =
        .ok v ∧
      Stored g v o n (k + l.occurrences.val.length) := by
  have known : «structure».Facts.summary f i = .ok (f.summaries.val[i.val]'(h.summaries ▸ low)) := by
    simp only [«structure».Facts.summary,fetch,deref_val,bind_ok,
      List.getElem?_eq_getElem (h.summaries ▸ low : i.val < f.summaries.val.length)]
  rw [known,bind_tc_ok]
  split
  · simp only [«structure».Facts.collect_candidates,(level_iff ..).mpr here,bind_ok,
      core.slice.Slice.iter]
    obtain ⟨t,run,ok⟩ := readList (s := s) (i := i) (f := f)
      (it := ⟨alloc.vec.Vec.deref l.occurrences,0⟩) (by simp [Rest]) uses h.candidates room
    exact ⟨_,run,{h with candidates := ok}⟩
  exact ⟨f,rfl,h.weaken le_rfl le_rfl (Nat.le_add_right _ _)⟩

theorem counted (look : Lookups g s) (read : g.bodies.val[i.val]? = some a)
    (members : ∀ m ∈ a.properties.val, m.val < g.members.val.length)
    (here : s.levels.val[i.val]? = some l)
    (uses : ∀ x ∈ l.occurrences.val, x.val < g.nodes.val.length) (h : Stored g f o n k)
    (one : n + a.properties.val.length ≤ Usize.max)
    (two : k + l.occurrences.val.length ≤ Usize.max) :
    ∃ v, «structure».Facts.census f g s i = .ok v ∧
      Stored g v o (n + a.properties.val.length) (k + l.occurrences.val.length) := by
  have low := (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨v,repeated,same,ready⟩ := duplicates look read members h one
  have old : Filled v.branch_names n := same ▸ h.branches
  have plain := candidates here uses low (ready (old.weaken (by omega))) two
  unfold «structure».Facts.census
  simp only [repeated,(level_iff ..).mpr here,bind_ok]
  cases l.ingress with
  | none => exact plain
  | some x =>
    cases x with
    | Arm family _ =>
      obtain ⟨t,run,ok⟩ := branchList (g := g) (f := v) (i := family)
        (it := ⟨alloc.vec.Vec.deref a.properties,0⟩) (by simp [Rest]) members old one
      simp only [(Admit.body_iff ..).mpr read,core.slice.Slice.iter,bind_ok,run]
      have base := ready (old.weaken (by omega))
      exact candidates here uses low {base with branches := ok} two
    | _ => exact plain

end RustM4.Configured.SourceScheduledTables
