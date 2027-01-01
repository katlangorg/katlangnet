import Proofs.M4.SourceSheetProgramsAccept
import Proofs.M4.SourceSheetProgramsSites

/-! The checks on the final graph of an accepted worksheet record no
error. Their walk meets the root and its clause. Neither has a colliding
declaration, an open target or a parameter list without a row. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 RustM3 Ownership Access.Root

variable {α : Type} {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
  {P : graph.Instance → Prop} {r : reports.Reports} {i : graph.Instance} {a : graph.Algorithm}

/-- A property of everything that an iterator still returns. -/
private def Ahead (P : α → Prop) (it : Iter α) : Prop := ∀ x ∈ it.slice.val.drop it.i, P x

private theorem Ahead.next {P : α → Prop} {it it' : Iter α} {o} (h : Ahead P it)
    (run : core.slice.iter.IteratorSliceIter.next it = .ok (o,it')) :
    (∀ x, o = some x → P x) ∧ Ahead P it' := by
  generalize eq : it.slice.val.drop it.i = xs
  have all : ∀ x ∈ xs, P x := eq ▸ h
  cases xs with
  | nil =>
    cases Result.ok_injective ((exhausted (it := it) eq).symm.trans run)
    exact ⟨by simp,h⟩
  | cons x xs =>
    obtain ⟨j,next,rest⟩ := more (it := it) (xs := xs) (x := x) eq
    cases Result.ok_injective (next.symm.trans run)
    refine ⟨fun y hit => by cases hit; exact all _ List.mem_cons_self,?_⟩
    have rest : it'.slice.val.drop it'.i = xs := rest
    intro y hit
    rw [rest] at hit
    exact all y (List.mem_cons_of_mem _ hit)

private theorem ahead {P : α → Prop} {xs : Slice α} {it : Iter α} (all : ∀ x ∈ xs.val, P x)
    (run : core.slice.Slice.iter xs = .ok it) : Ahead P it := by
  cases Result.ok_injective run
  simpa [Ahead] using all

private theorem level_read {l} (run : scope.Scopes.level s i = .ok l) :
    s.levels.val[i.val]? = some l := by
  rw [scope.Scopes.level] at run
  simp only [fetch,bind_ok,deref_val] at run
  split at run
  · simp at run
  next hit => rw [hit,Result.ok_injective run]

private theorem imported {phase x} :
    Returns (fun n => n.errors = r.errors) (reports.Reports.import r phase g x) := by
  intro n run
  rw [reports.Reports.import] at run
  obtain ⟨a,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; rfl
  split at run
  · cases Result.ok_injective run; rfl
  obtain ⟨found,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; rfl
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  cases Result.ok_injective run
  rfl

/-- The expression at this address is no block. -/
private def Unblocked (g : graph.Graph) (n : graph.Node) : Prop :=
  ∀ e, g.nodes.val[n.val]? = some e → ∀ b, e.term ≠ .Block b

private theorem blocks_loop (id : graph.Instance) :
    ∀ it v v1 v2, Ahead (Unblocked g) it →
      Returns (fun o => o = (v,v1,v2)) (reports.validation.blocks_loop it g s id v v1 v2) := by
  apply reports.validation.blocks_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it v v1 v2, Ahead (Unblocked g) it →
      Returns (fun o => o = (v,v1,v2)) (loop it v v1 v2))
  · frame_admissible
  intro loop ih it v v1 v2 left out run
  dsimp only at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := returned run
  obtain ⟨here,rest⟩ := left.next next
  cases o with
  | none => exact (Result.ok_injective run).symm
  | some n =>
    obtain ⟨e,read,run⟩ := returned run
    have none_ := here n rfl e ((Admit.expr_iff ..).mp read)
    generalize e.term = term at run none_
    cases term <;> first
      | exact ih _ _ _ _ rest _ run
      | exact (none_ _ rfl).elim

private theorem declared_loop {xs : Slice (graph.Instance × scope.Inner)} (none_ : xs.val = []) :
    ∀ it out n, Ahead (fun m : graph.Member => ∀ p, g.members.val[m.val]? = some p → P p.body) it →
      (∀ y ∈ out.val, P y.body) →
      Returns (fun o => ∀ y ∈ o.val, P y.body) (reports.validation.declared_loop it g xs out n) := by
  apply reports.validation.declared_loop.fixpoint_induct g xs
    (motive := fun loop => ∀ it out n,
      Ahead (fun m : graph.Member => ∀ p, g.members.val[m.val]? = some p → P p.body) it →
      (∀ y ∈ out.val, P y.body) → Returns (fun o => ∀ y ∈ o.val, P y.body) (loop it out n))
  · frame_admissible
  intro loop ih it out n left all z run
  dsimp only at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := returned run
  obtain ⟨here,rest⟩ := left.next next
  cases o with
  | none => cases Result.ok_injective run; exact all
  | some m =>
    obtain ⟨p,member,run⟩ := returned run
    obtain ⟨b,_,run⟩ := returned run
    obtain ⟨⟨it2,holder⟩,same,run⟩ := returned run
    have same : it2 = it' := by
      split at same
      · cases Result.ok_injective same; rfl
      obtain ⟨_,_,same⟩ := returned same
      cases Result.ok_injective same
      rfl
    rw [same] at run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨⟨n',out'⟩,taken,run⟩ := returned run
      unfold reports.validation.sources at taken
      rw [reports.validation.sources_loop.eq_def] at taken
      simp only [fetch,none_,List.getElem?_nil,bind_ok] at taken
      cases Result.ok_injective taken
      exact ih _ _ _ rest all _ run
    obtain ⟨out',push,run⟩ := returned run
    refine ih _ _ _ rest ?_ _ run
    intro y hit
    rw [Host.pushedAny push] at hit
    rcases List.mem_append.mp hit with hit|hit
    · exact all y hit
    cases List.mem_singleton.mp hit
    exact here m rfl p ((Admit.property_iff ..).mp member)

private theorem clauses_loop :
    ∀ it out, Ahead (fun z : graph.Arm => P z.body) it → (∀ y ∈ out.val, P y.body) →
      Returns (fun o => ∀ y ∈ o.val, P y.body) (reports.validation.clauses_loop it out) := by
  apply reports.validation.clauses_loop.fixpoint_induct
    (motive := fun loop => ∀ it out, Ahead (fun z : graph.Arm => P z.body) it →
      (∀ y ∈ out.val, P y.body) → Returns (fun o => ∀ y ∈ o.val, P y.body) (loop it out))
  · frame_admissible
  intro loop ih it out left all z run
  dsimp only at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := returned run
  obtain ⟨here,rest⟩ := left.next next
  cases o with
  | none => cases Result.ok_injective run; exact all
  | some m =>
    obtain ⟨out',push,run⟩ := returned run
    refine ih _ _ rest ?_ _ run
    intro y hit
    rw [Host.pushedAny push] at hit
    rcases List.mem_append.mp hit with hit|hit
    · exact all y hit
    cases List.mem_singleton.mp hit
    exact here m rfl

private theorem inside_loop :
    ∀ it out, Ahead (fun z : scope.Inner => P z.body) it → (∀ y ∈ out.val, P y.body) →
      Returns (fun o => ∀ y ∈ o.val, P y.body) (reports.validation.inside_loop it out) := by
  apply reports.validation.inside_loop.fixpoint_induct
    (motive := fun loop => ∀ it out, Ahead (fun z : scope.Inner => P z.body) it →
      (∀ y ∈ out.val, P y.body) → Returns (fun o => ∀ y ∈ o.val, P y.body) (loop it out))
  · frame_admissible
  intro loop ih it out left all z run
  dsimp only at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := returned run
  obtain ⟨here,rest⟩ := left.next next
  cases o with
  | none => cases Result.ok_injective run; exact all
  | some m =>
    obtain ⟨out',push,run⟩ := returned run
    refine ih _ _ rest ?_ _ run
    intro y hit
    rw [Host.pushedAny push] at hit
    rcases List.mem_append.mp hit with hit|hit
    · exact all y hit
    cases List.mem_singleton.mp hit
    exact here m rfl

/-- The algorithms that the walk finds below `i`. -/
private theorem inside (body : g.bodies.val[i.val]? = some a)
    (plain : ∀ l, s.levels.val[i.val]? = some l → ∀ n ∈ l.occurrences.val, Unblocked g n)
    (props : ∀ m ∈ a.properties.val, ∀ p, g.members.val[m.val]? = some p → P p.body)
    (arms : ∀ z ∈ a.arms.val, P z.body) :
    Returns (fun o => ∀ y ∈ o.val, P y.body) (reports.validation.inside g s i) := by
  intro out run
  have read := (Admit.body_iff ..).mpr body
  rw [reports.validation.inside] at run
  obtain ⟨own,found,run⟩ := returned run
  rw [reports.validation.blocks] at found
  obtain ⟨l,level,found⟩ := returned found
  obtain ⟨it,start,found⟩ := returned found
  obtain ⟨⟨v,v1,v2⟩,loop,found⟩ := returned found
  cases blocks_loop i _ _ _ _ (ahead (by simpa using plain l (level_read level)) start) _ loop
  cases Result.ok_injective found
  obtain ⟨one,first,run⟩ := returned run
  rw [reports.validation.declared,read,bind_ok] at first
  obtain ⟨it,start,first⟩ := returned first
  have here := declared_loop (P := P) (by simp) _ _ _ (ahead (by simpa using props) start)
    (by simp) _ first
  obtain ⟨two,second,run⟩ := returned run
  rw [reports.validation.clauses,read,bind_ok] at second
  obtain ⟨it,start,second⟩ := returned second
  have there := clauses_loop (P := P) _ _ (ahead (by simpa using arms) start) here _ second
  obtain ⟨it,start,run⟩ := returned run
  exact inside_loop (P := P) _ _ (ahead (by simp) start) there _ run

private theorem push_all {xs : alloc.vec.Vec scope.Inner} (all : ∀ y ∈ xs.val, P y.body) :
    ∀ w j, Held (fun x : scope.Inner => P x.body) w →
      Returns (Held fun x : scope.Inner => P x.body)
        (reports.validation.Reports.entered_loop0_loop0 w xs j) := by
  apply reports.validation.Reports.entered_loop0_loop0.fixpoint_induct xs
    (motive := fun loop => ∀ w j, Held (fun x : scope.Inner => P x.body) w →
      Returns (Held fun x : scope.Inner => P x.body) (loop w j))
  · frame_admissible
  intro loop ih w j held out run
  dsimp only at run
  split at run
  · obtain ⟨j',_,run⟩ := returned run
    obtain ⟨o,get,run⟩ := returned run
    rw [fetch,deref_val] at get
    cases o with
    | none => exact ih _ _ held _ run
    | some y =>
      obtain ⟨w',push,run⟩ := returned run
      exact ih _ _ (held.push (all y (List.mem_of_getElem? (Result.ok_injective get))) push) _ run
  cases Result.ok_injective run
  exact held

private theorem entered_loop (v v1 j j1 v2 v3 v4 i2 i3 i4 i5 v5 v6)
    (step : ∀ i, P i → Returns (fun o => ∀ y ∈ o.val, P y.body)
      (reports.validation.inside g ⟨v,v1,j,j1,v2,v3,v4,i2,i3,i4,i5,v5,v6⟩ i)) :
    ∀ w (r : reports.Reports) order seen, Held (fun x : scope.Inner => P x.body) w →
      (∀ i ∈ order.val, P i) →
      Returns (fun o => (∀ i ∈ o.1.val, P i) ∧ o.2.errors = r.errors)
        (reports.validation.Reports.entered_loop0 w r g v v1 j j1 v2 v3 v4 i2 i3 i4 i5 v5 v6 order
          seen) := by
  apply reports.validation.Reports.entered_loop0.fixpoint_induct g v v1 j j1 v2 v3 v4 i2 i3 i4 i5 v5 v6
    (motive := fun loop => ∀ w (r : reports.Reports) order seen,
      Held (fun x : scope.Inner => P x.body) w → (∀ i ∈ order.val, P i) →
      Returns (fun o => (∀ i ∈ o.1.val, P i) ∧ o.2.errors = r.errors) (loop w r order seen))
  · frame_admissible
  intro loop ih w r order seen held all out run
  dsimp only at run
  obtain ⟨⟨o,w'⟩,pop,run⟩ := returned run
  obtain ⟨here,rest⟩ := held.pop pop
  cases o with
  | none => cases Result.ok_injective run; exact ⟨all,rfl⟩
  | some x =>
    obtain ⟨b,_,run⟩ := returned run
    split at run
    · exact ih _ _ _ _ rest all _ run
    obtain ⟨b1,_,run⟩ := returned run
    split at run
    · exact ih _ _ _ _ rest all _ run
    obtain ⟨⟨b2,seen'⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨r',import_,run⟩ := returned run
      obtain ⟨order',push,run⟩ := returned run
      obtain ⟨xs,below,run⟩ := returned run
      obtain ⟨w2,put,run⟩ := returned run
      have held' := push_all (step x.body (here x rfl) _ below) _ _ rest _ put
      obtain ⟨one,two⟩ := ih _ _ _ _ held' (by
        intro i hit
        rw [Host.pushedAny push] at hit
        rcases List.mem_append.mp hit with hit|hit
        · exact all i hit
        cases List.mem_singleton.mp hit
        exact here x rfl) _ run
      exact ⟨one,two.trans (imported _ import_)⟩
    exact ih _ _ _ _ rest all _ run

/-- The walk starts at the root and meets only algorithms below it. -/
private theorem entered (first : ∀ i, s.order.val[0]? = some i → P i)
    (step : ∀ i, P i → Returns (fun o => ∀ y ∈ o.val, P y.body) (reports.validation.inside g s i)) :
    Returns (fun o => (∀ i ∈ o.1.val, P i) ∧ o.2.errors = r.errors)
      (reports.validation.Reports.entered r g s) := by
  intro out run
  rw [reports.validation.Reports.entered] at run
  obtain ⟨seen,_,run⟩ := returned run
  obtain ⟨w,fresh,run⟩ := returned run
  obtain ⟨o,get,run⟩ := returned run
  obtain ⟨w',put,run⟩ := returned run
  have empty : Held (fun x : scope.Inner => P x.body) w := Held.new fresh
  rw [fetch,deref_val] at get
  have held : Held (fun x : scope.Inner => P x.body) w' := by
    cases o with
    | none => cases Result.ok_injective put; exact empty
    | some i => exact empty.push (first i (Result.ok_injective get)) put
  exact entered_loop _ _ _ _ _ _ _ _ _ _ _ _ _ step _ _ _ _ held (by simp) _ run

private theorem colliding_loop :
    ∀ it r, Ahead (fun m : graph.Member => ∀ p, g.members.val[m.val]? = some p →
        Returns (fun o => o = none) (reports.validation.conflicting g s i p.name)) it →
      Returns (fun n => n = r) (reports.validation.Reports.colliding_loop it r g s i) := by
  apply reports.validation.Reports.colliding_loop.fixpoint_induct g s i
    (motive := fun loop => ∀ it r, Ahead (fun m : graph.Member => ∀ p, g.members.val[m.val]? = some p →
        Returns (fun o => o = none) (reports.validation.conflicting g s i p.name)) it →
      Returns (fun n => n = r) (loop it r))
  · frame_admissible
  intro loop ih it r left out run
  dsimp only at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := returned run
  obtain ⟨here,rest⟩ := left.next next
  cases o with
  | none => exact (Result.ok_injective run).symm
  | some m =>
    obtain ⟨p,member,run⟩ := returned run
    obtain ⟨o,test,run⟩ := returned run
    cases here m rfl p ((Admit.property_iff ..).mp member) o test
    exact ih _ _ rest _ run

/-- Neither algorithm declares a name of its parameters. -/
private def Single (g : graph.Graph) (s : scope.Scopes) (i : graph.Instance) : Prop :=
  ∃ a, g.bodies.val[i.val]? = some a ∧ ∀ m ∈ a.properties.val, ∀ p, g.members.val[m.val]? = some p →
    Returns (fun o => o = none) (reports.validation.conflicting g s i p.name)

private theorem colliding (one : Single g s i) :
    Returns (fun n => n = r) (reports.validation.Reports.colliding r g s i) := by
  obtain ⟨a,body,calm⟩ := one
  intro out run
  rw [reports.validation.Reports.colliding,(Admit.body_iff ..).mpr body,bind_ok] at run
  obtain ⟨it,start,run⟩ := returned run
  exact colliding_loop _ _ (ahead (by simpa using calm) start) _ run

private theorem collisions_loop :
    ∀ it r, Ahead (Single g s) it →
      Returns (fun n => n = r) (reports.validation.Reports.collisions_loop it r g s true) := by
  apply reports.validation.Reports.collisions_loop.fixpoint_induct g s true
    (motive := fun loop => ∀ it r, Ahead (Single g s) it → Returns (fun n => n = r) (loop it r))
  · frame_admissible
  intro loop ih it r left out run
  dsimp only at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := returned run
  obtain ⟨here,rest⟩ := left.next next
  cases o with
  | none => exact (Result.ok_injective run).symm
  | some i =>
    simp only [↓reduceIte] at run
    obtain ⟨r',one,run⟩ := returned run
    cases colliding (here i rfl) _ one
    exact ih _ _ rest _ run

/-- This occurrence is no target of an open declaration. -/
private def Inward (s : scope.Scopes) (n : graph.Node) : Prop :=
  ∀ e, s.sites.val[n.val]? = some (some e) → e.position ≠ .Open

private theorem targets_loop :
    ∀ it r, Ahead (Inward s) it →
      Returns (fun n => n = r) (reports.validation.Reports.providers_loop0_loop0 it r g s f i) := by
  apply reports.validation.Reports.providers_loop0_loop0.fixpoint_induct g s f i
    (motive := fun loop => ∀ it r, Ahead (Inward s) it → Returns (fun n => n = r) (loop it r))
  · frame_admissible
  intro loop ih it r left out run
  dsimp only at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := returned run
  obtain ⟨here,rest⟩ := left.next next
  cases o with
  | none => exact (Result.ok_injective run).symm
  | some n =>
    obtain ⟨o,site,run⟩ := returned run
    cases o with
    | none => exact ih _ _ rest _ run
    | some e =>
      have shut : e.position ≠ .Open := by
        refine here n rfl e ?_
        rw [scope.Scopes.site] at site
        simp only [fetch,bind_ok,deref_val] at site
        split at site
        · cases Result.ok_injective site
        next hit => rw [hit,Result.ok_injective site]
      dsimp only at run
      generalize e.position = pos at run shut
      cases pos <;> first
        | exact (shut rfl).elim
        | (simp only [bind_ok,Bool.false_eq_true,↓reduceIte] at run; exact ih _ _ rest _ run)

private theorem providers_loop :
    ∀ it r, Ahead (fun i : graph.Instance => ∀ l, s.levels.val[i.val]? = some l →
        ∀ n ∈ l.occurrences.val, Inward s n) it →
      Returns (fun n => n = r) (reports.validation.Reports.providers_loop0 it r g s f) := by
  apply reports.validation.Reports.providers_loop0.fixpoint_induct g s f
    (motive := fun loop => ∀ it r, Ahead (fun i : graph.Instance => ∀ l,
        s.levels.val[i.val]? = some l → ∀ n ∈ l.occurrences.val, Inward s n) it →
      Returns (fun n => n = r) (loop it r))
  · frame_admissible
  intro loop ih it r left out run
  dsimp only at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := returned run
  obtain ⟨here,rest⟩ := left.next next
  cases o with
  | none => exact (Result.ok_injective run).symm
  | some i =>
    obtain ⟨l,level,run⟩ := returned run
    obtain ⟨it2,start,run⟩ := returned run
    obtain ⟨r',one,run⟩ := returned run
    cases targets_loop _ _ (ahead (by simpa using here i rfl l (level_read level)) start) _ one
    exact ih _ _ rest _ run

private theorem outputs_loop :
    ∀ it r, Ahead (Sober g) it →
      Returns (fun n => n = r) (reports.validation.Reports.outputs_loop it r g s f) := by
  apply reports.validation.Reports.outputs_loop.fixpoint_induct g s f
    (motive := fun loop => ∀ it r, Ahead (Sober g) it → Returns (fun n => n = r) (loop it r))
  · frame_admissible
  intro loop ih it r left out run
  dsimp only at run
  obtain ⟨⟨o,it'⟩,next,run⟩ := returned run
  obtain ⟨here,rest⟩ := left.next next
  cases o with
  | none => exact (Result.ok_injective run).symm
  | some i =>
    obtain ⟨a,ps,row,body,kind,_,_,params,_,v,rows,eq⟩ := (here i rfl).parts
    obtain ⟨a',read,run⟩ := returned run
    cases Option.some.inj (((Admit.body_iff ..).mp read).symm.trans body)
    rcases kind with kind|kind
    · simp only [kind,bind_ok,↓reduceIte,graph.Graph.items,graph.Graph.bundle_items,fetch,deref_val,
        params,rows] at run
      obtain ⟨b,_,run⟩ := returned run
      split at run
      · exact ih _ _ rest _ run
      have full : core.slice.Slice.is_empty (alloc.vec.Vec.deref v) = .ok false := by
        simp [core.slice.Slice.is_empty,eq]
      simp only [full,bind_ok,Bool.false_eq_true,↓reduceIte] at run
      exact ih _ _ rest _ run
    · simp only [kind,bind_ok,Bool.false_eq_true,↓reduceIte] at run
      exact ih _ _ rest _ run

/-- No name is bound where the list of parameters is empty. -/
private theorem unnamed {k} {l : scope.Level} (aligned : Aligned s.captures) (dir : Directory g s)
    (level : s.levels.val[i.val]? = some l) (way : ∀ a b, l.ingress ≠ some (.Arm a b))
    (body : g.bodies.val[i.val]? = some a)
    (head : ∃ v, g.patterns.val[a.parameters.val]? = some v ∧ v.val = []) :
    Returns (fun o => o = none) (scope.Scopes.completed s g i k) := by
  intro o run
  rw [scope.Scopes.completed] at run
  obtain ⟨l',read,run⟩ := returned run
  cases Option.some.inj ((level_read read).symm.trans level)
  obtain ⟨b,arm,run⟩ := returned run
  have no : b = false := by
    generalize l.ingress = entry at arm way
    cases entry with
    | none => exact (Result.ok_injective arm).symm
    | some entry =>
      cases entry <;> first
        | exact (Result.ok_injective arm).symm
        | exact (way _ _ rfl).elim
  subst no
  obtain ⟨ps,choose,run⟩ := returned run
  simp only [Bool.false_eq_true,↓reduceIte] at choose
  obtain ⟨a',read,choose⟩ := returned choose
  cases Option.some.inj (((Admit.body_iff ..).mp read).symm.trans body)
  cases Result.ok_injective choose
  obtain ⟨o',get,run⟩ := returned run
  obtain ⟨v,at_,nil⟩ := head
  have empty : Exact s.captures a.parameters k none := by
    have record := dir a.parameters
    split at record
    · obtain ⟨ps,names,exactly⟩ := record
      have here := exactly k
      rw [flat_names at_ (by simp [nil]) names,nil] at here
      exact here
    exact record k
  cases Result.ok_injective ((searchable aligned _ _ _ empty).symm.trans get)
  dsimp only at run
  exact (Result.ok_injective run).symm

/-- No parameter above the root has the name of a declaration. -/
private theorem root_calm {q : prelude.Prelude} {k} (aligned : Aligned s.captures)
    (dir : Directory g s) (root : Stands s 0#usize q.owner .Root)
    (top : ∃ l, s.levels.val[q.owner.val]? = some l ∧ l.parent = none ∧ l.ingress = some .Prelude)
    (heads : ∀ i : graph.Instance, i = 0#usize ∨ i = q.owner → ∃ a v, g.bodies.val[i.val]? = some a ∧
      g.patterns.val[a.parameters.val]? = some v ∧ v.val = []) :
    Returns (fun o => o = none) (reports.validation.conflicting g s 0#usize k) := by
  intro o run
  unfold reports.validation.conflicting at run
  rw [reports.validation.conflicting_loop.eq_def] at run
  dsimp only at run
  obtain ⟨l,read,run⟩ := returned run
  obtain ⟨l',at_,up,way⟩ := root
  cases Option.some.inj ((level_read read).symm.trans at_)
  obtain ⟨a,v,body,head,nil⟩ := heads _ (.inl rfl)
  simp only [way,up,bind_ok,↓reduceIte,bne_self_eq_false,Bool.false_eq_true] at run
  obtain ⟨o1,one,run⟩ := returned run
  cases unnamed aligned dir at_ (by simp [way]) body ⟨v,head,nil⟩ _ one
  dsimp only at run
  rw [reports.validation.conflicting_loop.eq_def] at run
  dsimp only at run
  obtain ⟨l2,read2,run⟩ := returned run
  obtain ⟨l2',at2,up2,way2⟩ := top
  cases Option.some.inj ((level_read read2).symm.trans at2)
  obtain ⟨a2,v2,body2,head2,nil2⟩ := heads _ (.inr rfl)
  simp only [way2,up2,bind_ok,↓reduceIte,Bool.false_eq_true] at run
  obtain ⟨o2,two,run⟩ := returned run
  cases unnamed aligned dir at2 (by simp [way2]) body2 ⟨v2,head2,nil2⟩ _ two
  dsimp only at run
  rw [reports.validation.conflicting_loop.eq_def] at run
  exact (Result.ok_injective run).symm

section

variable {t : Text} {p : Parsed} {d : raw.Document} {h : graph.Graph} {l : Loaded}
  {m : budget.Meter} {b z : Analysis} {u : scope.Scopes} {n : reports.Reports}

/-- Only the root declares anything. -/
private theorem declares {y row c} (e : Loads t p d h l y row c)
    (stable : Access.Placement.Stable l.program z.program) {i x k} (part : Lives z.program i)
    (body : z.program.bodies.val[i.val]? = some x) (mem : k ∈ x.properties.val) : i = 0#usize := by
  cases part with
  | root => rfl
  | clause at_ hit member =>
    obtain ⟨x0,at0,same,_⟩ := same_shell stable body
    obtain ⟨y0,here,props,_⟩ := same_shell stable at_
    rw [props] at hit
    rw [stable.members] at member
    rw [same] at mem
    have scene := e.scene
    generalize p.worksheet = w at scene
    cases scene with
    | literal at_ main _ _ =>
      cases Option.some.inj (here.symm.trans at_)
      rw [main.members] at hit
      cases hit
    | call at_ main clause =>
      cases Option.some.inj (here.symm.trans at_)
      rw [main.members] at hit
      cases List.mem_singleton.mp hit
      cases Option.some.inj (member.symm.trans clause.member)
      cases Option.some.inj (at0.symm.trans clause.body)
      rw [clause.proc.members] at mem
      cases mem

/-- The validation of an accepted worksheet records no error. -/
theorem Solved.valid {y row c} (e : Loads t p d h l y row c) (start : Started l m b)
    (settle : Settlement.Updates z.scopes b.scopes)
    (stable : Access.Placement.Stable l.program z.program) (root : z.root = some 0#usize)
    (post : Solved t h l z p.worksheet) (done : scope.Scopes.complete z.scopes z.program = .ok u)
    (run : reports.validation.Reports.validate z.reports z.program u z.facts true = .ok n) :
    n.errors.val = 0 := by
  have way := Scene.route (k := Cast.key c 0#usize) e.scene (by rintro d rfl; rfl)
  have placid := ((start.placid e.root way e.blank).settled settle).completed done
  have level := start.leveled e.root way e.blank
  obtain ⟨order,captures,_,stands⟩ := settled_levels settle
  obtain ⟨_,index⟩ := start.covered e settle stable (root.trans e.root.symm) post.grown post.drawn done
  obtain ⟨l0,at0,up0,way0⟩ := stands _ _ _ level.root
  have apart : 0#usize ∉ (c.map fun d => d.prop.body).toList := by
    cases c with
    | none => simp
    | some d =>
      obtain ⟨_,_,_,_,ne,_⟩ := way.inner d rfl
      simpa using ne.symm
  have ready : RootIndex u 0#usize := RootIndex.completed
    ⟨⟨⟨_,by rw [order,level.order],apart⟩,⟨l0,at0,way0⟩⟩,
      by rw [captures]; exact start.look.tables.binders⟩
    done
  have outermost : Stands u 0#usize l.prelude.owner .Root :=
    ⟨l0,by rw [completed_levels done,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp at0).1]; exact at0,up0,way0⟩
  have parts := fun i part => (sober (i := i) e stable root post part).parts
  have below : ∀ i, Lives z.program i →
      Returns (fun o => ∀ y ∈ o.val, Lives z.program y.body)
        (reports.validation.inside z.program u i) := by
    intro i part
    obtain ⟨a,_,_,body,_⟩ := parts i part
    refine inside body ?_ ?_ ?_
    · intro l' at_ n mem x read b eq
      obtain ⟨x',was,other⟩ : ∃ x', l.program.nodes.val[n.val]? = some x' ∧
          ∀ b, x'.term ≠ .Block b := by
        cases placid.nodes l' (List.mem_of_getElem? at_) n mem with
        | leaf get flat => exact ⟨_,get,fun b eq => by rw [eq] at flat; cases flat⟩
        | call get form => exact ⟨_,get,fun b eq => by rw [form] at eq; cases eq⟩
        | spread get form => exact ⟨_,get,fun b eq => by rw [form] at eq; cases eq⟩
      obtain ⟨more,all⟩ := post.kept
      rw [← all,List.getElem?_append_left (List.getElem?_eq_some_iff.mp was).1] at read
      cases Option.some.inj (was.symm.trans read)
      exact other b eq
    · intro m mem p' member
      cases declares e stable part body mem
      exact .clause body mem member
    · intro w mem
      rw [(own_arms e stable part body).2 w mem]
      exact part
  have single : ∀ i, Lives z.program i → Single z.program u i := by
    intro i part
    obtain ⟨a,_,_,body,_⟩ := parts i part
    refine ⟨a,body,fun m mem p' member => ?_⟩
    cases declares e stable part body mem
    have known : c.isSome := by
      cases c with
      | some => rfl
      | none =>
        obtain ⟨x0,here,same,_⟩ := same_shell stable body
        cases Option.some.inj (way.body.symm.trans here)
        rw [same,way.members] at mem
        simp at mem
    obtain ⟨aligned,dir⟩ := index known
    refine root_calm aligned dir outermost placid.top ?_
    rintro i (rfl|rfl)
    · obtain ⟨_,_,id,x,ps,_,rootAt,here,_,_,params,none_,_⟩ := post.drawn
      have rootAt : z.root = some id := rootAt
      cases Option.some.inj (rootAt.symm.trans root)
      exact ⟨x,ps,here,params,none_⟩
    · obtain ⟨_,_,_,_,outer,_⟩ := start.look.owners
      have inside := (List.getElem?_eq_some_iff.mp outer.bindings.1).1
      rw [← stable.fixed.length] at inside
      obtain ⟨v,zero,nil⟩ := e.blank
      obtain ⟨more,all⟩ := post.grown
      refine ⟨_,v,List.getElem?_eq_getElem inside,?_,nil⟩
      rw [post.outer _ (List.getElem?_eq_getElem inside),← all]
      exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp zero).1).trans zero
  rw [reports.validation.Reports.validate] at run
  obtain ⟨⟨ids,r1⟩,meet,run⟩ := returned run
  obtain ⟨all,same⟩ := entered (P := Lives z.program)
    (fun i hit => by
      obtain ⟨rest,eq,_⟩ := ready.head
      rw [eq] at hit
      cases hit
      exact .root) below _ meet
  simp only [uncurry_apply_pair] at run
  obtain ⟨r2,one,run⟩ := returned run
  rw [reports.validation.Reports.collisions] at one
  obtain ⟨it,start1,one⟩ := returned one
  cases collisions_loop _ _ (ahead (by simpa using fun i hit => single i (all i hit)) start1) _ one
  simp only [↓reduceIte] at run
  obtain ⟨r3,two,run⟩ := returned run
  rw [reports.validation.Reports.providers] at two
  obtain ⟨it,start2,two⟩ := returned two
  cases providers_loop _ _ (ahead (fun i _ l _ n _ => placid.sites n.val) start2) _ two
  rw [reports.validation.Reports.outputs] at run
  obtain ⟨it,start3,run⟩ := returned run
  cases outputs_loop _ _ (ahead
    (by simpa using fun i hit => sober e stable root post (all i hit)) start3) _ run
  exact (congrArg UScalar.val same).trans post.errors

end

end RustM4.Sheet.SourceSheetPrograms
