import Proofs.M4.IngressVisit
import Proofs.M4.Origins

/-! A clause body that waits for a module gets a region of its own when
the scope builder enters it. Registration stores the arm ingress before
placement records the region, so the invariant leaves out the one body
between these two steps. Every other write keeps the ingress of its
level, even when the container is the entered body itself. The graph,
the source root and the order of the entries are arbitrary. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Access.Root Ownership

namespace SourcePendingRegion

variable {g : graph.Graph} {s t : scope.Scopes} {x y : scope.Builder}
  {i : graph.Instance} {now : Option graph.Instance}

/-- Every pending body entered as an arm has its region, except the
body that the current entry has registered but not yet placed. -/
private def Filed (g : graph.Graph) (s : scope.Scopes) (now : Option graph.Instance) : Prop :=
  ∀ (i : graph.Instance) (l : scope.Level) (b : graph.Algorithm) (f : graph.Instance) (k : Usize),
    s.levels.val[i.val]? = some l → l.ingress = some (.Arm f k) →
    g.bodies.val[i.val]? = some b → b.pending = true → some i ≠ now → i ∈ s.regions.val

/-- A replaced level can become an arm only during its own entry. -/
private theorem put {l v : scope.Level} (old : Filed g s now)
    (read : s.levels.val[i.val]? = some l)
    (same : ∀ f k, v.ingress = some (.Arm f k) → l.ingress = some (.Arm f k) ∨ now = some i) :
    Filed g (locate s i v) now := by
  intro j a b f k atJ arm body pending other
  by_cases eq : i = j
  · subst eq
    rw [entered s v (List.getElem?_eq_some_iff.mp read).choose] at atJ
    cases Option.some.inj atJ
    rcases same f k arm with arm | here
    · exact old i l b f k read arm body pending other
    · exact (other here.symm).elim
  · rw [elsewhere s v eq] at atJ
    exact old j a b f k atJ arm body pending other

private theorem edited {l : scope.Level} {back : scope.Level → scope.Scopes}
    (old : Filed g s now) (call : scope.Scopes.edit s i = .ok (l,back))
    (v : scope.Level) (same : v.ingress = l.ingress) : Filed g (back v) now := by
  cases atId : s.levels.val[i.val]? with
  | none =>
    have get : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice scope.Level) s.levels.slice i =
        .ok (s.levels.val[i.val]?,s.levels.slice.set_opt i) := RustM3.update _ _
    simp [scope.Scopes.edit,lift,alloc.vec.Vec.deref_mut,get,atId] at call
  | some a =>
    cases Result.ok_injective (call.symm.trans (Ownership.edit atId))
    exact put old atId fun _ _ arm => .inl (same.symm.trans arm)

private theorem members (g : graph.Graph) (i : graph.Instance) :
    ∀ it (s : scope.Scopes), Returns (fun t => t.regions = s.regions)
      (scope.Scopes.register_loop it s g i) := by
  apply scope.Scopes.register_loop.fixpoint_induct g i
    (motive := fun loop => ∀ it (s : scope.Scopes),
      Returns (fun t => t.regions = s.regions) (loop it s))
  · frame_admissible
  · intro loop ih it s t run
    dsimp only at run
    obtain ⟨⟨o,rest⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,index⟩,_,run⟩ := returned run
      exact ih rest {s with properties := index} t run

private theorem binders (g : graph.Graph) (id : graph.Patterns) :
    ∀ (s : scope.Scopes) w, Returns (fun t => t.regions = s.regions)
      (scope.Scopes.register_signature_loop g s id w) := by
  apply scope.Scopes.register_signature_loop.fixpoint_induct g id
    (motive := fun loop => ∀ (s : scope.Scopes) w,
      Returns (fun t => t.regions = s.regions) (loop s w))
  · frame_admissible
  · intro loop ih s w u run
    dsimp only at run
    obtain ⟨⟨o,rest⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some q =>
      obtain ⟨t,bound,run⟩ := returned run
      refine (ih t rest u run).trans ?_
      unfold scope.Scopes.register_pattern at bound
      split at bound
      · obtain ⟨⟨_,_⟩,_,bound⟩ := returned bound
        cases Result.ok_injective bound
        rfl
      all_goals cases Result.ok_injective bound; rfl

/-- Registration leaves the regions alone. A new arm is the body whose
entry is in progress. -/
private theorem registered {parent how id} (old : Filed g s none)
    (call : scope.Scopes.register s g i parent how id = .ok t)
    (arm : ∀ f k, how = .Arm f k → now = some i) : Filed g t now := by
  obtain ⟨_,_,a,l,read,entry,levels⟩ := Enrollment.registration call
  have regions : t.regions = s.regions := by
    unfold scope.Scopes.register at call
    simp only [Ownership.edit read,bind_ok,uncurry_apply_pair] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨it,_,call⟩ := returned call
    obtain ⟨u,names,call⟩ := returned call
    have first := members g i it _ u names
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨⟨o,_⟩,_,call⟩ := returned call
    rcases o with _|(_|_)
    · cases Result.ok_injective call; exact first
    · unfold scope.Scopes.register_signature at call
      obtain ⟨w,_,call⟩ := returned call
      exact (binders g _ _ w t call).trans first
    · cases Result.ok_injective call; exact first
  have base : Filed g (locate s i l) now :=
    put (fun j a b f k one two three four _ =>
        old j a b f k one two three four (Option.some_ne_none j)) read
      fun f k eq => .inr (arm f k (Option.some.inj (entry.symm.trans eq)))
  intro j a b f k
  rw [levels,regions]
  exact base j a b f k

private theorem enlisted (old : Filed g s now)
    (call : scope.Scopes.enlist s i = .ok t) : Filed g t now := by
  unfold scope.Scopes.enlist at call
  obtain ⟨order,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  exact edited (s := {s with order}) old write _ rfl

/-- Placement tests the flag that the graph stores for the body. -/
private theorem placed {j} (old : Filed g s (some i))
    (call : scope.deferred.Scopes.enter_region s g i j = .ok t) : Filed g t none := by
  unfold scope.deferred.Scopes.enter_region at call
  obtain ⟨a,stored,call⟩ := returned call
  obtain ⟨⟨u,_⟩,make,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  refine edited ?_ write _ rfl
  intro j l b f k read arm body pending _
  split at make
  · obtain ⟨v,push,make⟩ := returned make
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    change j ∈ v.val
    rw [appended push,List.mem_append,List.mem_singleton]
    by_cases here : j = i
    · exact .inr here
    · exact .inl (old j l b f k read arm body pending fun eq => here (Option.some.inj eq))
  next idle =>
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    refine old j l b f k read arm body pending fun eq => idle ?_
    rw [Option.some.inj eq,(Admit.body_iff ..).mp stored] at body
    rwa [Option.some.inj body]

private theorem enter {e : scope.Entry} (old : Filed g x.scopes none)
    (run : scope.Builder.enter x g e = .ok y) : Filed g y.scopes none := by
  unfold scope.Builder.enter at run
  obtain ⟨l,_,run⟩ := returned run
  by_cases used : core.option.Option.is_some l.ingress = true
  · simp only [ite_eq_left used] at run
    cases Result.ok_injective run
    exact old
  simp only [ite_eq_right used] at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨⟨p,_⟩,_,run⟩ := returned run
  obtain ⟨_,register,run⟩ := returned run
  obtain ⟨_,enlist,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,region,run⟩ := returned run
  obtain ⟨⟨level,back⟩,write,run⟩ := returned run
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨⟨z,b⟩,changed,run⟩ := returned run
  have adopted : z = back {level with children := v} := by
    split at changed <;> exact (Prod.mk.inj (Result.ok_injective changed)).1.symm
  let next := {x with scopes := z,prelude := p}
  have eq : y.scopes = z := by
    cases b with
    | true => exact Enrollment.family next g e.body e.parent y run
    | false => exact Enrollment.ordinary next g e.body a.opens y run
  rw [eq,adopted]
  exact edited (placed (enlisted (registered old register fun _ _ _ => rfl) enlist) region)
    write _ rfl

private theorem visit {n r} (old : Filed g x.scopes none)
    (run : scope.Builder.visit x g n r = .ok y) : Filed g y.scopes none := by
  unfold scope.Builder.visit at run
  obtain ⟨⟨_,back⟩,_,run⟩ := returned run
  obtain ⟨⟨o,fill⟩,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some slot =>
    cases slot
    case some => cases Result.ok_injective run; exact old
    obtain ⟨⟨l,_⟩,write,run⟩ := returned run
    obtain ⟨v,_,run⟩ := returned run
    obtain ⟨a,_,run⟩ := returned run
    have kept := edited (s := {x.scopes with sites := back (fill (some (some r)))}) old write
      {l with occurrences := v} rfl
    generalize a.term = term at run
    cases term
    case Block =>
      cases op : r.in_open <;> rw [op] at run <;> rw [Enrollment.begins run] <;> exact kept
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact kept

private theorem step {item} (old : Filed g x.scopes none)
    (run : scope.Builder.step x g item = .ok y) : Filed g y.scopes none := by
  unfold scope.Builder.step at run
  cases item with
  | Enter => exact enter old run
  | Visit => exact visit old run
  | Children =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    rcases o with _|⟨_,_⟩
    · cases Result.ok_injective run; exact old
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact old

private theorem loop (g : graph.Graph) :
    ∀ x : scope.Builder, Filed g x.scopes none → Returns
      (fun p : scope.Scopes × prelude.Prelude => Filed g p.1 none)
      (scope.Builder.run_loop x g) := by
  apply scope.Builder.run_loop.fixpoint_induct g
    (motive := fun loop => ∀ x : scope.Builder, Filed g x.scopes none → Returns
      (fun p : scope.Scopes × prelude.Prelude => Filed g p.1 none) (loop x))
  · frame_admissible
  · intro loop ih x old p run
    dsimp only at run
    obtain ⟨⟨o,w⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact old
    | some item =>
      obtain ⟨y,action,run⟩ := returned run
      exact ih y (step (x := {x with work := w}) old action) p run

end SourcePendingRegion

open SourcePendingRegion in
/-- After any returned build, a body that entered as an arm and is
pending in the graph is one of the recorded regions. The source root
may be absent and no order of entry is assumed. -/
theorem source_pending_region {g : graph.Graph} {p : prelude.Prelude}
    {entry : Option graph.Instance} {s : scope.Scopes} {i : graph.Instance}
    {l : scope.Level} {b : graph.Algorithm} {f k}
    (call : scope.build g p entry = .ok s)
    (level : s.levels.val[i.val]? = some l)
    (arm : l.ingress = some (.Arm f k))
    (body : g.bodies.val[i.val]? = some b)
    (pending : b.pending = true) :
    i ∈ s.regions.val := by
  obtain ⟨_,empty,new,extend,_,_,blank⟩ := unbound g
  unfold scope.build at call
  simp only [new,extend,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,top,call⟩ := returned call
  obtain ⟨m,math,call⟩ := returned call
  obtain ⟨x,beginAt,call⟩ := returned call
  have start : x.scopes = m := by
    cases entry with
    | none => cases Result.ok_injective beginAt; rfl
    | some i => exact Enrollment.begins beginAt
  have first : Filed g empty none := by
    intro j a b f k read arm
    rw [blank.levels] at read
    cases List.eq_of_mem_replicate (List.mem_of_getElem? read)
    cases arm
  have ready : Filed g x.scopes none := by
    rw [start]
    refine registered (registered first top ?_) math ?_ <;> intro _ _ eq <;> cases eq
  unfold scope.Builder.run at call
  obtain ⟨⟨q,r⟩,run,call⟩ := returned call
  change inspected q g r = Result.ok s at call
  have kept := inspection_keeps_sites call
  have same := congrArg (fun ls : List scope.Level => ls[i.val]?) kept.levels
  simp only [List.getElem?_map,level,Option.map_some] at same
  obtain ⟨prior,read,eq⟩ := Option.map_eq_some_iff.mp same.symm
  rw [kept.regions]
  exact loop g x ready (q,r) run i prior b f k read
    ((congrArg scope.Level.ingress eq).trans arm) body pending (Option.some_ne_none i)

end RustM4.Clauses
