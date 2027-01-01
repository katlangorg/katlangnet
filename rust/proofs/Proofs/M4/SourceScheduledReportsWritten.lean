import Proofs.M4.ExtentKeys
import Proofs.M4.FirstExclusions
import Proofs.M4.SourceScheduledSettlementSeats
import Proofs.M4.ScopeRowsCost

/-! The rows of every level, the two outer ones included. The scope builder
records the rows of a body when it registers its level, once, and no other
step changes them. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas.Std katlang_kernel RustM2 Ownership Enrollment Access.Root Lookup.Census

variable {g : graph.Graph} {s t : scope.Scopes} {x y : scope.Builder} {i : graph.Instance}
  {l : scope.Level} {M N : graph.Instance → Prop}

/-- A level is free and empty, or it has the rows of its body. -/
structure Rowed (g : graph.Graph) (M : graph.Instance → Prop) (s : scope.Scopes) : Prop where
  rows : ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l →
    (l.ingress = none ∧ l.written.val = []) ∨
      (l.ingress ≠ none ∧ Ownership.Written g i l.written.val ∧ M i)

theorem Rowed.weaken (h : Rowed g M s) (le : ∀ i, M i → N i) : Rowed g N s :=
  ⟨fun i l read => (h.rows i l read).imp id fun ⟨a,b,c⟩ => ⟨a,b,le i c⟩⟩

/-- The rows that a free level gets. -/
private theorem recorded (links : Edges g)
    (room : ∀ a ∈ g.bodies.val, rowCount g a ≤ Usize.max) {y : scope.Level}
    (nil : l.written.val = []) (run : scope.Level.rows l g i = .ok y) :
    ∃ v, y = {l with written := v} ∧ Ownership.Written g i v.val := by
  obtain ⟨a,read⟩ : ∃ a, g.bodies.val[i.val]? = some a := by
    have run' := run
    unfold scope.Level.rows at run'
    obtain ⟨a,read,_⟩ := returned run'
    exact ⟨a,(Admit.body_iff ..).mp read⟩
  have mem := List.mem_of_getElem? read
  have out := List.getElem?_eq_getElem (links.entries a mem).2.1
  have width := containsRows.length (g := g) ⟨_,out,rfl⟩
  have fits := room a mem
  unfold rowCount at fits
  obtain ⟨v,rows,call,eq,written⟩ := written_rows (l := l) read ⟨_,out,rfl⟩
    (holder_sizes links mem) (by
      rw [nil,width]
      unfold total at fits
      simpa using fits)
  cases Result.ok_injective (call.symm.trans run)
  refine ⟨v,rfl,?_⟩
  rw [eq,nil]
  simpa using written

private theorem edited {back : scope.Level → scope.Scopes}
    (call : scope.Scopes.edit s i = .ok (l,back)) :
    s.levels.val[i.val]? = some l ∧ back = locate s i := by
  cases atId : s.levels.val[i.val]? with
  | none =>
    have get : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice scope.Level) s.levels.slice i =
        .ok (s.levels.val[i.val]?,s.levels.slice.set_opt i) := RustM3.update _ _
    simp [scope.Scopes.edit,lift,alloc.vec.Vec.deref_mut,get,atId] at call
  | some a =>
    cases Result.ok_injective (call.symm.trans (Ownership.edit atId))
    exact ⟨rfl,rfl⟩

private theorem Rowed.put (h : Rowed g M s) (read : s.levels.val[i.val]? = some l)
    {v : scope.Level} (one : v.ingress = l.ingress) (two : v.written = l.written) :
    Rowed g M (locate s i v) := by
  refine ⟨fun j x hit => ?_⟩
  change (RustM3.write s.levels i v).val[j.val]? = some x at hit
  rw [RustM3.write_val] at hit
  by_cases eq : i.val = j.val
  · obtain rfl : i = j := UScalar.eq_of_val_eq eq
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at hit
    cases Option.some.inj hit
    rw [one,two]
    exact h.rows i l read
  · rw [List.getElem?_set_ne eq] at hit
    exact h.rows j x hit

private theorem enlisted (h : Rowed g (fun j => j = i ∨ j ∈ s.order.val ∨ N j) s)
    (call : scope.Scopes.enlist s i = .ok t) : Rowed g (fun j => j ∈ t.order.val ∨ N j) t := by
  rw [scope.Scopes.enlist] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨n,sum,call⟩ := returned call
  obtain ⟨⟨l,back⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  have size := appended push
  obtain ⟨read,rfl⟩ := edited write
  have first : Rowed g (fun j => j ∈ v.val ∨ N j) {s with order := v} :=
    Rowed.weaken (N := fun j => j ∈ v.val ∨ N j) ⟨h.rows⟩ (by
      rintro j (rfl | old | other)
      · exact .inl (by rw [size]; simp)
      · exact .inl (by rw [size]; exact List.mem_append_left _ old)
      · exact .inr other)
  exact first.put read rfl rfl

private theorem region {j} (h : Rowed g M s)
    (call : scope.deferred.Scopes.enter_region s g i j = .ok t) :
    Rowed g M t ∧ t.order = s.order := by
  rw [scope.deferred.Scopes.enter_region] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨u,_⟩,make,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨read,rfl⟩ := edited write
  suffices first : Rowed g M u ∧ u.order = s.order from ⟨first.1.put read rfl rfl,first.2⟩
  split at make
  · obtain ⟨_,_,make⟩ := returned make
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    exact ⟨⟨h.rows⟩,rfl⟩
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  exact ⟨⟨h.rows⟩,rfl⟩

private theorem members (g : graph.Graph) (M : graph.Instance → Prop) (owner : graph.Instance) :
    ∀ it (s : scope.Scopes),
      Returns (fun t => Rowed g M s → Rowed g M t ∧ t.order = s.order) (scope.Scopes.register_loop it s g owner) := by
  apply scope.Scopes.register_loop.fixpoint_induct g owner (motive := fun loop => ∀ it
    (s : scope.Scopes), Returns (fun t => Rowed g M s → Rowed g M t ∧ t.order = s.order) (loop it s))
  · frame_admissible
  · intro loop ih it s t run h
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨h,rfl⟩
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,index⟩,_,run⟩ := returned run
      exact ih j {s with properties := index} t run ⟨h.rows⟩

private theorem pattern (g : graph.Graph) (M : graph.Instance → Prop) (s : scope.Scopes)
    (id : graph.Patterns) (p : graph.Pattern) :
    Returns (fun t => Rowed g M s → Rowed g M t ∧ t.order = s.order) (scope.Scopes.register_pattern s id p) := by
  unfold scope.Scopes.register_pattern
  cases p.kind <;> try exact Deferred.final fun h => ⟨h,rfl⟩
  intro t call h
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨⟨h.rows⟩,rfl⟩

private theorem signature (g : graph.Graph) (M : graph.Instance → Prop) (id : graph.Patterns) :
    ∀ s w, Returns (fun t => Rowed g M s → Rowed g M t ∧ t.order = s.order)
      (scope.Scopes.register_signature_loop g s id w) := by
  apply scope.Scopes.register_signature_loop.fixpoint_induct g id (motive := fun loop => ∀ s w,
    Returns (fun t => Rowed g M s → Rowed g M t ∧ t.order = s.order) (loop s w))
  · frame_admissible
  · intro loop ih s w u run h
    dsimp only at run
    obtain ⟨⟨o,w'⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨h,rfl⟩
    | some p =>
      obtain ⟨t,put,run⟩ := returned run
      obtain ⟨one,same⟩ := pattern g M s id p t put h
      obtain ⟨two,still⟩ := ih t w' u run one
      exact ⟨two,still.trans same⟩

/-- A free level gets the rows of its body. -/
private theorem registered (links : Edges g)
    (room : ∀ a ∈ g.bodies.val, rowCount g a ≤ Usize.max) {owner parent how sig} (h : Rowed g M s)
    (free : ∀ l, s.levels.val[owner.val]? = some l → l.ingress = none)
    (call : scope.Scopes.register s g owner parent how sig = .ok t) :
    Rowed g (fun j => j = owner ∨ M j) t ∧ t.order = s.order := by
  rw [scope.Scopes.register] at call
  obtain ⟨⟨l,back⟩,write,call⟩ := returned call
  obtain ⟨read,rfl⟩ := edited write
  obtain ⟨l',written,call⟩ := returned call
  have nil : l.written.val = [] := by
    rcases h.rows owner l read with ⟨_,nil⟩ | ⟨used,_⟩
    · exact nil
    · exact (used (free l read)).elim
  obtain ⟨v,rfl,form⟩ := recorded links room (by exact nil) written
  have base : Rowed g (fun j => j = owner ∨ M j)
      (locate s owner {l with parent, ingress := some how, signature := sig, written := v}) := by
    refine ⟨fun j x hit => ?_⟩
    change (RustM3.write s.levels owner _).val[j.val]? = some x at hit
    rw [RustM3.write_val] at hit
    by_cases eq : owner.val = j.val
    · obtain rfl : owner = j := UScalar.eq_of_val_eq eq
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at hit
      cases Option.some.inj hit
      exact .inr ⟨by simp,form,.inl rfl⟩
    · rw [List.getElem?_set_ne eq] at hit
      exact (h.rows j x hit).imp id fun ⟨a,b,c⟩ => ⟨a,b,.inr c⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨it,_,call⟩ := returned call
  obtain ⟨u,put,call⟩ := returned call
  obtain ⟨first,same⟩ := members g _ owner it _ u put base
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  rcases o with _|(_|_)
  · cases Result.ok_injective call
    exact ⟨⟨first.rows⟩,same⟩
  · unfold scope.Scopes.register_signature at call
    obtain ⟨w,_,call⟩ := returned call
    obtain ⟨last,still⟩ := signature g _ _ _ w t call ⟨first.rows⟩
    exact ⟨last,still.trans same⟩
  · cases Result.ok_injective call
    exact ⟨⟨first.rows⟩,same⟩

/-- The state between two tasks of the builder. -/
private abbrev Ready (g : graph.Graph) (N : graph.Instance → Prop) (s : scope.Scopes) : Prop :=
  Rowed g (fun j => j ∈ s.order.val ∨ N j) s

private theorem entered (links : Edges g) (room : ∀ a ∈ g.bodies.val, rowCount g a ≤ Usize.max)
    {e : scope.Entry} (h : Ready g N x.scopes) (run : scope.Builder.enter x g e = .ok y) :
    Ready g N y.scopes := by
  unfold scope.Builder.enter at run
  obtain ⟨l,level,run⟩ := returned run
  by_cases used : core.option.Option.is_some l.ingress = true
  · simp only [ite_eq_left used] at run
    cases Result.ok_injective run
    exact h
  simp only [ite_eq_right used] at run
  have free : ∀ l, x.scopes.levels.val[e.body.val]? = some l → l.ingress = none := by
    intro l' read
    cases Option.some.inj (((SourceScheduledTables.level_iff _).mp level).symm.trans read)
    cases way : l.ingress with
    | none => rfl
    | some _ => exact (used (by rw [way]; rfl)).elim
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨⟨p,_⟩,_,run⟩ := returned run
  obtain ⟨_,register,run⟩ := returned run
  obtain ⟨_,put,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,seen,run⟩ := returned run
  obtain ⟨⟨level,back⟩,editAt,run⟩ := returned run
  obtain ⟨v,_,run⟩ := returned run
  obtain ⟨⟨z,b⟩,changed,run⟩ := returned run
  have stored : z = back {level with children := v} := by
    split at changed <;> exact (Prod.mk.inj (Result.ok_injective changed)).1.symm
  let next := {x with scopes := z,prelude := p}
  have eq : y.scopes = z := by
    cases b with
    | true => exact family next g e.body e.parent y run
    | false => exact ordinary next g e.body a.opens y run
  obtain ⟨read,rfl⟩ := edited editAt
  rw [eq,stored]
  obtain ⟨one,same⟩ := registered links room h free register
  have two := enlisted (N := N) (one.weaken (by
    rintro j (rfl | old)
    · exact .inl rfl
    · exact .inr (by rw [same]; exact old))) put
  obtain ⟨three,keep⟩ := region two seen
  have last := three.put (v := {level with children := v}) read rfl rfl
  refine last.weaken fun j hit => hit.imp (fun hit => ?_) id
  rw [← keep] at hit
  exact hit

private theorem visited {n r} (h : Ready g N x.scopes)
    (run : scope.Builder.visit x g n r = .ok y) : Ready g N y.scopes := by
  unfold scope.Builder.visit at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some slot =>
    cases slot
    case some =>
      cases Result.ok_injective run
      exact ⟨h.rows⟩
    obtain ⟨⟨l,_⟩,write,run⟩ := returned run
    obtain ⟨v,_,run⟩ := returned run
    obtain ⟨a,_,run⟩ := returned run
    obtain ⟨read,rfl⟩ := edited write
    have same : ∀ u : scope.Scopes, u.levels = x.scopes.levels → u.order = x.scopes.order →
        Ready g N (locate u r.owner {l with occurrences := v}) := by
      intro u levels order
      have first : Rowed g (fun j => j ∈ u.order.val ∨ N j) u :=
        ⟨by rw [levels,order]; exact h.rows⟩
      exact first.put (l := l) (by rw [levels]; exact read) rfl rfl
    generalize a.term = term at run
    cases term
    case Block =>
      cases op : r.in_open <;> rw [op] at run <;> rw [begins run] <;> exact same _ rfl rfl
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact same _ rfl rfl

private theorem worked (links : Edges g) (room : ∀ a ∈ g.bodies.val, rowCount g a ≤ Usize.max)
    {item} (h : Ready g N x.scopes) (run : scope.Builder.step x g item = .ok y) :
    Ready g N y.scopes := by
  unfold scope.Builder.step at run
  cases item with
  | Enter => exact entered links room h run
  | Visit => exact visited h run
  | Children =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    rcases o with _|⟨_,_⟩
    · cases Result.ok_injective run; exact h
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact h

private theorem finished (links : Edges g) (room : ∀ a ∈ g.bodies.val, rowCount g a ≤ Usize.max)
    (N : graph.Instance → Prop) : ∀ x : scope.Builder, Returns
      (fun p : scope.Scopes × prelude.Prelude => Ready g N x.scopes → Ready g N p.1)
      (scope.Builder.run_loop x g) := by
  apply scope.Builder.run_loop.fixpoint_induct g (motive := fun loop => ∀ x : scope.Builder,
    Returns (fun p : scope.Scopes × prelude.Prelude => Ready g N x.scopes → Ready g N p.1) (loop x))
  · frame_admissible
  · intro loop ih x p run h
    dsimp only at run
    obtain ⟨⟨o,w⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some item =>
      obtain ⟨y,action,run⟩ := returned run
      exact ih y p run (worked links room (x := {x with work := w}) h action)

private theorem blank {u} (make : scope.Scopes.new = .ok s)
    (expand : scope.Scopes.extend s g = .ok u) : Rowed g (fun _ => False) u ∧ u.order.val = [] := by
  obtain ⟨_,build,levels⟩ := new_levels g s rfl
  simp only [scope.Scopes.extend,build,padded,bind_ok,uncurry_apply_pair] at expand
  obtain ⟨_,_,expand⟩ := returned expand
  obtain ⟨_,_,expand⟩ := returned expand
  cases Result.ok_injective expand
  rw [scope.Scopes.new] at make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  refine ⟨⟨fun i l hit => .inl ?_⟩,rfl⟩
  rw [levels] at hit
  have mem := List.mem_of_getElem? hit
  simp only [alloc.vec.Vec.new] at mem
  cases List.eq_of_mem_replicate mem
  exact ⟨rfl,rfl⟩

/-- Every level is empty or has the rows of its body, and then its body is in
the order or is one of the two outer ones. -/
theorem build_rows (links : Edges g) (room : ∀ a ∈ g.bodies.val, rowCount g a ≤ Usize.max)
    {p : prelude.Prelude} (apart : p.owner ≠ p.math) {entry}
    (built : scope.build g p entry = .ok t) : ∀ (i : graph.Instance) l,
      t.levels.val[i.val]? = some l → l.written.val = [] ∨
        (Ownership.Written g i l.written.val ∧ (i ∈ t.order.val ∨ i = p.math ∨ i = p.owner)) := by
  rw [scope.build] at built
  obtain ⟨_,init,built⟩ := returned built
  obtain ⟨b,expand,built⟩ := returned built
  obtain ⟨_,_,built⟩ := returned built
  obtain ⟨first,top,built⟩ := returned built
  obtain ⟨s,math,built⟩ := returned built
  obtain ⟨x,beginAt,built⟩ := returned built
  have start : x.scopes = s := by
    cases entry with
    | none => cases Result.ok_injective beginAt; rfl
    | some i => exact begins beginAt
  rw [scope.Builder.run] at built
  obtain ⟨⟨q,r⟩,run,built⟩ := returned built
  change inspected q g r = Result.ok t at built
  obtain ⟨none_,empty⟩ := blank (g := g) init expand
  obtain ⟨one,order1⟩ := registered links room none_ (by
    intro l read
    rcases none_.rows _ l read with ⟨free,_⟩ | ⟨_,_,no⟩
    · exact free
    · exact no.elim) top
  obtain ⟨two,order2⟩ := registered links room one (by
    intro l read
    rcases one.rows _ l read with ⟨free,_⟩ | ⟨_,_,same⟩
    · exact free
    · exact (apart (same.resolve_right id).symm).elim) math
  have last : Ready g (fun j => j = p.math ∨ j = p.owner) q := finished links room _ x (q,r) run
    (by
      rw [start]
      exact two.weaken fun j hit => .inr (hit.imp id fun h => h.resolve_right id))
  have kept := inspection_keeps_sites built
  intro i l read
  have same := congrArg (·[i.val]?) kept.levels
  simp only [List.getElem?_map,read,Option.map_some] at same
  obtain ⟨old,found,equal⟩ := Option.map_eq_some_iff.mp same.symm
  have rows : (Deferred.permanent old).written = (Deferred.permanent l).written := by rw [equal]
  change old.written = l.written at rows
  rw [← rows,kept.order]
  rcases last.rows i old found with ⟨_,nil⟩ | ⟨_,form,place⟩
  · exact .inl nil
  · exact .inr ⟨form,place⟩

end RustM4.Configured.SourceScheduledReports
