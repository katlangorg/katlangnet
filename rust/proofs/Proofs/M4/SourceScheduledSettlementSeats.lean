import Proofs.M4.ExtentKeys
import Proofs.M4.FirstExclusions
import Proofs.M4.SourceScheduledSettlementCycles

/-! The place of a body names that body. The scope builder numbers a level
only when it adds the body to the order, and no other step changes a serial
number, the order or the count of earlier bodies, which starts at zero. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas.Std katlang_kernel RustM2 Ownership Enrollment Access.Root Lookup.Census

variable {g : graph.Graph} {s t : scope.Scopes} {x y : scope.Builder} {i : graph.Instance}
  {l : scope.Level}

/-- A serial number counts the order up to its body. -/
structure Posed (s : scope.Scopes) : Prop where
  earlier : s.earlier = 0#usize
  places : ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → l.serial.val = 0 ∨
    ∃ k, l.serial.val = k + 1 ∧ s.order.val[k]? = some i

section Rows

open scope.Level

variable (g : graph.Graph) (owner : graph.Instance) (output : Slice graph.Node)

private theorem before (limit : Usize) :
    ∀ (x : scope.Level) i, Returns (fun p : scope.Level × Usize => p.1.serial = x.serial)
      (rows_loop0_loop0 x owner output i limit) := by
  apply rows_loop0_loop0.fixpoint_induct owner output limit
    (motive := fun loop => ∀ (x : scope.Level) i,
      Returns (fun p : scope.Level × Usize => p.1.serial = x.serial) (loop x i))
  · frame_admissible
  · intro loop ih x i p run
    dsimp only at run
    split at run
    · split at run
      · obtain ⟨o,_,run⟩ := returned run
        obtain ⟨y,edit,run⟩ := returned run
        obtain ⟨j,_,run⟩ := returned run
        apply (ih y j p run).trans
        cases o with
        | none => cases Result.ok_injective edit; rfl
        | some n =>
          obtain ⟨v,_,edit⟩ := returned edit
          cases Result.ok_injective edit
          rfl
      · cases Result.ok_injective run; rfl
    · cases Result.ok_injective run; rfl

private theorem values : ∀ it (x : scope.Level),
    Returns (fun y : scope.Level => y.serial = x.serial) (rhs_loop it x owner) := by
  apply rhs_loop.fixpoint_induct owner (motive := fun loop => ∀ it (x : scope.Level),
    Returns (fun y : scope.Level => y.serial = x.serial) (loop it x))
  · frame_admissible
  · intro loop ih it x y run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some n =>
      obtain ⟨v,_,run⟩ := returned run
      exact ih j {x with written := v} y run

private theorem assignment (x : scope.Level) :
    Returns (fun y : scope.Level => y.serial = x.serial) (rhs x g owner) := by
  unfold rhs
  refine Deferred.observe fun _ => ?_
  refine Deferred.observe fun _ => ?_
  exact Deferred.observe fun it => values owner it x

private theorem groups : ∀ it (x : scope.Level) i,
    Returns (fun p : scope.Level × Usize => p.1.serial = x.serial)
      (rows_loop0 it x g owner output i) := by
  apply rows_loop0.fixpoint_induct g owner output (motive := fun loop => ∀ it (x : scope.Level) i,
    Returns (fun p : scope.Level × Usize => p.1.serial = x.serial) (loop it x i))
  · frame_admissible
  · intro loop ih it x i pair run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some m =>
      obtain ⟨p,_,run⟩ := returned run
      obtain ⟨a,_,run⟩ := returned run
      split at run
      · exact ih j x i pair run
      split at run
      · obtain ⟨⟨z,k⟩,part,run⟩ := returned run
        obtain ⟨y,r,run⟩ := returned run
        exact (ih j y k pair run).trans
          ((assignment g p.body z y r).trans (before owner output _ x i _ part))
      · exact ih j x i pair run
      · exact ih j x i pair run

private theorem outputs : ∀ i (x : scope.Level),
    Returns (fun y : scope.Level => y.serial = x.serial) (rows_loop1 i x owner output) := by
  apply rows_loop1.fixpoint_induct owner output (motive := fun loop => ∀ i (x : scope.Level),
    Returns (fun y : scope.Level => y.serial = x.serial) (loop i x))
  · frame_admissible
  · intro loop ih i x y run
    dsimp only at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; rfl
    | some n =>
      obtain ⟨v,_,run⟩ := returned run
      obtain ⟨j,_,run⟩ := returned run
      exact ih j {x with written := v} y run

private theorem recorded_rows (x : scope.Level) :
    Returns (fun y : scope.Level => y.serial = x.serial) (rows x g owner) := by
  unfold rows
  intro y run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨output,_,run⟩ := returned run
  obtain ⟨it,_,run⟩ := returned run
  obtain ⟨⟨z,j⟩,built,run⟩ := returned run
  exact (outputs owner output j z y run).trans (groups g owner output it x _ _ built)

end Rows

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

private theorem Posed.put (h : Posed s) (read : s.levels.val[i.val]? = some l) {v : scope.Level}
    (same : v.serial = l.serial) : Posed (locate s i v) := by
  refine ⟨h.earlier,fun j x hit => ?_⟩
  change (RustM3.write s.levels i v).val[j.val]? = some x at hit
  rw [RustM3.write_val] at hit
  by_cases eq : i.val = j.val
  · obtain rfl : i = j := UScalar.eq_of_val_eq eq
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at hit
    cases Option.some.inj hit
    rw [same]
    exact h.places i l read
  · rw [List.getElem?_set_ne eq] at hit
    exact h.places j x hit

private theorem enlisted (h : Posed s) (call : scope.Scopes.enlist s i = .ok t) : Posed t := by
  rw [scope.Scopes.enlist] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨n,sum,call⟩ := returned call
  obtain ⟨⟨l,back⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  cases Result.ok_injective sum
  have size := appended push
  obtain ⟨read,rfl⟩ := edited write
  refine ⟨h.earlier,fun j x hit => ?_⟩
  change (RustM3.write s.levels i _).val[j.val]? = some x at hit
  rw [RustM3.write_val] at hit
  change _ ∨ ∃ k, _ ∧ v.val[k]? = some j
  by_cases eq : i.val = j.val
  · obtain rfl : i = j := UScalar.eq_of_val_eq eq
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at hit
    cases Option.some.inj hit
    refine .inr ⟨s.order.val.length,?_,by rw [size]; simp⟩
    have most := v.property
    have count : (alloc.vec.Vec.len v).val = s.order.val.length + 1 := by
      simp [size]
    change (core.num.Usize.saturating_add s.earlier (alloc.vec.Vec.len v)).val = _
    rw [RustM3.add_val _ _ (by rw [h.earlier]; simp),h.earlier,count]
    simp
  · rw [List.getElem?_set_ne eq] at hit
    rcases h.places j x hit with none | ⟨k,serial,at_⟩
    · exact .inl none
    · exact .inr ⟨k,serial,by
        rw [size,List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).choose]; exact at_⟩

private theorem region {j} (h : Posed s)
    (call : scope.deferred.Scopes.enter_region s g i j = .ok t) : Posed t := by
  rw [scope.deferred.Scopes.enter_region] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨u,_⟩,make,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨read,rfl⟩ := edited write
  refine Posed.put (s := u) ?_ read rfl
  split at make
  · obtain ⟨_,_,make⟩ := returned make
    obtain ⟨_,_,make⟩ := returned make
    cases Result.ok_injective make
    exact ⟨h.earlier,h.places⟩
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  exact ⟨h.earlier,h.places⟩

private theorem members (g : graph.Graph) (owner : graph.Instance) : ∀ it (s : scope.Scopes),
    Returns (fun t => Posed s → Posed t) (scope.Scopes.register_loop it s g owner) := by
  apply scope.Scopes.register_loop.fixpoint_induct g owner
    (motive := fun loop => ∀ it (s : scope.Scopes), Returns (fun t => Posed s → Posed t) (loop it s))
  · frame_admissible
  · intro loop ih it s t run h
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some m =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,index⟩,_,run⟩ := returned run
      exact ih j {s with properties := index} t run ⟨h.earlier,h.places⟩

private theorem pattern (s : scope.Scopes) (id : graph.Patterns) (p : graph.Pattern) :
    Returns (fun t => Posed s → Posed t) (scope.Scopes.register_pattern s id p) := by
  unfold scope.Scopes.register_pattern
  cases p.kind <;> try exact Deferred.final fun h => h
  intro t call h
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨h.earlier,h.places⟩

private theorem signature (g : graph.Graph) (id : graph.Patterns) : ∀ s w,
    Returns (fun t => Posed s → Posed t) (scope.Scopes.register_signature_loop g s id w) := by
  apply scope.Scopes.register_signature_loop.fixpoint_induct g id
    (motive := fun loop => ∀ s w, Returns (fun t => Posed s → Posed t) (loop s w))
  · frame_admissible
  · intro loop ih s w u run h
    dsimp only at run
    obtain ⟨⟨o,w'⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some p =>
      obtain ⟨t,put,run⟩ := returned run
      exact ih t w' u run (pattern s id p t put h)

private theorem registered {owner parent how id} (h : Posed s)
    (call : scope.Scopes.register s g owner parent how id = .ok t) : Posed t := by
  rw [scope.Scopes.register] at call
  obtain ⟨⟨l,back⟩,write,call⟩ := returned call
  obtain ⟨read,rfl⟩ := edited write
  obtain ⟨l',written,call⟩ := returned call
  have serial := recorded_rows g owner _ l' written
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨it,_,call⟩ := returned call
  obtain ⟨u,put,call⟩ := returned call
  have first : Posed u := members g owner it _ u put (h.put read serial)
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  rcases o with _|(_|_)
  · cases Result.ok_injective call
    exact ⟨first.earlier,first.places⟩
  · unfold scope.Scopes.register_signature at call
    obtain ⟨w,_,call⟩ := returned call
    exact signature g _ _ w t call ⟨first.earlier,first.places⟩
  · cases Result.ok_injective call
    exact ⟨first.earlier,first.places⟩

private theorem entered {e : scope.Entry} (h : Posed x.scopes)
    (run : scope.Builder.enter x g e = .ok y) : Posed y.scopes := by
  unfold scope.Builder.enter at run
  obtain ⟨l,_,run⟩ := returned run
  by_cases used : core.option.Option.is_some l.ingress = true
  · simp only [ite_eq_left used] at run
    cases Result.ok_injective run
    exact h
  simp only [ite_eq_right used] at run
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
  exact (region (enlisted (registered h register) put) seen).put read rfl

private theorem visited {n r} (h : Posed x.scopes)
    (run : scope.Builder.visit x g n r = .ok y) : Posed y.scopes := by
  unfold scope.Builder.visit at run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some slot =>
    cases slot
    case some =>
      cases Result.ok_injective run
      exact ⟨h.earlier,h.places⟩
    obtain ⟨⟨l,_⟩,write,run⟩ := returned run
    obtain ⟨v,_,run⟩ := returned run
    obtain ⟨a,_,run⟩ := returned run
    obtain ⟨read,rfl⟩ := edited write
    have same : ∀ u : scope.Scopes, u.levels = x.scopes.levels → u.order = x.scopes.order →
        u.earlier = x.scopes.earlier → Posed (locate u r.owner {l with occurrences := v}) :=
      fun u levels order earlier => Posed.put (l := l)
        ⟨earlier.trans h.earlier,by rw [levels,order]; exact h.places⟩
        (by rw [levels]; exact read) rfl
    generalize a.term = term at run
    cases term
    case Block =>
      cases op : r.in_open <;> rw [op] at run <;> rw [begins run] <;> exact same _ rfl rfl rfl
    all_goals
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact same _ rfl rfl rfl

private theorem worked {item} (h : Posed x.scopes) (run : scope.Builder.step x g item = .ok y) :
    Posed y.scopes := by
  unfold scope.Builder.step at run
  cases item with
  | Enter => exact entered h run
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

private theorem finished (g : graph.Graph) : ∀ x : scope.Builder, Returns
    (fun p : scope.Scopes × prelude.Prelude => Posed x.scopes → Posed p.1)
    (scope.Builder.run_loop x g) := by
  apply scope.Builder.run_loop.fixpoint_induct g (motive := fun loop => ∀ x : scope.Builder,
    Returns (fun p : scope.Scopes × prelude.Prelude => Posed x.scopes → Posed p.1) (loop x))
  · frame_admissible
  · intro loop ih x p run h
    dsimp only at run
    obtain ⟨⟨o,w⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some item =>
      obtain ⟨y,action,run⟩ := returned run
      exact ih y p run (worked (x := {x with work := w}) h action)

private theorem blank {u} (make : scope.Scopes.new = .ok s)
    (expand : scope.Scopes.extend s g = .ok u) : Posed u := by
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
  refine ⟨rfl,fun i l hit => .inl ?_⟩
  rw [levels] at hit
  have mem := List.mem_of_getElem? hit
  simp only [alloc.vec.Vec.new] at mem
  cases List.eq_of_mem_replicate mem
  rfl

/-- Every place that the scope builder gives names its body. -/
theorem build_seats {p entry} (built : scope.build g p entry = .ok t) : Seated g t := by
  rw [scope.build] at built
  obtain ⟨_,init,built⟩ := returned built
  obtain ⟨_,expand,built⟩ := returned built
  obtain ⟨_,_,built⟩ := returned built
  obtain ⟨_,top,built⟩ := returned built
  obtain ⟨s,math,built⟩ := returned built
  obtain ⟨x,beginAt,built⟩ := returned built
  have start : x.scopes = s := by
    cases entry with
    | none => cases Result.ok_injective beginAt; rfl
    | some i => exact begins beginAt
  rw [scope.Builder.run] at built
  obtain ⟨⟨q,r⟩,run,built⟩ := returned built
  change inspected q g r = Result.ok t at built
  have last : Posed q := finished g x (q,r) run
    (by rw [start]; exact registered (registered (blank init expand) top) math)
  have kept := inspection_keeps_sites built
  intro a k _ place
  rw [scope.Scopes.place] at place
  obtain ⟨l,level,place⟩ := returned place
  have read : t.levels.val[a.val]? = some l := by
    cases atId : t.levels.val[a.val]? with
    | none => simp [scope.Scopes.level,fetch,deref_val,atId] at level
    | some l' =>
      simp only [scope.Scopes.level,fetch,deref_val,atId,bind_ok] at level
      rw [Result.ok_injective level]
  have same := congrArg (·[a.val]?) kept.levels
  simp only [List.getElem?_map,read,Option.map_some] at same
  obtain ⟨old,found,equal⟩ := Option.map_eq_some_iff.mp same.symm
  have serial : (Deferred.permanent old).serial = (Deferred.permanent l).serial := by rw [equal]
  change old.serial = l.serial at serial
  have zero : t.earlier.val = 0 := by rw [kept.earlier,last.earlier]; rfl
  split at place
  · next high =>
    have high : l.serial.val > t.earlier.val := high
    have value : l.serial.val - 1 = k.val := by
      simp only [lift,bind_ok] at place
      rw [← Option.some.inj (Result.ok_injective place),RustM3.sub_val,RustM3.sub_val,zero]
      rfl
    rw [kept.order]
    rcases last.places a old found with none | ⟨j,count,at_⟩
    · rw [serial] at none
      omega
    rw [serial] at count
    rw [← value,count]
    exact at_
  · cases Result.ok_injective place

end RustM4.Configured.SourceScheduledSettlement
