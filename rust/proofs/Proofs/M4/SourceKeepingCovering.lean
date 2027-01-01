import Proofs.M4.SourceKeepingNames
import Proofs.M4.SourceScheduledChecksCover

/-! Completion walks every parameter list of an enrolled body once and stores one entry for each name
of the list. A name that has its entry already needs no room. The mark of a list pays for its names,
so equal lists cost nothing twice, and a table with room for all names is enough. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceReplaying (Assured RowRoom)
open SourceScheduledChecks (Covers)

variable {g : graph.Graph} {s : scope.Scopes} {w : Nat → Nat} {id : graph.Patterns}
  {ps : List graph.Pattern}

/-- A key of the table needs no room. -/
private theorem insert_known {α : Type} {t : scope.Index α} {i j : Usize} (table : Aligned t) (x : α)
    (known : ∃ y, Entry t i j y) : scope.Index.insert t i j x = .ok (false,t) := by
  obtain ⟨y,entry⟩ := known
  obtain ⟨k,pack,_,_⟩ := pair i j
  obtain ⟨answer,get,_⟩ := RustM3.Names.find table.keys k
  obtain ⟨out,read,same⟩ := indexed table i j
  cases (same y).mpr entry
  rw [scope.Index.get,pack,bind_ok,get,bind_ok] at read
  cases answer with
  | none => cases Result.ok_injective read
  | some u =>
    rw [scope.Index.insert,pack,bind_ok]
    simp [catalog.Catalog.intern,get]

open Classical in
/-- The names of a walk without an entry for this list. -/
private noncomputable def unseen (t : scope.Index scope.Binding) (id : graph.Patterns)
    (ps : List graph.Pattern) : List Nat :=
  (binders ps).filter fun n => decide ¬∃ (b : Usize) (y : scope.Binding), b.val = n ∧ Entry t id b y

private theorem mem_unseen {t} {n : Nat} : n ∈ unseen t id ps ↔
    n ∈ binders ps ∧ ¬∃ (b : Usize) (y : scope.Binding), b.val = n ∧ Entry t id b y := by
  simp only [unseen,List.mem_filter,decide_eq_true_eq]

private theorem unseen_once {t} : (unseen t id ps).Nodup := (List.nodup_dedup _).filter _

private theorem unseen_few {t} : (unseen t id ps).length ≤ (binders ps).length :=
  List.length_filter_le _ _

private theorem binders_all {ys : List graph.Pattern} {p} (hit : p ∈ ys) {b}
    (kind : p.kind = .Bind b) : b.name.val ∈ binders ys :=
  List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨p,hit,by rw [kind]⟩)

private theorem binders_more {ys zs : List graph.Pattern} (part : ys ⊆ zs) :
    binders ys ⊆ binders zs := by
  intro x hit
  obtain ⟨p,at_,eq⟩ := List.mem_filterMap.mp (List.mem_dedup.mp hit)
  exact List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨p,part at_,eq⟩)

/-- Every new entry belongs to a name of the walk without an entry. -/
private theorem register_loop (id : graph.Patterns) {ps : List graph.Pattern} :
    ∀ {s : scope.Scopes} {c : walk.PatternWalk}, Aligned s.captures → Patterns.Ready g c ps →
      s.captures.entries.val.length + (unseen s.captures id ps).length ≤ Usize.max →
      ∃ t, scope.Scopes.register_signature_loop g s id c = .ok {s with captures := t} ∧
        Aligned t ∧ t.entries.val.length ≤
          s.captures.entries.val.length + (unseen s.captures id ps).length := by
  induction ps with
  | nil =>
    intro s c table ready _
    obtain ⟨_,last,_⟩ := Patterns.advance ready
    exact ⟨s.captures,by rw [scope.Scopes.register_signature_loop,last]; simp,table,by omega⟩
  | cons p ps ih =>
    intro s c table ready room
    obtain ⟨d,get,tail⟩ := Patterns.advance ready
    have into : ps ⊆ p :: ps := List.subset_cons_self p ps
    have less : (unseen s.captures id ps).length ≤ (unseen s.captures id (p :: ps)).length :=
      (unseen_once.subperm fun n hit =>
        mem_unseen.mpr ⟨binders_more into (mem_unseen.mp hit).1,(mem_unseen.mp hit).2⟩).length_le
    have same (step : scope.Scopes.register_pattern s id p = .ok s) :
        ∃ t, scope.Scopes.register_signature_loop g s id c = .ok {s with captures := t} ∧
          Aligned t ∧ t.entries.val.length ≤
            s.captures.entries.val.length + (unseen s.captures id (p :: ps)).length := by
      obtain ⟨t,run,good,size⟩ := ih table tail (by omega)
      refine ⟨t,?_,good,by omega⟩
      rw [scope.Scopes.register_signature_loop,get,bind_ok]
      simp [step]
      exact run
    cases kind : p.kind with
    | Bind b =>
      by_cases known : ∃ y, Entry s.captures id b.name y
      · exact same (by simp [scope.Scopes.register_pattern,kind,insert_known table _ known])
      have here : b.name.val ∈ unseen s.captures id (p :: ps) := by
        refine mem_unseen.mpr ⟨binders_all List.mem_cons_self kind,?_⟩
        rintro ⟨j,y,eq,old⟩
        cases UScalar.eq_of_val_eq eq
        exact known ⟨y,old⟩
      have some_ := List.length_pos_of_mem here
      obtain ⟨fresh,u,run,good,new,post⟩ :=
        Ownership.insert table id b.name ⟨b,p.written,p.origin⟩ (by omega)
      cases new.mpr known
      obtain ⟨size,added⟩ := post
      have shorter : (b.name.val :: unseen u id ps).length ≤
          (unseen s.captures id (p :: ps)).length := by
        refine (List.Nodup.subperm (List.nodup_cons.mpr ⟨fun hit => (mem_unseen.mp hit).2 ?_,
          unseen_once⟩) fun n hit => ?_).length_le
        · exact ⟨b.name,_,rfl,(added _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩
        · rcases List.mem_cons.mp hit with rfl | hit
          · exact here
          · refine mem_unseen.mpr ⟨binders_more into (mem_unseen.mp hit).1,?_⟩
            rintro ⟨j,y,eq,old⟩
            exact (mem_unseen.mp hit).2 ⟨j,y,eq,(added _ _ _).mpr (.inl old)⟩
      have count : u.entries.val.length = s.captures.entries.val.length + 1 := by rw [size]; simp
      rw [List.length_cons] at shorter
      obtain ⟨t,go,fine,total⟩ := ih (s := {s with captures := u}) good tail
        (by dsimp only; omega)
      have step : scope.Scopes.register_pattern s id p = .ok {s with captures := u} := by
        simp [scope.Scopes.register_pattern,kind,run]
      refine ⟨t,?_,fine,by dsimp only at total; omega⟩
      rw [scope.Scopes.register_signature_loop,get,bind_ok]
      simp [step]
      exact go
    | Sequence _ | List _ | Unpack _ | Number _ | Text _ | Boolean _ =>
      exact same (by simp [scope.Scopes.register_pattern,kind])

/-- One list adds at most one entry for each of its names. -/
private theorem register_list {v : Vec graph.Pattern} (table : Aligned s.captures)
    (read : g.patterns.val[id.val]? = some v) (tree : Patterns.Expansion g v.val ps)
    (room : s.captures.entries.val.length + (binders ps).length ≤ Usize.max) :
    ∃ t, scope.Scopes.register_signature s g id = .ok {s with captures := t} ∧ Aligned t ∧
      t.entries.val.length ≤ s.captures.entries.val.length + (binders ps).length := by
  obtain ⟨_,start,ready⟩ := Patterns.start read tree
  have few := unseen_few (t := s.captures) (id := id) (ps := ps)
  obtain ⟨t,run,good,size⟩ := register_loop id table ready (by omega)
  exact ⟨t,by simp [scope.Scopes.register_signature,start,run],good,by omega⟩

/-- Names still to be recorded for the lists without a mark. -/
private def owed (w : Nat → Nat) (flags : List Bool) (n : Nat) : Nat :=
  ((List.range n).map fun k => if flags[k]? = some true then 0 else w k).sum

private theorem owed_succ (w flags n) : owed w flags (n+1) =
    owed w flags n + if flags[n]? = some true then 0 else w n := by
  simp [owed,List.range_succ]

private theorem owed_le (w flags n) : owed w flags n ≤ ((List.range n).map w).sum := by
  induction n with
  | zero => simp [owed]
  | succ n ih =>
    rw [owed_succ,List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    split <;> omega

private theorem owed_set (w flags n) {p : Nat} (free : flags[p]? = some false) :
    owed w (flags.set p true) n + (if p < n then w p else 0) = owed w flags n := by
  have low := (List.getElem?_eq_some_iff.mp free).choose
  induction n with
  | zero => simp [owed]
  | succ n ih =>
    rw [owed_succ,owed_succ]
    by_cases same : p = n
    · subst p
      simp only [lt_irrefl,↓reduceIte,Nat.add_zero] at ih
      simp [List.getElem?_set_self low,free,ih]
    rw [List.getElem?_set_ne same]
    split_ifs at ih ⊢ <;> omega

private theorem marked {ids : List graph.Instance} {j : Usize}
    (tail : s.order.val.drop j.val = ids)
    (heads : ∀ i ∈ ids, ∃ x v ys, g.bodies.val[i.val]? = some x ∧
      g.patterns.val[x.parameters.val]? = some v ∧ Patterns.Expansion g v.val ys ∧
      (binders ys).length ≤ w x.parameters.val)
    (table : Aligned s.captures) (wide : g.patterns.val.length ≤ s.indexed.val.length)
    (room : s.captures.entries.val.length + owed w s.indexed.val g.patterns.val.length ≤
      Usize.max) :
    ∃ c bits, remap s g j = .ok (done {s with captures := c, indexed := bits}) ∧ Aligned c := by
  induction ids generalizing s j with
  | nil =>
    exact ⟨s.captures,s.indexed,mapped (List.getElem?_eq_none (List.drop_eq_nil_iff.mp tail)),
      table⟩
  | cons i xs ih =>
    obtain ⟨x,v,ys,body,read,tree,small⟩ := heads i List.mem_cons_self
    have low := (List.getElem?_eq_some_iff.mp read).choose
    obtain ⟨bit,here⟩ : ∃ bit, s.indexed.val[x.parameters.val]? = some bit :=
      ⟨_,List.getElem?_eq_getElem (low.trans_le wide)⟩
    obtain ⟨next,later⟩ := Lifting.advance s.order tail
    have rest := fun i hit => heads i (List.mem_cons_of_mem _ hit)
    cases bit with
    | true =>
      obtain ⟨c,bits,run,good⟩ := ih later rest table wide room
      refine ⟨c,bits,?_,good⟩
      rw [mapping next body here,mark,ite_eq_left rfl,bind_ok,flag_same here]
      exact run
    | false =>
      have paid := owed_set w s.indexed.val g.patterns.val.length here
      rw [ite_eq_left low] at paid
      let u := flag s x.parameters
      have flags : u.indexed.val = s.indexed.val.set x.parameters.val true := by
        simp [u,flag,RustM3.write_val]
      obtain ⟨t,run,good,size⟩ := register_list (s := u) table read tree (by
        change s.captures.entries.val.length + _ ≤ _
        omega)
      have size : t.entries.val.length ≤
        s.captures.entries.val.length + (binders ys).length := size
      obtain ⟨c,bits,last,fine⟩ := ih (s := {u with captures := t}) later rest good
        (by simpa [flags] using wide) (by
          change t.entries.val.length + owed w u.indexed.val _ ≤ _
          rw [flags]
          omega)
      refine ⟨c,bits,?_,fine⟩
      rw [mapping next body here,mark,ite_eq_right Bool.false_ne_true,run,bind_ok]
      exact last

private theorem complete_runs (table : Aligned s.captures)
    (levels : g.bodies.val.length = s.levels.val.length)
    (heads : ∀ i ∈ s.order.val, ∃ x v ys, g.bodies.val[i.val]? = some x ∧
      g.patterns.val[x.parameters.val]? = some v ∧ Patterns.Expansion g v.val ys ∧
      (binders ys).length ≤ w x.parameters.val)
    (room : s.captures.entries.val.length +
      ((List.range g.patterns.val.length).map w).sum ≤ Usize.max) :
    ∃ t, scope.Scopes.complete s g = .ok t ∧ Covers g s t := by
  obtain ⟨ls,build,size⟩ := new_levels g s rfl
  obtain ⟨sites,init,whereAt⟩ := new_sites g s.sites
  obtain ⟨bits,base,flags⟩ := new_bits g s.indexed
  have same : ls = s.levels := by
    apply alloc.vec.Vec.ext
    simp [size,levels]
  subst same
  have extended : scope.Scopes.extend s g = .ok {s with sites := sites, indexed := bits} := by
    simp [scope.Scopes.extend,build,padded,init,base]
  obtain ⟨c,last,run,good⟩ := marked (g := g) (w := w) (j := 0#usize)
    (s := {s with sites := sites, indexed := bits}) (by simp) heads table
    (by simp [flags]; omega) (by
      have := owed_le w bits.val g.patterns.val.length
      dsimp only
      omega)
  refine ⟨{s with sites := sites, captures := c, indexed := last},?_,rfl,whereAt,good⟩
  unfold remap done at run
  simp [scope.Scopes.complete,extended,run]

variable {l : Loaded} {a b : Analysis} {d : materialization.Deferred} {depth : Nat}

/-- The lists of the enrolled bodies in the identified program. -/
theorem named_lists (ground : SourceScheduledSettlement.Ground a.program b.scopes depth)
    (stable : Access.Placement.Stable a.program b.program) (named : Named b)
    (stamped : materialization.Deferred.identify b.deferred b.program b.scopes
      (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok (d,g)) :
    ∃ w : Nat → Nat, (∀ i ∈ b.scopes.order.val, ∃ x v ys, g.bodies.val[i.val]? = some x ∧
        g.patterns.val[x.parameters.val]? = some v ∧ Patterns.Expansion g v.val ys ∧
        (binders ys).length ≤ w x.parameters.val) ∧
      b.scopes.captures.entries.val.length +
        ((List.range g.patterns.val.length).map w).sum ≤ Usize.max := by
  obtain ⟨w,lists,room⟩ := named
  have stamp := Access.Placement.identity_stamp stamped
  have slots := Schedule.identity_storage stamped
  simp only [Schedule.storage,Prod.mk.injEq] at slots
  obtain ⟨_,_,patterns,_⟩ := slots
  have count := stable.fixed.length
  have again := stamp.stable.fixed.length
  refine ⟨w,?_,by rw [← patterns]; exact room⟩
  intro i hit
  have low := ground.listed i hit
  have stored := List.getElem?_eq_getElem (count.symm ▸ low : i.val < b.program.bodies.val.length)
  have inside := List.getElem?_eq_getElem (by omega : i.val < g.bodies.val.length)
  obtain ⟨v,ys,read,tree,small⟩ := lists i hit _ stored
  have same := congrArg (fun xs : List graph.Algorithm => xs[i.val]?) stamp.fields
  simp only [List.getElem?_map,stored,inside,Option.map_some,Option.some.injEq] at same
  have eq := congrArg graph.Algorithm.parameters same
  change (g.bodies.val[i.val]).parameters = (b.program.bodies.val[i.val]).parameters at eq
  refine ⟨_,v,ys,inside,?_,SourceScheduledRewriting.expansion_same patterns.symm tree,?_⟩
  · rw [eq,← patterns]
    exact read
  · rw [eq]
    exact small

/-- **Room for the names of all lists is enough to complete the scopes.** With `named_heads` this
covers both uses of the field `lists` of `Standing`, so `Named` can take its place. -/
theorem named_covers (ground : SourceScheduledSettlement.Ground a.program b.scopes depth)
    (stable : Access.Placement.Stable a.program b.program) (named : Named b)
    (stamped : materialization.Deferred.identify b.deferred b.program b.scopes
      (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok (d,g)) :
    ∃ s, scope.Scopes.complete b.scopes g = .ok s ∧ Covers g b.scopes s := by
  obtain ⟨w,heads,room⟩ := named_lists ground stable named stamped
  have count := stable.fixed.length
  have again := (Access.Placement.identity_stamp stamped).stable.fixed.length
  exact complete_runs (w := w) ground.captures (by rw [ground.levels,again,count]) heads room

private theorem distinct (names : List graph.Name) : names.eraseDups.Nodup := by
  suffices ∀ n, ∀ xs : List graph.Name, xs.length = n → xs.eraseDups.Nodup from this _ names rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xs size
    subst n
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.eraseDups_cons,List.nodup_cons]
      exact ⟨by simp [List.mem_eraseDups],
        ih _ (Nat.lt_succ_of_le (List.length_filter_le _ _)) _ rfl⟩

/-- The names of an enrolled list have addresses. -/
theorem named_heads (ground : SourceScheduledSettlement.Ground a.program b.scopes depth)
    (stable : Access.Placement.Stable a.program b.program) (named : Named b)
    (stamped : materialization.Deferred.identify b.deferred b.program b.scopes
      (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok (d,g)) :
    ∀ i ∈ b.scopes.order.val, ∃ x v ps, g.bodies.val[i.val]? = some x ∧
      g.patterns.val[x.parameters.val]? = some v ∧ Patterns.Expansion g v.val ps ∧
      (Patterns.binders ps).length ≤ Usize.max := by
  intro i hit
  obtain ⟨w,heads,room⟩ := named_lists ground stable named stamped
  obtain ⟨x,v,ps,body,read,tree,small⟩ := heads i hit
  refine ⟨x,v,ps,body,read,tree,?_⟩
  have low := (List.getElem?_eq_some_iff.mp read).choose
  have one := List.single_le_sum (l := (List.range g.patterns.val.length).map w)
    (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (List.mem_range.mpr low))
  have part := (((distinct (ps.filterMap Patterns.capture)).map (f := UScalar.val)
    fun _ _ eq => UScalar.eq_of_val_eq eq).subperm (l₂ := binders ps) fun n mem => by
      obtain ⟨x,here,rfl⟩ := List.mem_map.mp mem
      obtain ⟨p,at_,eq⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp here)
      cases kind : p.kind <;> simp only [Patterns.capture,kind] at eq <;> cases eq
      exact binders_all at_ kind).length_le
  rw [List.length_map] at part
  unfold Patterns.binders
  omega

/-- **The completion of the scopes returns** on the identified program, on both address widths. -/
theorem source_kept_covering (q : Assured) (rows : RowRoom) (state : SourceKeeping.Stood l a b)
    (stamped : materialization.Deferred.identify b.deferred b.program b.scopes
      (Array.to_slice (Aeneas.Std.Array.empty host.Access)) = .ok (d,g)) :
    ∃ s, scope.Scopes.complete b.scopes g = .ok s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,R⟩ := reached q rows state
  obtain ⟨s,run,_⟩ := named_covers R.firm.ground R.stable (source_kept_names q rows state) stamped
  exact ⟨s,run⟩

end RustM4.Configured.SourceKeeping
