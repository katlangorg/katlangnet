import Proofs.M4.SourceChoosingDive

/-! The groups of a domain. They hold distinct equations of the domain, and a
table names the group of an equation. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {n T : Nat} {e : signature.components.Edges} {s : Dfs} {ps : List Usize}

theorem visits_runs (h : Adj n e T) (small : 2 * n ≤ Usize.max) : ∀ (ks : List Key) (it : Cursor Key) (s : Dfs)
    (ps : List Usize), Rest it.iter ks → it.count.val + ks.length ≤ n → Dive n s ps [] 0 0 →
      signature.components.Domain.groups_loop it e s ⦃ z => ∃ ps', Dive n z ps' [] 0 0 ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it s ps rest count d
    rw [signature.components.Domain.groups_loop.eq_def,last rest,bind_ok]
    exact returns rfl ⟨ps,d⟩
  | cons k ks ih =>
    intro it s ps rest count d
    obtain ⟨it',next,rest',step⟩ := advance rest (by omega)
    simp only [List.length_cons] at count
    rw [signature.components.Domain.groups_loop.eq_def,next,bind_ok]
    simp only
    step with vertex_runs d.size (i := it.count) (by omega) as ⟨v,read⟩
    cases seen : v.index with
    | none =>
      change (do
        let walk1 ← signature.components.Dfs.visit s it.count e
        signature.components.Domain.groups_loop it' e walk1) ⦃ _ ⦄
      step with visit_vertex_runs h small d (root := it.count) (by omega) (by simp [marks,read,seen])
        as ⟨z,ps',ok⟩
      exact ih it' z ps' rest' (by omega) ok
    | some i =>
      change signature.components.Domain.groups_loop it' e s ⦃ _ ⦄
      exact ih it' s ps rest' (by omega) d

theorem vertices_runs : ∀ (ks : List Key) (it : Iter Key) (v : alloc.vec.Vec Vertex), Rest it ks →
    v.val.length + ks.length ≤ Usize.max → (∀ u ∈ v.val, u.group = none) →
      signature.components.Dfs.new_loop it v ⦃ w => w.val.length = v.val.length + ks.length ∧
        ∀ u ∈ w.val, u.group = none ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it v rest room blank
    rw [signature.components.Dfs.new_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨by simp,blank⟩
  | cons k ks ih =>
    intro it v rest room blank
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room ⊢
    rw [signature.components.Dfs.new_loop.eq_def,next,bind_ok]
    obtain ⟨w,push,grown⟩ := RustM2.push v (⟨none,0#usize,none⟩ : Vertex) (by omega)
    simp only [push,bind_ok]
    refine WP.spec_mono (ih it' w rest' (by rw [grown]; simp; omega) ?_) ?_
    · intro u hu
      rw [grown] at hu
      rcases List.mem_append.mp hu with old | new
      · exact blank u old
      · simp only [List.mem_singleton] at new
        rw [new]
    · rintro z ⟨size,empty⟩
      rw [grown] at size
      exact ⟨by simp at size; omega,empty⟩

theorem walk_starts (ks : Slice Key) : signature.components.Dfs.new ks ⦃ s => Dive ks.val.length s [] [] 0 0 ⦄ := by
  unfold signature.components.Dfs.new
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  step with vertices_runs ks.val ⟨ks,0⟩ (alloc.vec.Vec.new _) (rest_start _) (by simp) (by simp)
    as ⟨v,size,blank⟩
  obtain ⟨p,run,path⟩ := RustM4.Stack.fresh Usize
  obtain ⟨p1,run1,work⟩ := RustM4.Stack.fresh signature.components.Step
  simp only [run,run1,bind_ok]
  refine returns rfl ⟨by simpa using size,path,work,by simp,by simp,by simp,by simp,?_⟩
  intro u hu g eq
  rw [blank u hu] at eq
  cases eq

/-- The equations of each group are stored once. -/
def Together (gs : List (alloc.vec.Vec Key)) (ks : List Key) : Prop :=
  ∃ xs : List Key, xs.Sublist ks ∧ (gs.map fun v => v.val).flatten.Perm xs

theorem spread_set : ∀ (gs : List (alloc.vec.Vec Key)) (i : Nat) (v w : alloc.vec.Vec Key) (k : Key),
    gs[i]? = some v → w.val = v.val ++ [k] →
      ((gs.set i w).map fun v => v.val).flatten.Perm ((gs.map fun v => v.val).flatten ++ [k])
  | [], i, v, w, k, read, grown => by simp at read
  | g::gs, .zero, v, w, k, read, grown => by
    simp at read; subst read
    simp only [List.set_cons_zero,List.map_cons,List.flatten_cons,grown,List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  | g::gs, .succ i, v, w, k, read, grown => by
    simp only [List.set_cons_succ,List.map_cons,List.flatten_cons,List.append_assoc]
    exact List.Perm.append_left _ (spread_set gs i v w k (by simpa using read) grown)

/-- What the groups of a domain are: lists of its equations without a repetition. -/
structure Parted (ks : List Key) (p : signature.components.Partition) : Prop where
  few : p.groups.val.length ≤ ks.length
  together : Together p.groups.val ks
  owners : Aligned p.owners
  known : ∀ k v, Entry p.owners k 0#usize v → v.val < p.groups.val.length

theorem Parted.member {ks : List Key} {p : signature.components.Partition} (h : Parted ks p)
    {v : alloc.vec.Vec Key} (mem : v ∈ p.groups.val) : ∀ k ∈ v.val, k ∈ ks := by
  obtain ⟨xs,sub,perm⟩ := h.together
  intro k hk
  exact sub.subset (perm.subset (List.mem_flatten.mpr ⟨v.val,List.mem_map_of_mem mem,hk⟩))

theorem Parted.once {ks : List Key} {p : signature.components.Partition} (h : Parted ks p) (once : ks.Nodup) :
    (p.groups.val.map fun v => v.val).flatten.Nodup := by
  obtain ⟨xs,sub,perm⟩ := h.together
  exact perm.nodup_iff.mpr (sub.nodup once)

theorem Parted.total {ks : List Key} {p : signature.components.Partition} (h : Parted ks p) :
    (p.groups.val.map fun v => v.val.length).sum ≤ ks.length := by
  obtain ⟨xs,sub,perm⟩ := h.together
  have := perm.length_eq
  rw [List.length_flatten,List.map_map] at this
  exact (le_of_eq this).trans sub.length_le

theorem boxes_runs (s : Dfs) : ∀ (n : Nat) (gs : alloc.vec.Vec (alloc.vec.Vec Key)),
    s.groups.val - gs.val.length = n → gs.val.length ≤ s.groups.val → (∀ v ∈ gs.val, v.val = []) →
      signature.components.Dfs.collect_loop0 s gs ⦃ v hs => v = s.vertices ∧
        hs.val.length = s.groups.val ∧ ∀ v ∈ hs.val, v.val = [] ⦄ := by
  intro n
  induction n with
  | zero =>
    intro gs size less blank
    rw [signature.components.Dfs.collect_loop0.eq_def]
    have len : (alloc.vec.Vec.len gs).val = gs.val.length := by simp
    have : ¬ alloc.vec.Vec.len gs < s.groups := by rw [UScalar.lt_equiv,len]; omega
    simp only [this,ite_false]
    exact returns rfl ⟨rfl,by omega,blank⟩
  | succ n ih =>
    intro gs size less blank
    rw [signature.components.Dfs.collect_loop0.eq_def]
    have len : (alloc.vec.Vec.len gs).val = gs.val.length := by simp
    have : alloc.vec.Vec.len gs < s.groups := by rw [UScalar.lt_equiv,len]; omega
    simp only [this,ite_true]
    obtain ⟨w,push,grown⟩ := RustM2.push gs (alloc.vec.Vec.new Key) (by scalar_tac)
    rw [push,bind_ok]
    refine ih w (by rw [grown]; simp; omega) (by rw [grown]; simp; omega) ?_
    intro v hv
    rw [grown] at hv
    rcases List.mem_append.mp hv with old | new
    · exact blank v old
    · simp only [List.mem_singleton] at new
      rw [new]; simp

theorem key_runs (d : signature.components.Domain) {i : Usize} (low : i.val < d.keys.val.length) :
    signature.components.Domain.key d i ⦃ k => d.keys.val[i.val]? = some k ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, d.keys.val[i.val]? = some x := ⟨_,List.getElem?_eq_getElem low⟩
  exact returns (x := x) (by simp [signature.components.Domain.key,fetch,deref_val,read]) read

theorem collected_runs (d : signature.components.Domain) (G : Nat) : ∀ (vs : List Vertex) (it : Cursor Vertex)
    (gs : alloc.vec.Vec (alloc.vec.Vec Key)) (o : scope.Index Usize), Rest it.iter vs →
      it.count.val + vs.length = d.keys.val.length → (∀ u ∈ vs, ∀ g, u.group = some g → g.val < G) →
      gs.val.length = G → Together gs.val (d.keys.val.take it.count.val) → Aligned o →
      o.entries.val.length ≤ it.count.val → (∀ k v, Entry o k 0#usize v → v.val < G) →
      signature.components.Dfs.collect_loop1 it d gs o ⦃ hs o' => hs.val.length = G ∧
        Together hs.val d.keys.val ∧ Aligned o' ∧ ∀ k v, Entry o' k 0#usize v → v.val < G ⦄ := by
  have cap := d.keys.property
  intro vs
  induction vs with
  | nil =>
    intro it gs o rest count grouped size together table few known
    rw [signature.components.Dfs.collect_loop1.eq_def,last rest,bind_ok]
    refine returns rfl ⟨size,?_,table,known⟩
    obtain ⟨xs,sub,perm⟩ := together
    exact ⟨xs,sub.trans (List.take_sublist _ _),perm⟩
  | cons u vs ih =>
    intro it gs o rest count grouped size together table few known
    obtain ⟨it',next,rest',step⟩ := advance rest (by omega)
    simp only [List.length_cons] at count
    rw [signature.components.Dfs.collect_loop1.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    have low : it.count.val < d.keys.val.length := by omega
    have later : ∀ u ∈ vs, ∀ g, u.group = some g → g.val < G := fun u hu => grouped u (by simp [hu])
    obtain ⟨xs,sub,perm⟩ := together
    have longer : (d.keys.val.take it.count.val).Sublist (d.keys.val.take it'.count.val) :=
      List.take_sublist_take_left (by omega)
    cases eq : u.group with
    | none => exact ih it' gs o rest' (by omega) later size ⟨xs,sub.trans longer,perm⟩ table (by omega) known
    | some g =>
      have inside := grouped u (by simp) g eq
      simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
      obtain ⟨v,read⟩ : ∃ v, gs.val[g.val]? = some v := ⟨_,List.getElem?_eq_getElem (size ▸ inside)⟩
      simp only [read]
      step with key_runs d low as ⟨k,at_k⟩
      have total : v.val.length ≤ xs.length := by
        have part := member_le (fun v : alloc.vec.Vec Key => v.val.length) (List.mem_of_getElem? read)
        have := perm.length_eq
        rw [List.length_flatten,List.map_map] at this
        exact part.trans (le_of_eq this)
      have short := sub.length_le
      rw [List.length_take] at short
      obtain ⟨w,push,grown⟩ := RustM2.push v k (by omega)
      rw [push,bind_ok]
      obtain ⟨fresh,o1,run,table1,_,change⟩ := Ownership.insert table k 0#usize g (by omega)
      rw [run,bind_ok]
      have table_few : o1.entries.val.length ≤ it.count.val + 1 ∧ ∀ k v, Entry o1 k 0#usize v → v.val < G := by
        cases fresh
        · have same : o1 = o := change
          rw [same]; exact ⟨by omega,known⟩
        · obtain ⟨grown,entries⟩ := change
          refine ⟨by rw [grown]; simp; omega,?_⟩
          intro k v entry
          rcases (entries k 0#usize v).mp entry with old | ⟨_,_,rfl⟩
          · exact known k v old
          · exact inside
      have take : d.keys.val.take it'.count.val = d.keys.val.take it.count.val ++ [k] := by
        rw [step,List.take_add_one,at_k]; rfl
      refine ih it' (RustM3.write gs g w) o1 rest' (by omega) later (by simpa [RustM3.write_val] using size) ?_ table1
        (by omega) table_few.2
      refine ⟨xs ++ [k],by rw [take]; exact sub.append (List.Sublist.refl _),?_⟩
      rw [RustM3.write_val]
      exact (spread_set gs.val g.val v w k read grown).trans (perm.append_right _)

theorem collect_runs {d : signature.components.Domain}
    (v : Dive d.keys.val.length s ps [] 0 0) :
    signature.components.Dfs.collect s d ⦃ p => Parted d.keys.val p ⦄ := by
  have met := entered_le (marks s.vertices)
  have length : (marks s.vertices).length = d.keys.val.length := by simpa [marks] using v.size
  have count := v.count
  unfold signature.components.Dfs.collect
  step with boxes_runs s _ (alloc.vec.Vec.new _) rfl (by simp) (by simp) as ⟨vs,gs,same,size,blank⟩
  subst same
  obtain ⟨o,run,table,empty,none⟩ := Ownership.empty Usize
  simp only [run,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  have flat : (gs.val.map fun v => v.val).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact blank v hv
  step with collected_runs d s.groups.val s.vertices.val ⟨⟨alloc.vec.Vec.deref s.vertices,0⟩,0#usize⟩ gs o
    (by simpa using rest_start (alloc.vec.Vec.deref s.vertices)) (by simp [v.size]) v.grouped size
    ⟨[],by simp,by rw [flat]⟩ table (by simp [empty])
    (fun k v entry => by have := (none k 0#usize v).mpr entry; cases this)
    as ⟨hs,o',size',together,table',known⟩
  simp only [List.map_nil,List.sum_nil] at count
  exact ⟨by dsimp only; omega,together,table',by dsimp only; rw [size']; exact known⟩

/-- The grouping of a domain ends, and each of its groups lists equations of the domain. -/
theorem groups_runs {g : graph.Graph} {y : signature.System} (fits : Fit g y) {d : signature.components.Domain}
    (h : Domained y d) (room : 2 * reads y ≤ Usize.max) (small : 2 * d.keys.val.length ≤ Usize.max)
    (cs : Slice Bool) (all : Bool) :
    signature.components.Domain.groups d y cs all ⦃ p => Parted d.keys.val p ⦄ := by
  unfold signature.components.Domain.groups
  step with edges_runs fits h room cs all as ⟨e,adj⟩
  step with walk_starts as ⟨s,start⟩
  simp only [deref_val] at start
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  step with visits_runs adj small d.keys.val ⟨⟨alloc.vec.Vec.deref d.keys,0⟩,0#usize⟩ s []
    (by simpa using rest_start (alloc.vec.Vec.deref d.keys)) (by simp) start as ⟨z,ps,done⟩
  exact collect_runs done

end RustM4.Configured.SourceChoosing
