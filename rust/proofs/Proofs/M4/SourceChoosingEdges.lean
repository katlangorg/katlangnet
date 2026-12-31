import Proofs.M4.SourceChoosingOrders
import Proofs.M4.SourceChoosingClose
import Proofs.M4.DomainOf

/-! The equations of a domain with the edges between them. Every edge ends
inside the domain, and there are at most two for each read. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

abbrev Key := signature.Key

/-- An entry of a table that is written in place. -/
theorem held {α : Type} (v : alloc.vec.Vec α) (i : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) v.slice i =
      .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _

/-- The edges between `n` vertices. `T` bounds their number. -/
structure Adj (n : Nat) (e : signature.components.Edges) (T : Nat) : Prop where
  rows : e.adj.val.length = n
  ends : ∀ v ∈ e.adj.val, ∀ x ∈ v.val, x.val < n
  size : (e.adj.val.map fun v => v.val.length).sum ≤ T

theorem Adj.mono {n S T : Nat} {e : signature.components.Edges} (h : Adj n e S) (less : S ≤ T) : Adj n e T :=
  ⟨h.rows,h.ends,h.size.trans less⟩

theorem member_le {α : Type} (f : α → Nat) {x : α} {xs : List α} (mem : x ∈ xs) : f x ≤ (xs.map f).sum :=
  List.single_le_sum (by simp) _ (List.mem_map_of_mem mem)

theorem arrow_runs {n T : Nat} {e : signature.components.Edges} (h : Adj n e T) (room : T < Usize.max)
    (a : Usize) {b : Usize} (low : b.val < n) :
    signature.components.Edges.push e a b ⦃ z => Adj n z (T+1) ⦄ := by
  unfold signature.components.Edges.push
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held]
  cases read : e.adj.val[a.val]? with
  | none =>
    refine returns rfl ?_
    rw [show (⟨e.adj.slice.set_opt a none⟩ : alloc.vec.Vec _) = e.adj from RustM3.Slots.untouched _ _]
    exact h.mono (by omega)
  | some v =>
    have mem := List.mem_of_getElem? read
    have part := member_le (fun v : alloc.vec.Vec Usize => v.val.length) mem
    have size := h.size
    obtain ⟨w,push,grown⟩ := RustM2.push v b (by omega)
    simp only [push,bind_ok]
    refine returns (x := ⟨RustM3.write e.adj a w⟩) rfl ⟨by simpa [RustM3.write_val] using h.rows,?_,?_⟩
    · intro u hu x hx
      rcases List.mem_or_eq_of_mem_set (by simpa [RustM3.write_val] using hu) with old | rfl
      · exact h.ends u old x hx
      · rw [grown] at hx
        rcases List.mem_append.mp hx with old | new
        · exact h.ends v mem x old
        · simp only [List.mem_singleton] at new
          exact new ▸ low
    · have := replaced (fun v : alloc.vec.Vec Usize => v.val.length) e.adj.val a.val read (d := w)
      simp only [grown,List.length_append,List.length_singleton] at this
      simp only [RustM3.write_val]
      omega

theorem blank_loop_runs : ∀ (ks : List Key) (it : Iter Key) (v : alloc.vec.Vec (alloc.vec.Vec Usize)),
    Rest it ks → (∀ u ∈ v.val, u.val = []) → v.val.length + ks.length ≤ Usize.max →
      signature.components.Edges.new_loop it v ⦃ w => w.val.length = v.val.length + ks.length ∧
        ∀ u ∈ w.val, u.val = [] ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it v rest blank room
    rw [signature.components.Edges.new_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨by simp,blank⟩
  | cons k ks ih =>
    intro it v rest blank room
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room ⊢
    rw [signature.components.Edges.new_loop.eq_def,next,bind_ok]
    obtain ⟨w,push,grown⟩ := RustM2.push v (alloc.vec.Vec.new Usize) (by omega)
    simp only [push,bind_ok]
    refine WP.spec_mono (ih it' w rest' ?_ (by rw [grown]; simp; omega)) ?_
    · intro u hu
      rw [grown] at hu
      rcases List.mem_append.mp hu with old | new
      · exact blank u old
      · simp only [List.mem_singleton] at new
        rw [new]; rfl
    · rintro z ⟨size,empty⟩
      rw [grown] at size
      exact ⟨by simp at size; omega,empty⟩

theorem blank_runs (ks : Slice Key) :
    signature.components.Edges.new ks ⦃ e => Adj ks.val.length e 0 ⦄ := by
  unfold signature.components.Edges.new
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  step with blank_loop_runs ks.val ⟨ks,0⟩ (alloc.vec.Vec.new _) (rest_start _) (by simp)
    (by simp) as ⟨v,size,blank⟩
  refine ⟨by simpa using size,?_,?_⟩
  · intro u hu x hx
    rw [blank u hu] at hx
    simp at hx
  · have : v.val.map (fun u : alloc.vec.Vec Usize => u.val.length) = v.val.map fun _ => 0 :=
      List.map_congr_left fun u hu => by rw [blank u hu]; rfl
    change (v.val.map fun u : alloc.vec.Vec Usize => u.val.length).sum ≤ 0
    rw [this]; simp

/-- What a table of positions answers lies in the domain. -/
def Placed (x : scope.Index Usize) (n : Nat) : Prop :=
  Aligned x ∧ ∀ k v, Entry x k 0#usize v → v.val < n

theorem placed_runs {x : scope.Index Usize} {n : Nat} (h : Placed x n) (k : Usize) :
    scope.Index.get x k 0#usize ⦃ o => ∀ v, o = some v → v.val < n ⦄ := by
  obtain ⟨o,run,exact⟩ := indexed h.1 k 0#usize
  exact returns run (fun v eq => h.2 k v ((exact v).mp eq))

theorem active_runs (r : signature.Read) (cs : Slice Bool) :
    signature.components.active r cs ⦃ _b => True ⦄ := by
  unfold signature.components.active
  split
  · exact returns rfl trivial
  · simp only [fetch,bind_ok]
    split
    · exact returns rfl trivial
    · split <;> exact returns rfl trivial

attribute [scoped step] placed_runs active_runs

/-- An edge is added for a known end only. -/
theorem linked_runs {n T : Nat} {e : signature.components.Edges} (h : Adj n e T) (room : T < Usize.max)
    (o : Option Usize) {i : Usize} (low : i.val < n) :
    (match o with
      | none => Result.ok e
      | some target => signature.components.Edges.push e target i) ⦃ z => Adj n z (T+1) ⦄ := by
  cases o with
  | none => exact returns rfl (h.mono (by omega))
  | some t => exact arrow_runs h room t low

/-- The reads of one equation give at most two edges each. -/
theorem reads_runs {n : Nat} {x : scope.Index Usize} (known : Placed x n) (cs : Slice Bool) (all : Bool)
    {i : Usize} (low : i.val < n) : ∀ (rs : List signature.Read) (it : Iter signature.Read)
      (e : signature.components.Edges) (T : Nat), Rest it rs → Adj n e T → T + 2 * rs.length ≤ Usize.max →
      signature.components.Domain.edges_loop0_loop0 it x cs all e i ⦃ z => Adj n z (T + 2 * rs.length) ⦄ := by
  intro rs
  induction rs with
  | nil =>
    intro it e T rest h room
    rw [signature.components.Domain.edges_loop0_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl (by simpa using h)
  | cons r rs ih =>
    intro it e T rest h room
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room ⊢
    have onward : ∀ (e' : signature.components.Edges), Adj n e' (T+2) →
        signature.components.Domain.edges_loop0_loop0 it' x cs all e' i
          ⦃ z => Adj n z (T + 2 * (rs.length + 1)) ⦄ := by
      intro e' h'
      refine WP.spec_mono (ih it' e' (T+2) rest' h' (by omega)) (fun z ok => ok.mono (by omega))
    rw [signature.components.Domain.edges_loop0_loop0.eq_def,next,bind_ok]
    cases all with
    | true =>
      simp only [ite_true]
      have first : (match r.guard with
            | none => Result.ok (e,it',none)
            | some g => do
              let o2 ← scope.Index.get x g 0#usize
              let e1 ← match o2 with
                | none => Result.ok e
                | some target => signature.components.Edges.push e target i
              Result.ok (e1,it',r.guard)) ⦃ e1 i2 _o1 => Adj n e1 (T+1) ∧ i2 = it' ⦄ := by
        split
        · exact returns rfl ⟨h.mono (by omega),rfl⟩
        · rename_i g _
          step with placed_runs known g as ⟨o,_⟩
          step with linked_runs h (by omega) o low as ⟨e1,h1⟩
          exact h1
      step with first as ⟨r1,h1,eq⟩
      obtain ⟨e1,i2,o1⟩ := r1
      dsimp only at h1 eq ⊢
      subst eq
      simp only [bind_ok,uncurry_apply_pair]
      split
      · step with placed_runs known as ⟨o,_⟩
        split
        · exact onward e1 (h1.mono (by omega))
        · rename_i t _
          step with arrow_runs h1 (by omega) t low as ⟨e2,h2⟩
          exact onward e2 h2
      · exact onward e1 (h1.mono (by omega))
    | false =>
      simp only [Bool.false_eq_true,ite_false,bind_ok,uncurry_apply_pair]
      step with active_runs r cs as ⟨b⟩
      split
      · split
        · step with placed_runs known as ⟨o,_⟩
          split
          · exact onward e (h.mono (by omega))
          · rename_i t _
            step with arrow_runs h (by omega) t low as ⟨e2,h2⟩
            exact onward e2 (h2.mono (by omega))
        · exact onward e (h.mono (by omega))
      · exact onward e (h.mono (by omega))

/-- The reads of the equations with these keys. -/
def toll (y : signature.System) (ks : List Key) : Nat :=
  (ks.map fun k => ((y.equations.val[k.val]?).map fun e => e.reads.val.length).getD 0).sum

theorem toll_cons (y : signature.System) (k : Key) (ks : List Key) {e : signature.Equation}
    (read : y.equations.val[k.val]? = some e) : toll y (k::ks) = e.reads.val.length + toll y ks := by
  simp [toll,read]

/-- Distinct keys read at most what all equations read. -/
theorem toll_le {y : signature.System} {ks : List Key} (once : ks.Nodup)
    (low : ∀ k ∈ ks, k.val < y.equations.val.length) : toll y ks ≤ reads y := by
  let f : Nat → Nat := fun i => ((y.equations.val[i]?).map fun e => e.reads.val.length).getD 0
  have left : toll y ks = ((ks.map UScalar.val).map f).sum := by simp [toll,f,List.map_map,Function.comp_def]
  have right : reads y = ((List.range y.equations.val.length).map f).sum := by
    unfold reads
    congr 1
    apply List.ext_getElem?
    intro i
    by_cases h : i < y.equations.val.length
    · simp [f,h]
    · simp [h]
  have distinct : (ks.map UScalar.val).Nodup :=
    once.map fun a b eq => UScalar.eq_of_val_eq eq
  rw [left,right,←List.sum_toFinset f distinct,←List.sum_toFinset f List.nodup_range]
  refine Finset.sum_le_sum_of_subset ?_
  intro i mem
  simp only [List.mem_toFinset,List.mem_map,List.mem_range] at mem ⊢
  obtain ⟨k,here,rfl⟩ := mem
  exact low k here

theorem readers_runs {g : graph.Graph} {y : signature.System} (fits : Fit g y) {n : Nat} {x : scope.Index Usize}
    (known : Placed x n) (cs : Slice Bool) (all : Bool) : ∀ (ks : List Key) (it : Cursor Key)
      (e : signature.components.Edges) (T : Nat), Rest it.iter ks → it.count.val + ks.length ≤ n →
      n ≤ Usize.max → (∀ k ∈ ks, k.val < y.equations.val.length) → Adj n e T →
      T + 2 * toll y ks ≤ Usize.max →
      signature.components.Domain.edges_loop0 it x y cs all e ⦃ z => Adj n z (T + 2 * toll y ks) ⦄ := by
  intro ks
  induction ks with
  | nil =>
    intro it e T rest count small low h room
    rw [signature.components.Domain.edges_loop0.eq_def,last rest,bind_ok]
    exact returns rfl (by simpa [toll] using h)
  | cons k ks ih =>
    intro it e T rest count small low h room
    obtain ⟨it',next,rest',step⟩ := advance rest (by omega)
    simp only [List.length_cons] at count
    rw [signature.components.Domain.edges_loop0.eq_def,next,bind_ok]
    simp only
    step with equation_fit fits (low k (by simp)) as ⟨q,read,_,_,_⟩
    rw [toll_cons y k ks read] at room ⊢
    simp only [core.slice.Slice.iter,bind_ok]
    step with reads_runs known cs all (i := it.count) (by omega) q.reads.val
      ⟨alloc.vec.Vec.deref q.reads,0⟩ e T (by simpa using rest_start (alloc.vec.Vec.deref q.reads)) h (by omega)
      as ⟨e1,h1⟩
    refine WP.spec_mono (ih it' e1 _ rest' (by omega) small (fun k mem => low k (by simp [mem])) h1 (by omega)) ?_
    exact fun z ok => ok.mono (by omega)

/-- One row of the transposed edges. -/
theorem sources_runs {n : Nat} {t : Usize} (low : t.val < n) : ∀ (xs : List Usize) (it : Iter Usize)
    (e : signature.components.Edges) (T : Nat), Rest it xs → Adj n e T → T + xs.length ≤ Usize.max →
      signature.components.Domain.edges_loop1_loop0 it e t ⦃ z => Adj n z (T + xs.length) ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it e T rest h room
    rw [signature.components.Domain.edges_loop1_loop0.eq_def,exhausted rest,bind_ok]
    exact returns rfl (by simpa using h)
  | cons x xs ih =>
    intro it e T rest h room
    obtain ⟨it',next,rest'⟩ := more rest
    simp only [List.length_cons] at room ⊢
    rw [signature.components.Domain.edges_loop1_loop0.eq_def,next,bind_ok]
    step with arrow_runs h (by omega) x low as ⟨e1,h1⟩
    refine WP.spec_mono (ih it' e1 (T+1) rest' h1 (by omega)) (fun z ok => ok.mono (by omega))

theorem transposed_runs {n : Nat} (small : n ≤ Usize.max) : ∀ (vs : List (alloc.vec.Vec Usize))
    (it : Cursor (alloc.vec.Vec Usize)) (e : signature.components.Edges) (T : Nat), Rest it.iter vs →
      it.count.val + vs.length ≤ n → Adj n e T →
      T + (vs.map fun v => v.val.length).sum ≤ Usize.max →
      signature.components.Domain.edges_loop1 it e
        ⦃ z => Adj n z (T + (vs.map fun v => v.val.length).sum) ⦄ := by
  intro vs
  induction vs with
  | nil =>
    intro it e T rest count h room
    rw [signature.components.Domain.edges_loop1.eq_def,last rest,bind_ok]
    exact returns rfl (by simpa using h)
  | cons v vs ih =>
    intro it e T rest count h room
    obtain ⟨it',next,rest',step⟩ := advance rest (by omega)
    simp only [List.length_cons,List.map_cons,List.sum_cons] at count room ⊢
    rw [signature.components.Domain.edges_loop1.eq_def,next,bind_ok]
    simp only [core.slice.Slice.iter,bind_ok]
    step with sources_runs (t := it.count) (by omega) v.val ⟨alloc.vec.Vec.deref v,0⟩ e T
      (by simpa using rest_start (alloc.vec.Vec.deref v)) h (by omega) as ⟨e1,h1⟩
    refine WP.spec_mono (ih it' e1 _ rest' (by omega) h1 (by omega)) (fun z ok => ok.mono (by omega))

/-- A domain of distinct equations. -/
structure Domained (y : signature.System) (d : signature.components.Domain) : Prop where
  once : d.keys.val.Nodup
  low : ∀ k ∈ d.keys.val, k.val < y.equations.val.length
  places : Placed d.positions d.keys.val.length

theorem edges_runs {g : graph.Graph} {y : signature.System} (fits : Fit g y) {d : signature.components.Domain}
    (h : Domained y d) (room : 2 * reads y ≤ Usize.max) (cs : Slice Bool) (all : Bool) :
    signature.components.Domain.edges d y cs all ⦃ e => Adj d.keys.val.length e (2 * reads y) ⦄ := by
  have few := toll_le h.once h.low
  have small := d.keys.property
  unfold signature.components.Domain.edges
  step with blank_runs as ⟨e,blank⟩
  simp only [deref_val] at blank
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  step with readers_runs fits h.places cs all d.keys.val ⟨⟨alloc.vec.Vec.deref d.keys,0⟩,0#usize⟩ e 0
    (by simpa using rest_start (alloc.vec.Vec.deref d.keys)) (by simp) small h.low blank (by omega) as ⟨e1,h1⟩
  step with blank_runs as ⟨e2,blank2⟩
  simp only [deref_val] at blank2
  have size := h1.size
  refine WP.spec_mono (transposed_runs small e1.adj.val ⟨⟨alloc.vec.Vec.deref e1.adj,0⟩,0#usize⟩ e2 0
    (by simpa using rest_start (alloc.vec.Vec.deref e1.adj)) (by simp [h1.rows]) blank2 (by omega)) ?_
  exact fun z ok => ok.mono (by omega)

/-- The keys of a domain, in the order in which they were given. -/
theorem domain_runs {y : signature.System} (ks : Slice Key) (once : ks.val.Nodup)
    (low : ∀ k ∈ ks.val, k.val < y.equations.val.length) (room : reads y ≤ Usize.max) :
    signature.components.Domain.of y ks ⦃ d => Domained y d ∧ d.keys.val = ks.val ∧
      d.links.val.Sublist ks.val ⦄ := by
  have few := toll_le once low
  have watched : (Support.watching y ks.val).length ≤ toll y ks.val := by
    unfold Support.watching toll
    rw [List.length_flatMap]
    apply List.sum_le_sum
    intro k mem
    obtain ⟨e,read⟩ : ∃ e, y.equations.val[k.val]? = some e := ⟨_,List.getElem?_eq_getElem (low k mem)⟩
    simpa [read,Support.guards] using List.length_filterMap_le _ _
  obtain ⟨d,run,aligned,formed⟩ := Support.domain_of (sys := y) (xs := ks) low once (by omega)
  refine returns run ⟨⟨by rw [formed.keys]; exact once,by rw [formed.keys]; exact low,aligned,?_⟩,formed.keys,?_⟩
  · intro k v entry
    have := (formed.positions k v).mp entry
    rw [formed.keys]
    exact (List.getElem?_eq_some_iff.mp this).1
  · rw [formed.links]
    exact List.filter_sublist

end RustM4.Configured.SourceChoosing
