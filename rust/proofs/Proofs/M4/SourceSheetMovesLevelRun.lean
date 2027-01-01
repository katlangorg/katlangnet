import Proofs.M4.SourceSheetMovesOrder

/-! A complete overlay level, including the container pass. The node
cost is bounded by the initial graph, even if a large argument row
appears in the traversal. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

variable {o : Opening} {s : Settled o} {id : graph.Instance} {x : graph.Algorithm}
  {l : scope.Level}

theorem Level.small (p : Level s id x n l) : l.occurrences.val.length ≤ 1570000 ∧
    cost o.l.program l.occurrences.val ≤ 4710000 := by
  have limit := o.size.2.1
  unfold linkUnits at limit
  have len := Configured.SourceScheduledRewriting.distinct_sum o.l.program.nodes.val (fun _ => 1)
    p.once (fun i hit => tame_low (p.tame i hit)) (fun _ => 1) (fun _ _ _ _ => le_rfl)
  simp only [List.map_const',List.sum_replicate_nat,mul_one] at len
  have kids_len : (kids o.l.program o.row).length ≤ 1 + 1570000 := by
    cases (way o).tame with
    | leaf get flat => simp [flat_kids get flat]
    | spread get form => simp [kids,get,form]
    | call get form _ row =>
      rw [kids_call get form row]
      obtain ⟨v,read,rfl⟩ := row
      have low := List.single_le_sum (l := o.l.program.rows.val.map (fun v => v.val.length))
        (fun _ _ => Nat.zero_le _) v.val.length (List.mem_map.mpr ⟨v,List.mem_of_getElem? read,rfl⟩)
      simp only [List.length_cons]; omega
  have slim : ∀ i ∈ l.occurrences.val, i ≠ o.row → (kids o.l.program i).length ≤ 1 := by
    intro i hit ne
    have have_ := (indexed s _ _ p.get i hit).1
    generalize id.val = a at have_
    cases have_ with
    | top root => exact root.parts.1 ne
    | inner eq =>
      obtain ⟨_,get,flat⟩ := clause_flat eq
      simp [flat_kids get flat]
  have low : ∀ ys : List graph.Node, ys ⊆ l.occurrences.val → o.row ∉ ys →
      cost o.l.program ys ≤ 2 * ys.length := by
    intro ys sub away
    have bound := List.sum_le_sum (l := ys) (f := fun i => 1 + (kids o.l.program i).length)
      (g := fun _ => 2) (fun i hit => by
        have := slim _ (sub hit) (by rintro rfl; exact away hit)
        omega)
    simpa [List.map_const',Nat.mul_comm,cost] using bound
  refine ⟨by omega,?_⟩
  by_cases has : o.row ∈ l.occurrences.val
  · obtain ⟨ys,zs,eq⟩ := List.append_of_mem has
    have nd := p.once
    rw [eq,List.nodup_append,List.nodup_cons] at nd
    have a := low ys (by rw [eq]; exact List.subset_append_left _ _)
      (fun hit => nd.2.2 _ hit _ List.mem_cons_self rfl)
    have b := low zs (by rw [eq]; intro _ hit; simp [hit]) nd.2.1.1
    rw [eq,List.length_append,List.length_cons] at len
    rw [eq]
    simp only [cost,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at a b ⊢
    omega
  have := low _ (by exact fun _ h => h) has
  omega

/-- Only the summary input vectors read by the pass. -/
def EmptyInputs (s : Settled o) : Prop :=
  ∀ i ∈ s.u.order.val, ∀ a, «structure».Facts.summary s.f i = .ok a → a.inputs.val = []

structure Step (s : Settled o) (id : graph.Instance) (x : graph.Algorithm) (l : scope.Level)
    (m : overlay.Map) (g : graph.Graph) (u : overlay.Map) (h : graph.Graph) : Prop where
  growth : Growth g h 3140001 4710001
  stored : Stored o.l.program h u
  origins : Origins m u
  fixed : ∀ i : graph.Node, i.val < o.l.program.nodes.val.length → i ∉ l.occurrences.val →
    dest u i = dest m i
  seen : ∀ i ∈ l.occurrences.val, Encounter (Detect s) m g i (dest u i) u h
  copies : ∀ i ∈ l.occurrences.val, Copy o.l.program h (dest u) i (dest u i)
  here : ∃ t, h.bodies.val[id.val]? = some {x with output := t} ∧
    Carried o.l.program h (dest u) x.output t
  other : ∀ j : graph.Instance, id ≠ j → h.bodies.val[j.val]? = g.bodies.val[j.val]?

theorem detect_level (p : Level s id x n l) (now : g.bodies.val[id.val]? = some x)
    (st : Stored o.l.program g m) (empty : EmptyInputs s) (hit : id ∈ s.u.order.val)
    (run : overlay.Map.level m g s.f s.u id = .ok (u,h)) : Step s id x l m g u h := by
  rw [overlay.Map.level,(Configured.SourceScheduledTables.level_iff l).mpr p.get,bind_ok] at run
  obtain ⟨⟨map',d⟩,walk,run⟩ := returned run
  have scan := detect_scan (s := s) p.tame st walk
  obtain ⟨it,start,run⟩ := returned run
  have rest : Rest it [⟨n,id,.Output 0#usize⟩] := by
    rw [←Result.ok_injective start]
    simp [Rest,p.written]
  obtain ⟨next,get,tail⟩ := more rest
  rw [overlay.Map.level_loop1,get,bind_ok] at run
  simp only [uncurry_apply_pair,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at run
  rw [overlay.Map.level_loop1,exhausted tail,bind_ok] at run
  simp only [uncurry_apply_pair,bind_ok] at run
  obtain ⟨e,emit,run⟩ := returned run
  have pub := publish p.one (by rw [scan.bodies]; exact now) scan.stored emit
  obtain ⟨summary,lookup,run⟩ := returned run
  have quiet := empty id hit summary lookup
  simp only [alloc.vec.Vec.is_empty,alloc.vec.Vec.length,quiet,List.length_nil,decide_true,
    bind_ok,↓reduceIte] at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  obtain ⟨width,count⟩ := p.small
  refine ⟨(scan.growth.trans pub.growth).weaken (by omega) (by omega),
    scan.stored.later pub.growth (.refl _),scan.origins,scan.fixed,?_,?_,pub.here,?_⟩
  · intro i mem
    obtain ⟨_,_,_,_,pre,front,at_,post,back⟩ := scan.seen _ mem
    exact ⟨_,_,_,_,pre,front,at_,post.trans pub.growth.kept,back⟩
  · intro i mem
    exact (scan.copies (ordered s _ (List.mem_of_getElem? p.get)) i mem).later pub.growth
      (fun _ _ => rfl)
  intro j ne
  rw [pub.other j ne,scan.bodies]

end RustM4.Sheet.SourceSheetMoves
