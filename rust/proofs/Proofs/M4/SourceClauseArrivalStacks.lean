import Proofs.M4.SourceClauseArrivalPut

/-! While composing patterns every unfinished sublist pays for its own children. Closing it transfers this charge to its parent. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

variable {debt : Nat} {f : Nat → Nat} {out : graph.Patterns}

structure Open (a : graph.Graph) (f : Nat → Nat) (debt : Nat) (out : graph.Patterns)
    (g : graph.Graph) (w : Nat → Nat) (O : List Nat) : Prop where
  rated : Rates g w (out.val :: O)
  move : More a f g w
  once : (out.val :: O).Nodup
  inside : ∀ i ∈ out.val :: O, a.patterns.val.length ≤ i ∧ i < g.patterns.val.length
  paid : total w O ≤ mass g
  spent : total w (out.val :: O) + mass a ≤ mass g + debt

private theorem update (xs : List Nat) (once : xs.Nodup) {n}
    (eq : u i = w i + n) (keep : ∀ j, j ≠ i → u j = w j) :
    total u xs ≤ total w xs + n := by
  induction xs with
  | nil => simp [total]
  | cons j xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp once
    simp only [total,List.map_cons,List.sum_cons]
    by_cases same : j = i
    · subst j
      rw [List.map_congr_left (l := xs) (f := u) (g := w)
        (fun j hit => keep j (by rintro rfl; exact fresh hit)),eq]
      omega
    rw [keep _ same]
    have := ih tail
    unfold total at this
    omega

theorem Open.put (x : Open a f debt out g w O) (top : k.val ∈ out.val :: O)
    (good : Links g w (out.val :: O) [p])
    (small : total w O + weight w [p] ≤ mass g + 1)
    (fits : total w (out.val :: O) + mass a + weight w [p] ≤ mass g + debt + 1)
    (call : signature.shapes.put g k p = .ok h) :
    ∃ u, Open a f debt out h u O ∧ Retained g h := by
  obtain ⟨high,low⟩ := x.inside _ top
  obtain ⟨u,r,kept,len,size,eq,rest,keptFlat⟩ := x.rated.put good top low call
  refine ⟨u,⟨r,⟨x.move.length.trans len.le,x.move.mass.trans (by omega),
    fun i hi => (rest i (by omega)).trans (x.move.prior i hi),fun i ok =>
      keptFlat i (by obtain ⟨_,read,_⟩ := ok; have := (List.getElem?_eq_some_iff.mp read).choose; omega)
        (x.move.flat i ok)⟩,x.once,
    by rw [← len]; exact x.inside,?_,?_⟩,kept⟩
  · have := update O (List.nodup_cons.mp x.once).2 eq rest
    omega
  have := update _ x.once eq rest
  omega

theorem Open.start (r : Rates g w []) (good : Links g w [] v.val)
    (call : graph.Graph.signature g v = .ok (out,h)) :
    ∃ u, Open g w (total w (children v.val)) out h u [] := by
  obtain ⟨u,r',move,price,eq,size⟩ := r.signed (P := [out.val]) good call
    (by simp [(grown call).choose_spec.2.1])
  obtain ⟨_,rows,_⟩ := grown call
  exact ⟨u,r',move,by simp,by simp [eq,rows],by simp [total],by
    simp only [total,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,price,weight,size]
    omega⟩

theorem Open.push (x : Open a f debt out g w O)
    (call : graph.Graph.signature g (alloc.vec.Vec.new graph.Pattern) = .ok (k,h)) :
    ∃ u, Open a f debt out h u (k.val :: O) ∧ Retained g h := by
  obtain ⟨z,rows,eq,_⟩ := grown call
  have open_ : ∀ i ∈ out.val :: k.val :: O,
      i ∈ out.val :: O ∨ g.patterns.val.length ≤ i := by
    intro i mem
    simp only [List.mem_cons,eq] at mem ⊢
    rcases mem with e | e | e <;> first | tauto | omega
  obtain ⟨u,r,more,zero,_,_⟩ := x.rated.signed (v := alloc.vec.Vec.new graph.Pattern)
    (show Links g w (out.val :: O) [] by simp [Links,children]) call open_
  have fresh : k.val ∉ out.val :: O := fun hit => by have := (x.inside _ hit).2; omega
  have once := x.once
  have same : O.map u = O.map w :=
    List.map_congr_left fun j hit => more.prior j (x.inside j (List.mem_cons_of_mem _ hit)).2
  have paid := x.paid.trans more.mass
  refine ⟨u,⟨r,x.move.trans more,?_,?_,?_,?_⟩,extended ⟨_,rows.symm⟩⟩
  · simp only [List.nodup_cons,List.mem_cons] at once fresh ⊢
    exact ⟨fun h => h.elim (fun e => fresh (.inl e.symm)) once.1,
      fun h => fresh (.inr h),once.2⟩
  · intro j mem
    simp only [List.mem_cons] at mem
    rcases mem with e | e | e
    · exact ⟨(x.inside _ (List.mem_cons.mpr (.inl e))).1,(x.inside _ (List.mem_cons.mpr (.inl e))).2.trans_le more.length⟩
    · rw [e,eq,rows]
      exact ⟨x.move.length,by simp⟩
    exact ⟨(x.inside _ (List.mem_cons.mpr (.inr e))).1,(x.inside _ (List.mem_cons.mpr (.inr e))).2.trans_le more.length⟩
  · simp only [total,List.map_cons,List.sum_cons,same,zero]
    change 0 + _ ≤ _
    exact (Nat.zero_add _).le.trans paid
  have prev := x.spent
  have ok := more.prior out.val (x.inside _ List.mem_cons_self).2
  have bigger := more.mass
  have nil : weight w (alloc.vec.Vec.new graph.Pattern).val = 0 := rfl
  simp only [total,List.map_cons,List.sum_cons,same,ok,zero,nil] at prev ⊢
  omega

theorem Open.pop (x : Open a f debt out g w (k.val :: O)) :
    Open a f debt out g w O ∧ Link g w (out.val :: O) k.val ∧ total w O + w k.val ≤ mass g := by
  have sub : out.val :: O ⊆ out.val :: k.val :: O := List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl _))
  have spent := x.paid
  have expense := x.spent
  change w out.val + (w k.val + total w O) + mass a ≤ _ at expense
  change w k.val + total w O ≤ mass g at spent
  have once := x.once
  simp only [List.nodup_cons,List.mem_cons] at once
  exact ⟨⟨x.rated.relax sub,x.move,by simp [once.2.2,show out.val ∉ O from fun e => once.1 (.inr e)],
    fun i hit => x.inside i (sub hit),by omega,by change w out.val + total w O + mass a ≤ _; omega⟩,
    ⟨(x.inside _ (by simp)).2,fun e => (List.mem_cons.mp e).elim
      (fun h => once.1 (.inl h.symm)) once.2.1,by omega⟩,by omega⟩

end RustM4.Configured.SourceClauseArrival.Nesting
