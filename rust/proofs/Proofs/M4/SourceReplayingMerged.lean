import Proofs.M4.SourceReplayingTables

/-! The merge of stored lists that no body owns. The result is a new list. Each
name and each stored list counts at most once in its walk. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing

variable {g a b h : graph.Graph} {ns ws rs : List Nat} {out l : graph.Patterns}
  {c : signature.shapes.Composition} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {M N n : Nat} {v w : alloc.vec.Vec graph.Pattern}

private theorem merged_loop (world : World g s f t R) (shelf : Shelf g M N) (names : ∀ v ∈ g.patterns.val, Listed ns v.val)
    (few : ns.length < Usize.max) (new : g.patterns.val.length ≤ out.val) : ∀ (xs : List graph.Patterns)
    (it : core.slice.iter.Iter graph.Patterns) (c : signature.shapes.Composition) (a : graph.Graph)
    (ws rs : List Nat) (v : alloc.vec.Vec graph.Pattern), Rest it xs →
    (∀ x ∈ xs, x.val < g.patterns.val.length) → Mixing g ns none out c a ws rs [] →
    a.patterns.val[out.val]? = some v → v.val.length + ws.length + rs.length < Usize.max →
    a.patterns.val.length + rs.length < Usize.max → 2 * rs.length + 2 ≤ Usize.max →
    signature.shapes.merged_loop it a s c ⦃ b c' => ∃ ws' rs' zs, Mixing g ns none out c' b ws' rs' [] ∧
      Fills g ns (· = out.val) out.val a ws rs b ws' rs' zs ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c a ws rs v rest _ state _ _ _ _
    rw [signature.shapes.merged_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ws,rs,[],state,.refl ..⟩
  | cons x xs ih =>
    intro it c a ws rs v rest low state read room lists stack
    obtain ⟨j,next,after⟩ := more rest
    rw [signature.shapes.merged_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (merge_runs world shelf names few (by simp) state (low x List.mem_cons_self) new read room
      lists stack) ?_
    rintro ⟨c1,b⟩ ⟨ws1,rs1,zs,later,F⟩
    simp only [uncurry_apply_pair]
    obtain ⟨u,readU,eq⟩ := F.filled v read
    obtain ⟨n,sure,paid⟩ := F.weight
    have long := sure.long
    have grown := F.count
    have total := F.lists
    refine WP.spec_mono (ih j c1 b ws1 rs1 u after (fun y mem => low y (List.mem_cons_of_mem _ mem)) later readU
      (by rw [eq,List.length_append]; omega) (by omega) (by omega)) ?_
    rintro ⟨b2,c2⟩ ⟨ws2,rs2,ys,last,G⟩
    exact ⟨ws2,rs2,_,last,F.trans G rfl (List.getElem?_eq_some_iff.mp read).1⟩

/-- The merged list is new and closed. -/
theorem merged_runs (world : World g s f t R) (shelf : Shelf g M N) (names : ∀ v ∈ g.patterns.val, Listed ns v.val)
    (count : ns.length ≤ N) (words : ∀ x ∈ ns, x < g.names.words.val.length)
    (walk : N + g.patterns.val.length ≤ M) (top : M < Usize.max) (room : 2 * g.patterns.val.length + 2 < Usize.max)
    (xs : Slice graph.Patterns) (low : ∀ x ∈ xs.val, x.val < g.patterns.val.length) {taken : scope.Index Unit}
    (pool : Pool (· ∈ ns) taken ws ns.length) :
    signature.shapes.merged g s xs taken ⦃ o h => Adds g h ∧ Shelf h M N ∧ (∀ v ∈ h.patterns.val, Listed ns v.val) ∧
      o.val < h.patterns.val.length ∧ h.patterns.val.length ≤ 2 * g.patterns.val.length + 1 ∧
      ∀ v ys, h.patterns.val[o.val]? = some v → Patterns.Expansion h v.val ys →
        ys.length ≤ N + g.patterns.val.length ⦄ := by
  unfold signature.shapes.merged
  step with Pool.fresh (· < g.patterns.val.length) (List.range g.patterns.val.length)
    (fun _ low => List.mem_range.mpr low) as ⟨groups,free⟩
  step with signature_runs g (alloc.vec.Vec.new graph.Pattern) (by omega) as ⟨id,b,laid⟩
  obtain ⟨q,start,blank⟩ := Stack.fresh signature.shapes.Step
  rw [start,bind_ok]
  obtain ⟨w,stored,twins⟩ := laid.added
  have bare : w.val = [] := by
    have blank : (alloc.vec.Vec.new graph.Pattern).val = [] := rfl
    rw [blank] at twins
    cases eq : w.val with
    | nil => rfl
    | cons x xs => rw [eq] at twins; cases twins
  have keep : Keeps g b fun _ => False := by
    intro i x _ at'
    rw [stored,List.getElem?_append_left (List.getElem?_eq_some_iff.mp at').1,at']
  rw [List.length_range] at free
  have left := pool.room
  have grown : b.patterns.val.length = g.patterns.val.length + 1 := by rw [stored]; simp
  have place := laid.place
  have readW : b.patterns.val[id.val]? = some w := by rw [stored,place]; simp
  have state : Mixing g ns none id ⟨none,taken,groups,id,q⟩ b ws (List.range g.patterns.val.length) [] :=
    ⟨rfl,rfl,laid.program,by omega,keep,pool,free,blank⟩
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine WP.spec_bind (merged_loop world shelf names (by omega) (by omega) xs.val _ _ b ws _ w (rest_start xs) low
    state readW (by rw [bare,List.length_range]; simp only [List.length_nil]; omega) (by rw [List.length_range]; omega)
    (by rw [List.length_range]; omega)) ?_
  rintro ⟨d,c'⟩ ⟨ws',rs',zs,last,F⟩
  simp only [uncurry_apply_pair]
  have closed := finished shelf names last place stored F (n := 0) (by rw [bare]; exact Sure.nil)
    (by rw [bare]; intro p no; exact absurd no List.not_mem_nil) (by rw [List.length_range]; omega)
  have total := F.lists
  rw [List.length_range] at total
  have same : d.names = g.names := by rw [last.program]
  obtain ⟨u,readU,eq⟩ := F.filled w readW
  rw [bare,List.nil_append] at eq
  rw [last.output]
  refine returns rfl ⟨⟨last.program,last.old.front⟩,closed.shelf count (by rw [same]; exact words),
    fun v mem => ?_,(List.getElem?_eq_some_iff.mp readU).1,by omega,fun v ys read walk => ?_⟩
  · obtain ⟨i,at'⟩ := List.mem_iff_getElem?.mp mem
    exact (closed i v at').1
  · cases Option.some.inj (readU.symm.trans read)
    obtain ⟨m,sure,paid⟩ := F.weight
    obtain ⟨zs',other,rfl⟩ := sure.here
    rw [eq] at walk
    rw [Patterns.Expansion.unique walk other]
    rw [List.length_range] at paid
    omega

end RustM4.Configured.SourceReplaying
