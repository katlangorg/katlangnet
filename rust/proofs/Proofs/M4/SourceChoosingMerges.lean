import Proofs.M4.SourceChoosingFrame

/-! The composition of an equation's own list with the lists that it lifts.
At the end every list is closed, so all of them have finite walks again. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g a b h : graph.Graph} {ns ws rs ws' rs' : List Nat} {owner : Option graph.Instance} {out : graph.Patterns}
  {c : signature.shapes.Composition} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {R : graph.Node → Prop} {M N n : Nat} {o : Nat → Prop} {ps xs zs : List graph.Pattern}
  {v w : alloc.vec.Vec graph.Pattern}

/-- Merging one stored list fills the output. -/
theorem merge_runs (world : World g s f t R) (shelf : Shelf g M N) (names : ∀ v ∈ g.patterns.val, Listed ns v.val)
    (few : ns.length < Usize.max) (known : ∀ i, owner = some i → i.val < g.bodies.val.length)
    (state : Mixing g ns owner out c a ws rs []) {source : graph.Patterns} (low : source.val < g.patterns.val.length)
    (new : g.patterns.val.length ≤ out.val) (read : a.patterns.val[out.val]? = some v)
    (room : v.val.length + ws.length + rs.length < Usize.max) (lists : a.patterns.val.length + rs.length < Usize.max)
    (stack : 2 * rs.length + 2 ≤ Usize.max) :
    signature.shapes.Composition.merge c a s source ⦃ c' b => ∃ ws' rs' zs, Mixing g ns owner out c' b ws' rs' [] ∧
      Fills g ns (· = out.val) out.val a ws rs b ws' rs' zs ⦄ := by
  obtain ⟨L,readL⟩ : ∃ L, g.patterns.val[source.val]? = some L := ⟨_,List.getElem?_eq_getElem low⟩
  have bound := (List.getElem?_eq_some_iff.mp read).1
  unfold signature.shapes.Composition.merge
  step with push_runs state.work _ (by have := RustM2.room; simp only [List.length_nil]; omega) as ⟨q,work⟩
  rw [state.output] at work
  have start : Mixing g ns owner out {c with work := q} a ws rs [.Item source 0#usize out] :=
    ⟨state.owner,state.output,state.program,state.count,state.old,state.names,state.groups,work⟩
  have run : signature.shapes.Composition.merge_loop {c with work := q} a s ⦃ r => ∃ ws' rs' zs,
      Mixing g ns owner out ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1⟩ r.2.2.2.2.2 ws' rs' [] ∧
      Fills g ns (· = out.val) out.val a ws rs r.2.2.2.2.2 ws' rs' zs ⦄ := by
    refine frame_runs world shelf names few known _ _ a ws rs [] (· = out.val) source 0#usize out L v rfl
      start readL (fun i eq => ⟨eq ▸ new,eq ▸ bound⟩) rfl read room lists (by simpa using stack) ?_
    intro c' b ws' rs' zs last F
    rw [signature.shapes.Composition.merge_loop.eq_def,Stack.nil last.work,bind_ok]
    exact returns rfl ⟨ws',rs',zs,last,F⟩
  refine WP.spec_bind run ?_
  rintro ⟨r1,r2,r3,r4,r5,r6⟩ done
  exact returns rfl done

/-- Merging the lists of all lifted answers, one after the other. -/
theorem merges_runs (world : World g s f t R) (shelf : Shelf g M N) (names : ∀ v ∈ g.patterns.val, Listed ns v.val)
    (few : ns.length < Usize.max) (known : ∀ i, owner = some i → i.val < g.bodies.val.length)
    (new : g.patterns.val.length ≤ out.val) : ∀ (xs : List signature.Answer)
    (it : core.slice.iter.Iter signature.Answer) (c : signature.shapes.Composition) (a : graph.Graph)
    (ws rs : List Nat) (v : alloc.vec.Vec graph.Pattern), Rest it xs →
    (∀ x ∈ xs, x.patterns.val < g.patterns.val.length) → Mixing g ns owner out c a ws rs [] →
    a.patterns.val[out.val]? = some v → v.val.length + ws.length + rs.length < Usize.max →
    a.patterns.val.length + rs.length < Usize.max → 2 * rs.length + 2 ≤ Usize.max →
    signature.shapes.compose_loop it a s c ⦃ b c' => ∃ ws' rs' zs, Mixing g ns owner out c' b ws' rs' [] ∧
      Fills g ns (· = out.val) out.val a ws rs b ws' rs' zs ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it c a ws rs v rest _ state _ _ _ _
    rw [signature.shapes.compose_loop.eq_def,exhausted rest,bind_ok]
    exact returns rfl ⟨ws,rs,[],state,.refl ..⟩
  | cons x xs ih =>
    intro it c a ws rs v rest low state read room lists stack
    obtain ⟨j,next,after⟩ := more rest
    rw [signature.shapes.compose_loop.eq_def,next,bind_ok]
    simp only [uncurry_apply_pair]
    refine WP.spec_bind (merge_runs world shelf names few known state (low x List.mem_cons_self) new read room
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

/-- A composition starts with a copy of the own list. -/
theorem begun_runs {e : signature.Equation} (shelf : Shelf g M N) (names : ∀ v ∈ g.patterns.val, Listed ns v.val)
    (few : ns.length < Usize.max) (read : g.patterns.val[e.own.val]? = some v) (walk : Patterns.Expansion g v.val xs)
    (room : g.patterns.val.length < Usize.max) :
    signature.shapes.Composition.new g e ⦃ c b => ∃ out ws w,
      Mixing g ns (some e.owner) out c b ws (List.range g.patterns.val.length) [] ∧
      out.val = g.patterns.val.length ∧ b.patterns.val = g.patterns.val ++ [w] ∧ Listed ns w.val ∧
      Sure b (· = g.patterns.val.length) w.val xs.length ⦄ := by
  unfold signature.shapes.Composition.new
  step with copy_runs read as ⟨own,copied⟩
  step with names_runs read walk names few as ⟨seen,ws,pool⟩
  step with Pool.fresh (· < g.patterns.val.length) (List.range g.patterns.val.length)
    (fun _ low => List.mem_range.mpr low) as ⟨groups,free⟩
  step with signature_runs g own room as ⟨id,b,laid⟩
  obtain ⟨q,start,blank⟩ := Stack.fresh signature.shapes.Step
  rw [start,bind_ok]
  obtain ⟨w,stored,twins⟩ := laid.added
  rw [copied] at twins
  have keep : Keeps g b fun _ => False := by
    intro i x _ at'
    rw [stored,List.getElem?_append_left (List.getElem?_eq_some_iff.mp at').1,at']
  obtain ⟨n,_,sure⟩ := shelf.sure (o := (· = g.patterns.val.length)) keep (fun i eq => eq ▸ le_rfl) read
  have same : n = xs.length := by
    obtain ⟨ys,other,rfl⟩ := sure.here
    rw [Patterns.Expansion.unique other (along (fun i x at' => keep i x (by simp) at') walk)]
  rw [List.length_range] at free
  exact returns rfl ⟨id,ws,w,⟨rfl,rfl,laid.program,by rw [stored]; simp,keep,pool,free,blank⟩,laid.place,stored,
    (names v (List.mem_of_getElem? read)).twin twins,same ▸ sure.twin twins⟩

/-- Every list has a finite walk that never meets the lists in `o`. -/
def Closed (g : graph.Graph) (ns : List Nat) (o : Nat → Prop) (M : Nat) : Prop :=
  ∀ (i : Nat) v, g.patterns.val[i]? = some v → Listed ns v.val ∧ ∃ n, n ≤ M ∧ Sure g o v.val n

theorem Closed.shelf (h : Closed g ns o M) (few : ns.length ≤ N)
    (low : ∀ x ∈ ns, x < g.names.words.val.length) : Shelf g M N := by
  refine ⟨fun v mem => ?_,ns,few,low,fun v mem => ?_⟩ <;> obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
  · obtain ⟨_,n,small,sure⟩ := h i v read
    obtain ⟨xs,walk,rfl⟩ := sure.here
    exact ⟨xs,walk,small⟩
  · exact (h i v read).1

/-- After the merges the output is the only list that nothing refers to by
right. All lists are closed around it. -/
theorem finished (shelf : Shelf g M N) (names : ∀ v ∈ g.patterns.val, Listed ns v.val)
    (state : Mixing g ns owner out c b ws' rs' []) (place : out.val = g.patterns.val.length)
    (stored : a.patterns.val = g.patterns.val ++ [w]) (F : Fills g ns (· = out.val) out.val a ws rs b ws' rs' zs)
    (own : Sure a (· = g.patterns.val.length) w.val n) (listed : Listed ns w.val)
    (room : n + ws.length + rs.length ≤ M) : Closed b ns (· = out.val) M := by
  intro i v read
  rw [← place] at own
  have readW : a.patterns.val[out.val]? = some w := by rw [stored,place]; simp
  by_cases old : i < g.patterns.val.length
  · obtain ⟨x,at'⟩ : ∃ x, g.patterns.val[i]? = some x := ⟨_,List.getElem?_eq_getElem old⟩
    cases Option.some.inj ((state.old i x (by simp) at').symm.trans read)
    obtain ⟨m,small,sure⟩ := shelf.sure (o := (· = out.val)) state.old (fun j eq => by omega) at'
    exact ⟨names _ (List.mem_of_getElem? at'),m,small,sure⟩
  · by_cases top : i = out.val
    · subst top
      obtain ⟨u,readU,eq⟩ := F.filled w readW
      cases Option.some.inj (readU.symm.trans read)
      obtain ⟨m,sure,paid⟩ := F.weight
      rw [eq]
      exact ⟨listed.append F.listed,n+m,by omega,(own.step F.kept).append sure⟩
    · have : a.patterns.val.length = g.patterns.val.length + 1 := by rw [stored]; simp
      obtain ⟨names,m,small,sure⟩ := F.fresh i v (by omega) read
      exact ⟨names,m,by omega,sure⟩

end RustM4.Configured.SourceChoosing
