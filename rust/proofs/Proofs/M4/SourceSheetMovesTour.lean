import Proofs.M4.SourceSheetMovesLevelRun

/-! Composition in the extracted order. The second visit cannot
overwrite a root address or any child of a root expression. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

open Configured.SourceSettling (Placed)

variable {o : Opening} {s : Settled o} {q : Detected o} {l : scope.Level} {d : Cast}

theorem init (q : Detected o) : Stored o.l.program o.l.program q.empty ∧
    ∀ n : graph.Node, n.val < o.l.program.nodes.val.length → dest q.empty n = n := by
  obtain ⟨_,again,place⟩ := Configured.fresh_map o.s.program o.start.fields.map
  cases Result.ok_injective (again.symm.trans q.extendMap)
  have init := o.start.fields.map
  have none : o.s.map.places.val = [] := by
    unfold overlay.Map.empty at init
    obtain ⟨_,_,init⟩ := returned init
    rw [←Result.ok_injective init]
    rfl
  rw [o.start.fields.table] at place
  have fresh := fun n => place.fresh n (by simp [none])
  exact ⟨⟨.refl _,fun n low => ⟨_,fresh n low,low⟩⟩,
    fun n low => by simp [dest,fresh n low,Lifting.writtenPlace]⟩

theorem Level.placed {id x} (p : Level s id x n l) {i} (hit : i ∈ l.occurrences.val) :
    Placed s.u i := ⟨_,List.mem_of_getElem? p.get,hit⟩

theorem Level.split (p : Level s 0#usize o.x o.row l) (hit : Placed s.u n) :
    n ∈ l.occurrences.val ∨ ∃ d v, o.c = some d ∧
      Level s d.prop.body d.proc d.item v ∧ n ∈ v.occurrences.val := by
  obtain ⟨w,mem,here⟩ := hit
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  have shape := (indexed s _ _ get _ here).1
  cases shape with
  | top _ =>
    cases Option.some.inj (get.symm.trans p.get)
    exact .inl here
  | @inner d eq =>
    obtain ⟨v,h⟩ := level s (by simp [s.order.1,eq]) (inner eq)
    cases Option.some.inj (get.symm.trans h.get)
    exact .inr ⟨_,_,eq,h,here⟩

theorem Level.disjoint {v} (p : Level s 0#usize o.x o.row l) (eq : o.c = some d)
    (a : Level s d.prop.body d.proc d.item v) {i} (here : i ∈ l.occurrences.val) :
    i ∉ v.occurrences.val := by
  intro hit
  obtain ⟨_,r,get,root⟩ := indexed s _ _ p.get i here
  obtain ⟨_,_,read,body⟩ := indexed s _ _ a.get i hit
  cases get.symm.trans read
  exact ((way o).inner _ eq).2.2.2.2.1 (UScalar.eq_of_val_eq (body.symm.trans root))

def Sent (b h : graph.Graph) (f : graph.Node → graph.Node) (i : graph.Instance)
    (x : graph.Algorithm) :=
  ∃ t, h.bodies.val[i.val]? = some {x with output := t} ∧ Carried b h f x.output t

theorem Sent.later {i x} {f f' : graph.Node → graph.Node} (first : Sent b g f i x)
    (one : Single b i x n) (up : Growth g h a c)
    (stored : h.bodies.val[i.val]? = g.bodies.val[i.val]?) (same : f' n = f n) :
    Sent b h f' i x := by
  obtain ⟨t,here,ns,old,row,fixed⟩ := first
  cases same_row old one.out
  refine ⟨t,stored.trans here,_,old,?_,?_⟩
  · simpa only [List.map_singleton,same] using kept_row up.rows row
  · intro step
    exact fixed (by simpa only [List.mem_singleton,forall_eq,same] using step)

structure Tour (q : Detected o) : Prop where
  growth : Growth o.l.program q.h 6280002 9420002
  stored : Stored o.l.program q.h q.map
  origins : Origins q.empty q.map
  fixed : ∀ i : graph.Node, i.val < o.l.program.nodes.val.length →
    ¬Placed q.u i → dest q.map i = i
  seen : ∀ i, Placed q.u i → Visit q i (dest q.map i)
  copies : ∀ i, Placed q.u i → Copy o.l.program q.h (dest q.map) i (dest q.map i)
  first : Sent o.l.program q.h (dest q.map) 0#usize o.x
  second : ∀ d, o.c = some d → Sent o.l.program q.h (dest q.map) d.prop.body d.proc
  other : ∀ j : graph.Instance, j ≠ 0#usize → (∀ d, o.c = some d → j ≠ d.prop.body) →
    q.h.bodies.val[j.val]? = o.l.program.bodies.val[j.val]?

private theorem lone (none : o.c = none) (p : Level q.toSettled 0#usize o.x o.row l)
    (run : Step q.toSettled 0#usize o.x l q.empty o.l.program q.map q.h) : Tour q := by
  have recorded : ∀ i, Placed q.u i → i ∈ l.occurrences.val := by
    intro i mem
    exact (p.split mem).resolve_right (by simp [none])
  refine ⟨run.growth.weaken (by decide) (by decide),run.stored,run.origins,
    fun i low miss => (run.fixed i low (fun hit => miss (p.placed hit))).trans
      ((init q).2 i low),?_,fun i h => run.copies _ (recorded _ h),run.here,
    by simp [none],fun j ne _ => run.other j ne.symm⟩
  intro i hit
  obtain ⟨_,_,_,_,pre,front,at_,post,back⟩ := run.seen _ (recorded i hit)
  exact ⟨_,_,_,_,pre,front,at_,post,back⟩

private theorem both {v} (eq : o.c = some d) (p : Level q.toSettled 0#usize o.x o.row l)
    (a : Level q.toSettled d.prop.body d.proc d.item v)
    (one : Step q.toSettled 0#usize o.x l q.empty o.l.program m g)
    (two : Step q.toSettled d.prop.body d.proc v m g q.map q.h) : Tour q := by
  have apart := ((way o).inner _ eq).2.2.2.2.1
  have recorded : ∀ i, Placed q.u i → i ∈ l.occurrences.val ∨ i ∈ v.occurrences.val := by
    intro i mem
    rcases p.split mem with hit|⟨d',v',clause,h,hit⟩
    · exact .inl hit
    cases Option.some.inj (clause.symm.trans eq)
    cases Option.some.inj (h.get.symm.trans a.get)
    exact .inr hit
  have unique : ∀ i ∈ v.occurrences.val, i = d.item :=
    fun i hit => Owned.item eq (indexed q.toSettled _ _ a.get _ hit).1
  have fixed : ∀ i ∈ l.occurrences.val, dest q.map i = dest m i := fun i hit =>
    two.fixed i (tame_low (p.tame i hit)) (p.disjoint eq a hit)
  refine ⟨one.growth.trans two.growth,two.stored,origins_trans one.origins two.origins,?_,?_,?_,
    Sent.later one.here p.one two.growth (two.other _ apart) (two.fixed _ p.one.low
      (fun hit => row_ne q.toSettled eq (unique _ hit))),?_,?_⟩
  · intro i low miss
    rw [two.fixed _ low (fun hit => miss (a.placed hit)),
      one.fixed _ low (fun hit => miss (p.placed hit)),(init q).2 _ low]
  · intro i hit
    rcases recorded i hit with head|tail
    · rw [fixed i head]
      obtain ⟨_,_,_,_,pre,front,at_,post,back⟩ := one.seen _ head
      exact ⟨_,_,_,_,pre,front,at_,post.trans two.growth.kept,origins_trans back two.origins⟩
    obtain ⟨_,_,_,_,pre,front,at_,post,back⟩ := two.seen _ tail
    exact ⟨_,_,_,_,one.growth.kept.trans pre,origins_trans one.origins front,at_,post,back⟩
  · intro i hit
    rcases recorded i hit with head|tail
    · rw [fixed i head]
      exact (one.copies _ head).later two.growth (fun j mem =>
        two.fixed j (kids_low (simple (p.tame i head)) j mem)
          (fun there => not_item (s := q.toSettled) eq hit mem (unique _ there)))
    exact two.copies _ tail
  · intro d' at_
    cases Option.some.inj (at_.symm.trans eq)
    exact two.here
  intro j ne far
  rw [two.other _ (far _ eq).symm,one.other _ ne.symm]

theorem detect_tour (q : Detected o) (empty : EmptyInputs q.toSettled) : Tour q := by
  have run := q.detect
  rw [o.start.fields.table,overlay.Map.detect,core.slice.Slice.iter,bind_ok] at run
  have hit : 0#usize ∈ q.u.order.val := by rw [q.toSettled.order.1]; exact List.mem_cons_self
  obtain ⟨l,p⟩ := level q.toSettled hit (top o)
  have rest : Rest (⟨alloc.vec.Vec.deref q.u.order,0⟩ : core.slice.iter.Iter graph.Instance)
      (0#usize :: (o.c.map fun d => d.prop.body).toList) := by simp [Rest,q.toSettled.order.1]
  obtain ⟨next,get,tail⟩ := more rest
  rw [overlay.Map.detect_loop,get,bind_ok] at run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨m,g⟩,first,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  have one := detect_level p p.one.read (init q).1 empty hit first
  cases eq : o.c with
  | none =>
    rw [eq] at tail
    rw [overlay.Map.detect_loop,exhausted tail,bind_ok] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact lone eq p one
  | some d =>
    have inside : d.prop.body ∈ q.u.order.val := by simp [q.toSettled.order.1,eq]
    obtain ⟨v,a⟩ := level q.toSettled inside (inner eq)
    rw [eq] at tail
    obtain ⟨last,step,end_⟩ := more (xs := []) tail
    rw [overlay.Map.detect_loop,step,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨⟨u,h⟩,second,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    rw [overlay.Map.detect_loop,exhausted end_,bind_ok] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have apart := ((way o).inner _ eq).2.2.2.2.1
    exact both eq p a one (detect_level a (by rw [one.other _ apart.symm]; exact a.one.read)
      one.stored empty inside second)

end RustM4.Sheet.SourceSheetMoves
