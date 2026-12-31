import Proofs.M4.AssignedVisit

/-! A returned host copy may already have a label at an incoming
address. Building another key can still grow the catalog even if the
address insertion is a hit. Track both capacities separately. -/

namespace RustM4.Clauses.CopyKeys

open Aeneas.Std katlang_kernel RustM2 Written Written.Keys Structural

variable {g : graph.Graph} {s : admission.written.Shapes} {n : Nat}

theorem put (ok : Catalogued s) (room : Limit s (1+n)) (a i : Usize) (k : catalog.Key) :
    ∃ t, admission.written.Shapes.put s a i k = .ok t ∧
      Catalogued t ∧ Limit t n ∧ Includes s t ∧ Known t a i := by
  obtain ⟨keys,address⟩ := room
  obtain ⟨x,flag,d,write,valid,_,change⟩ := RustM3.Names.intern ok.listed k (by omega)
  obtain ⟨fresh,z,add,all,first,more⟩ := Ownership.insert ok.addresses a i x (by omega)
  have size : d.keys.val.length ≤ s.classes.keys.val.length + 1 := by
    split at change
    · simp [change.2.2]
    simp [change]
  refine ⟨⟨d,z⟩,by simp [admission.written.Shapes.put,write,add],⟨valid,all⟩,?_⟩
  cases fresh with
  | false =>
    change z = s.table at more
    subst z
    have old : ∃ y, Ownership.Entry s.table a i y := not_not.mp (mt first.mpr (by decide))
    exact ⟨⟨by dsimp only;omega,by dsimp only;omega⟩,fun _ _ _ h => h,old⟩
  | true =>
    simp only [↓reduceIte] at more
    exact ⟨⟨by dsimp only;omega,by simp [more.1];omega⟩,
      fun b j y h => (more.2 b j y).mpr (.inl h),x,(more.2 ..).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩

/-- Only nested declaration handles can be pending. The writer reads
a block's identity and wiring directly from the graph. Every other
dependency must already have an address in the comparison table. -/
def Ready (g : graph.Graph) (s : admission.written.Shapes) (es : List Arc) : Prop :=
  ∀ e ∈ es, match e.part with
    | .Body i => ∃ a, g.bodies.val[i.val]? = some a
    | p => AvailablePart g s p

def Filled (g : graph.Graph) (acc : Slice host.Access) (s : admission.written.Shapes)
    (p : Part) (n : Nat) : Prop :=
  ∃ t, admission.written.Shapes.visit s g acc p = .ok t ∧
    Catalogued t ∧ Limit t n ∧ Includes s t ∧ AvailablePart g t p

private theorem families {k : catalog.Key} {xs : List graph.Arm} {it} (tail : Rest it xs)
    (ok : Catalogued s) (ready : Ready g s (arms xs))
    (space : k.symbols.val.length + 5 * xs.length ≤ Usize.max) :
    ∃ r, admission.written.Shapes.family_loop it s g k = .ok r := by
  induction xs generalizing it k with
  | nil =>
    rw [admission.written.Shapes.family_loop,exhausted tail,bind_ok]
    exact ⟨_,rfl⟩
  | cons a xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    have key : Known s 2#usize a.patterns := ready (bare (.Head a.patterns)) (by simp [arms])
    obtain ⟨id,entry⟩ := key
    have read := parameters ok.addresses entry
    have address : ∃ b, g.bodies.val[a.body.val]? = some b :=
      ready (bare (.Body a.body)) (by simp [arms])
    obtain ⟨b,refers⟩ := address
    rw [List.length_cons] at space
    obtain ⟨out,add,size⟩ := RustM2.push k.symbols id (by omega)
    obtain ⟨t,pack,code,_⟩ := block (k := {k with symbols := out}) refers (by simp [size];omega)
    have width := blockWidth b
    have later : Ready g s (arms xs) := by
      intro e he
      exact ready e (List.mem_append_right _ he)
    obtain ⟨r,run⟩ := ih (k := t) rest later (by simp [code,size];omega)
    refine ⟨r,?_⟩
    rw [admission.written.Shapes.family_loop,get,bind_ok]
    simp [read,add,pack,run]

theorem body {i : graph.Instance} {a : graph.Algorithm} {es} {acc : Slice host.Access}
    (read : g.bodies.val[i.val]? = some a) (edges : List.Forall₂ (memberEdge g) a.properties.val es)
    (ok : Catalogued s) (bounds : Room g acc) (room : Limit s (2+n))
    (ready : Ready g s (bodyEdges a es true)) : Filled g acc s (.Body i) n := by
  obtain ⟨k,build,_⟩ := memberKey read edges bounds s
  obtain ⟨t,place,all,space,keep,known⟩ :=
    put ok (smaller room (m := 1+(1+n)) (by omega)) 3#usize i k
  have found := (Admit.body_iff g i a).mpr read
  by_cases kind : a.kind = .Family
  · have prior : Ready g t (arms a.arms.val) := by
      intro e he
      have slot := ready e (by
        simp only [bodyEdges,ite_true,contents,payload,kind]
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ he)))
      obtain ⟨p,_⟩ := e
      cases p <;> first | exact slot | exact keep.part slot
    have tail : Rest ⟨alloc.vec.Vec.deref a.arms,0⟩ a.arms.val :=
      by simpa only [deref_val] using rest_start (alloc.vec.Vec.deref a.arms)
    have enough := bounds.branches _ (List.mem_of_getElem? read)
    obtain ⟨q,make⟩ := families (k := blank) tail all prior (by simpa [blank] using enough)
    have create : admission.written.Shapes.family t g i = .ok q := by
      simp [admission.written.Shapes.family,newKey,found,core.slice.Slice.iter,make]
    obtain ⟨u,add,valid,capacity,extend,last⟩ := put all space 4#usize i q
    refine ⟨u,?_,valid,capacity,keep.thenStep extend,extend.keep known,fun _ _ _ => last⟩
    simp [admission.written.Shapes.visit,build,place,found,kind,create,add]
  refine ⟨t,?_,all,smaller space (by omega),keep,known,?_⟩
  · cases h : a.kind <;> simp [h] at kind <;>
      simp [admission.written.Shapes.visit,build,place,found,h]
  intro b get yes
  cases Option.some.inj (read.symm.trans get)
  exact False.elim (kind yes)

end RustM4.Clauses.CopyKeys
