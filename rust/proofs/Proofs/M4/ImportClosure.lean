import Proofs.M4.ImportCompleted
import Proofs.M4.Index

/-! The cache builds a union of completed child closures. Its seen set
and its charging list grow together. Capacity follows from one-based
source numbers, even with repeated imports or overlapping closures. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire RustM2 Ownership

def Present (m : modules.source.Modules) (j : graph.Unit) := ∃ t, Recorded m j t

def Contributes (m : modules.source.Modules) (xs : List graph.Unit) (j : graph.Unit) :=
  ∃ i ∈ xs, ∃ t, Recorded m i t ∧ j ∈ t.closure.val

def ChildrenReady (m : modules.source.Modules) (xs : List graph.Unit) :=
  ∀ i ∈ xs, ∃ t, Recorded m i t ∧ ∀ j ∈ t.closure.val, Present m j

structure Closure (m : modules.source.Modules) (xs : List graph.Unit) : Prop where
  once : xs.Nodup
  recorded : ∀ i ∈ xs, Present m i

private structure Collected (m : modules.source.Modules) (v : Vec graph.Unit)
    (t : scope.Index Unit) : Prop extends Closure m v.val where
  aligned : Aligned t
  count : t.entries.val.length = v.val.length
  keys : ∀ i, Ownership.Entry t i 0#usize () ↔ i ∈ v.val

variable {m : modules.source.Modules} {u : graph.Unit} {s : modules.source.Source}
    {xs : List graph.Unit} {it : Iter graph.Unit} {v : Vec graph.Unit} {t : scope.Index Unit}

theorem Closure.bounded (valid : Closure m xs) : xs.length ≤ m.sources.val.length := by
  have bound := (valid.once.map (f := UScalar.val) (fun _ _ h => eqval.mpr h)).length_le_of_subset
    (l₂ := (List.range m.sources.val.length).map Nat.succ) (by
      intro i mem
      obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
      obtain ⟨r,nz,hit⟩ := valid.recorded j h
      have pos : j.val ≠ 0 := by simpa [eqval] using nz
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).choose,
        by omega⟩)
  simpa using bound

private theorem extend (space : m.sources.val.length < Usize.max) (start : Collected m v t)
    (rest : Rest it xs) (known : ∀ i ∈ xs, Present m i) :
    ∃ w next, cache.extend_loop it v t = .ok (w,next) ∧ Collected m w next ∧
      ∀ i, i ∈ w.val ↔ i ∈ v.val ∨ i ∈ xs := by
  induction xs generalizing it v t with
  | nil =>
    exact ⟨v,t,by rw [cache.extend_loop,exhausted rest,bind_ok,uncurry_apply_pair],start,by simp⟩
  | cons j xs ih =>
    obtain ⟨cursor,get,tail⟩ := more rest
    have room := Nat.lt_of_le_of_lt start.toClosure.bounded space
    obtain ⟨fresh,k,put,ok,test,post⟩ := Ownership.insert start.aligned j 0#usize ()
      (by rw [start.count]; exact room)
    have ready : ∀ i ∈ xs, Present m i := fun i h => known i (List.mem_cons_of_mem _ h)
    rw [cache.extend_loop,get,bind_ok,uncurry_apply_pair]
    simp only [put,bind_ok,uncurry_apply_pair]
    cases fresh
    · change k = t at post
      subst k
      have found : j ∈ v.val := by
        apply (start.keys j).mp
        by_contra miss
        exact Bool.false_ne_true (test.mpr (by rintro ⟨⟨⟩,e⟩; exact miss e))
      obtain ⟨w,z,run,good,all⟩ := ih start tail ready
      refine ⟨w,z,run,good,fun i => ?_⟩
      rw [all,List.mem_cons]
      exact ⟨Or.imp_right Or.inr,by rintro (a|rfl|b); exact .inl a; exact .inl found; exact .inr b⟩
    · obtain ⟨length,union⟩ := post
      have absent : j ∉ v.val := fun h => test.mp rfl ⟨(),(start.keys j).mpr h⟩
      obtain ⟨a,push,eq⟩ := RustM2.push v j room
      have next : Collected m a k := by
        refine ⟨⟨?_,?_⟩,ok,by simp [length,eq,start.count],?_⟩
        · rw [eq]
          refine List.nodup_append.mpr ⟨start.once,by simp,?_⟩
          intro p h q single same
          exact absent ((same.trans (List.mem_singleton.mp single)) ▸ h)
        · simp only [eq,List.mem_append,List.mem_singleton]
          rintro i (h|rfl)
          · exact start.recorded _ h
          exact known _ (by simp)
        · simp [eq,union,start.keys]
      obtain ⟨w,z,run,good,all⟩ := ih next tail ready
      exact ⟨w,z,by simp [push,run],good,by simp [all,eq,or_assoc]⟩

private theorem combine (space : m.sources.val.length < Usize.max) (start : Collected m v t)
    (rest : Rest it xs) (ready : ChildrenReady m xs) :
    ∃ w, cache.resolved_loop it m v t = .ok w ∧ Closure m w.val ∧
      ∀ i, i ∈ w.val ↔ i ∈ v.val ∨ Contributes m xs i := by
  induction xs generalizing it v t with
  | nil =>
    exact ⟨v,by rw [cache.resolved_loop,exhausted rest,bind_ok,uncurry_apply_pair],start.toClosure,
      by simp [Contributes]⟩
  | cons j xs ih =>
    obtain ⟨cursor,get,tail⟩ := more rest
    obtain ⟨r,entry,known⟩ := ready j (by simp)
    have reads := rest_start (alloc.vec.Vec.deref r.closure)
    rw [deref_val] at reads
    obtain ⟨a,b,step,next,union⟩ := extend space start reads known
    obtain ⟨w,run,good,all⟩ := ih next tail (fun i h => ready i (List.mem_cons_of_mem _ h))
    refine ⟨w,?_,good,fun i => ?_⟩
    · rw [cache.resolved_loop,get,bind_ok,uncurry_apply_pair]
      simp only [cache.extend,lookup entry,bind_ok,core.slice.Slice.iter,step,
        uncurry_apply_pair,run]
    rw [all,union,or_assoc]
    apply or_congr_right
    constructor
    · rintro (hit|⟨k,h,y,e,hit⟩)
      · exact ⟨j,by simp,r,entry,hit⟩
      exact ⟨k,List.mem_cons_of_mem _ h,y,e,hit⟩
    rintro ⟨k,h,y,e,hit⟩
    rcases List.mem_cons.mp h with rfl|prior
    · cases Option.some.inj (entry.2.symm.trans e.2)
      exact .inl hit
    exact .inr ⟨k,prior,y,e,hit⟩

theorem collect (space : m.sources.val.length < Usize.max) (entry : Recorded m u s)
    (ready : ChildrenReady m s.imports.val) :
    ∃ k w a, scope.Index.new Unit = .ok k ∧ scope.Index.insert k u 0#usize () = .ok (true,w) ∧
      alloc.vec.Vec.push (alloc.vec.Vec.new graph.Unit) u = .ok a ∧
      ∃ b, cache.resolved_loop ⟨alloc.vec.Vec.deref s.imports,0⟩ m a w = .ok b ∧
        Closure m b.val ∧ ∀ i, i ∈ b.val ↔ i = u ∨ Contributes m s.imports.val i := by
  obtain ⟨k,init,valid,size,blank⟩ := Ownership.empty Unit
  obtain ⟨fresh,w,put,ok,test,post⟩ := Ownership.insert valid u 0#usize ()
    (by rw [size]; simp; omega)
  have first := test.mpr (by rintro ⟨x,h⟩; exact nomatch (blank _ _ x).mpr h)
  subst fresh
  obtain ⟨length,union⟩ := post
  obtain ⟨a,push,eq⟩ := RustM2.push (alloc.vec.Vec.new graph.Unit) u (by simp; omega)
  have start : Collected m a w := by
    refine ⟨⟨by simp [eq],?_⟩,ok,by simp [eq,length,size],?_⟩
    · simpa [eq] using (show Present m u from ⟨s,entry⟩)
    have none : ∀ i, ¬ Ownership.Entry k i 0#usize () := fun i h => nomatch (blank _ _ ()).mpr h
    simp [eq,union,none]
  have reads := rest_start (alloc.vec.Vec.deref s.imports)
  rw [deref_val] at reads
  obtain ⟨b,run,good,all⟩ := combine space start reads ready
  exact ⟨k,w,a,init,put,push,b,run,good,by simpa [eq] using all⟩

end RustM4.SourceImage.Imported
