import Relations.M4.Providers
import Proofs.M4.Navigate
import Proofs.M4.IndexLayout

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure» solve RustM2

structure Keys (t : scope.Index Unit) (vs : Vec Provider) : Prop where
  valid : Aligned t
  fit : t.entries.val.length = vs.val.length
  unique : (vs.val.map Provider.key).Nodup
  exactKey : ∀ i, Entry t i 0#usize () ↔ i ∈ vs.val.map Provider.key

variable {t : scope.Index Unit} {vs : Vec Provider}

theorem Keys.empty : ∃ t, scope.Index.new Unit = .ok t ∧ Keys t (alloc.vec.Vec.new _) := by
  obtain ⟨index,get,valid,size,none⟩ := Ownership.empty Unit
  exact ⟨index,get,valid,by simp [size],by simp,fun i => by simp [←none i 0#usize ()]⟩

theorem add_key (keys : Keys t vs) (n : graph.Node) (i : graph.Instance)
    (room : vs.val.length < Usize.max) :
    ∃ b u zs, scope.Index.insert t i 0#usize () = .ok (b,u) ∧ Keys u zs ∧
      zs.val = record vs.val n (.Provider i) ∧ zs.val.length ≤ vs.val.length + 1 ∧
      (b = true ↔ i ∉ vs.val.map Provider.key) ∧
      (if b then alloc.vec.Vec.push vs ⟨n,i⟩ else Result.ok vs) = .ok zs := by
  obtain ⟨b,u,inserted,valid,iff,extra⟩ := insert keys.valid i 0#usize () (by rwa [keys.fit])
  have new : b = true ↔ i ∉ vs.val.map Provider.key := by
    simpa [keys.exactKey] using iff
  cases b with
  | false =>
    have present : i ∈ vs.val.map Provider.key := by
      by_contra miss
      cases new.mpr miss
    change u = t at extra
    subst u
    exact ⟨false,t,vs,inserted,keys,by simp [record,present],by omega,new,rfl⟩
  | true =>
    have unused := new.mp rfl
    obtain ⟨w,push,size⟩ := RustM2.push vs ⟨n,i⟩ room
    obtain ⟨len,added⟩ := extra
    refine ⟨true,u,w,inserted,⟨valid,by simp [len,size,keys.fit],?_,?_⟩,
      by simp [record,unused,size],by simp [size],new,push⟩
    · simp [size,List.nodup_append,keys.unique]
      intro p mem same
      exact unused (List.mem_map.mpr ⟨p,mem,UScalar.eq_of_val_eq same⟩)
    · intro j
      simp [size,added,keys.exactKey]

theorem Target.providers_kept {g s f n x u} (h : Target g s f n x u) :
    u.offers.provided = f.offers.provided := by
  have rest {t v ns a b} (edges : Edges g s t ns a b v) :
      v.offers.provided = t.offers.provided := by
    induction edges with
    | stop => rfl
    | next _ _ _ marked _ ih => rw [ih,marked.frame]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,head,tail⟩ := h
  rw [rest tail,head.frame]

theorem post {f : Facts} (aligned : Aligned f.offers.provided)
    (room : f.offers.provided.entries.val.length < Usize.max) (id key : graph.Instance)
    (xs : List Provider) (fresh : key ∉ xs.map Provider.key) :
    ∃ b u, scope.Index.insert f.offers.provided id key () = .ok (b,u) ∧
      Aligned u ∧ u.entries.val.length ≤ f.offers.provided.entries.val.length + 1 ∧
      Posted id xs f (.Provider key) {f with offers := {f.offers with provided := u}} := by
  obtain ⟨b,u,put,ok,new,more⟩ := insert aligned id key () room
  refine ⟨b,u,put,ok,?_⟩
  simp only [Posted,ite_eq_right fresh]
  cases b with
  | true =>
    obtain ⟨count,added⟩ := more
    exact ⟨by simp [count],trivial,fun i j => by simpa using added i j ()⟩
  | false =>
    change u = f.offers.provided at more
    subst u
    refine ⟨by omega,trivial,fun i j => ⟨Or.inl,?_⟩⟩
    rintro (found | ⟨rfl,rfl⟩)
    · exact found
    by_contra absent
    have := new.mpr (by rintro ⟨⟨⟩,h⟩; exact absent h)
    contradiction

end RustM4.Lookup
