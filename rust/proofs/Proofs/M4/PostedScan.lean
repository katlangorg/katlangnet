import Proofs.M4.PostedPath

/-! The per-scan set counts a key once. The longer-lived index
retains a pair exactly when it was already present or was in
this scan. Repeated paths use the same pair. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure»

variable {f t x y : Facts} {id : graph.Instance}

abbrev ListOf := alloc.vec.Vec Provider

structure Added (base : Facts) (owner : graph.Instance) (out : Facts) (ps : ListOf) : Prop where
  shape : out = {base with
    references := out.references
    offers := {base.offers with provided := out.offers.provided}}
  aligned : Aligned out.offers.provided
  pairs : ∀ i j, Entry out.offers.provided i j () ↔
    Entry base.offers.provided i j () ∨ i = owner ∧ j ∈ ps.val.map Provider.key

variable {ps qs : ListOf}

theorem Added.fresh (valid : Aligned f.offers.provided) : Added f id f (alloc.vec.Vec.new _) :=
  ⟨rfl,valid,by simp⟩

theorem Added.record (prior : Added f id x ps) (step : References x t) : Added f id t ps := by
  unfold References at step
  rw [step]
  exact ⟨by rw [prior.shape],prior.aligned,prior.pairs⟩

theorem Added.insert {n k b a} (prior : Added f id x ps)
    (append : qs.val = ps.val ++ [⟨n,k⟩])
    (step : scope.Index.insert x.offers.provided id k () = .ok (b,a)) :
    Added f id {x with offers := {x.offers with provided := a}} qs := by
  obtain ⟨aligned,_,entries,_⟩ := posted_unit prior.aligned step
  refine ⟨by rw [prior.shape],aligned,?_⟩
  intro i j
  change Entry a i j () ↔ _
  rw [entries,prior.pairs,append]
  simp [or_assoc,and_or_left]

private theorem scan (g : graph.Graph) (s : scope.Scopes) (base : Facts) (owner : graph.Instance) :
    ∀ it x c vs seen closed, Added base owner x vs → Lookup.Keys seen vs →
      Returns (fun p => p.2.1 = owner ∧ Added base owner p.1 p.2.2.2.1 ∧
        (p.2.2.2.1.val.map Provider.key).Nodup)
        (opens.Facts.providers_loop it x g s owner c vs seen closed) := by
  apply opens.Facts.providers_loop.fixpoint_induct g s owner
    (motive := fun loop => ∀ it x c vs seen closed, Added base owner x vs → Lookup.Keys seen vs →
      Returns (fun p => p.2.1 = owner ∧ Added base owner p.1 p.2.2.2.1 ∧
        (p.2.2.2.1.val.map Provider.key).Nodup) (loop it x c vs seen closed))
  · frame_admissible
  · intro loop ih it x c vs seen closed h keys p run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨rfl,h,keys.unique⟩
    | some n =>
      obtain ⟨⟨a,y,_⟩,step,run⟩ := returned run
      have hy := h.record (path_record step)
      cases a <;> try exact ih j y _ _ _ _ hy keys _ run
      obtain ⟨⟨flag,seen'⟩,put,run⟩ := returned run
      cases flag with
      | false =>
        have same := (posted_unit keys.valid put).2.2.2 rfl
        subst seen'
        exact ih j y _ _ _ _ hy keys _ run
      | true =>
        obtain ⟨_,append,run⟩ := returned run
        obtain ⟨⟨_,_⟩,write,run⟩ := returned run
        obtain ⟨next,eq⟩ := keys.appended put append
        exact ih j _ _ _ _ _ (hy.insert eq write) next _ run

theorem scan_result {g s it seen c ps i r flag} (valid : Aligned f.offers.provided)
    (fresh : scope.Index.new Unit = .ok seen)
    (run : opens.Facts.providers_loop it f g s id c (alloc.vec.Vec.new _) seen true =
      .ok (x,i,r,ps,flag)) :
    i = id ∧ Added f id x ps ∧ (ps.val.map Provider.key).Nodup := by
  obtain ⟨_,make,keys⟩ := Lookup.Keys.empty
  cases Result.ok_injective (make.symm.trans fresh)
  exact scan g s f id it _ _ _ _ _ (Added.fresh valid) keys _ run

end RustM4.Lookup.Census
