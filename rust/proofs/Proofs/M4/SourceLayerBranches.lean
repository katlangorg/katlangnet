import Proofs.M4.SourceBranchProjection

/-! A solver step consults two auxiliary layers before updating the primary
facts. Track a single rowless calculation in the primary table. The index
tables need no alignment, and the tracked slot need not be present. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel
open katlang_kernel.«structure».solve

namespace BranchFacts

open katlang_kernel.«structure» Access.Root Lookup.Census

variable {j i : graph.Instance} {f t : Facts}

private theorem BranchAt.revise {a back} (h : BranchAt j f)
    (edit : Facts.edit f i = .ok (a,back)) (v : Summary)
    (same : i = j → (v.row,v.link) = (a.row,a.link)) : BranchAt j (back v) :=
  h.put edit v (fun here => Prod.mk.inj (same here))

private theorem BranchAt.references (h : BranchAt j f) (step : References f t) : BranchAt j t := by
  unfold BranchAt
  rw [reference_summaries step]
  exact h

private theorem BranchAt.projected {g s c d} (h : BranchAt j f)
    (run : queries.Facts.project f g s i c = .ok (t,d)) : BranchAt j t := by
  unfold BranchAt
  rw [project run]
  exact h

/-- Provider scanning records reference paths and may append keys to the
offer index. The subsequent summary edit uses the actual returned owner. -/
private theorem providerScan (j : graph.Instance) (g : graph.Graph) (s : scope.Scopes)
    (owner : graph.Instance) : ∀ it x c ps seen closed, BranchAt j x →
      Returns (fun p => BranchAt j p.1) (opens.Facts.providers_loop it x g s owner c ps seen closed) := by
  apply opens.Facts.providers_loop.fixpoint_induct g s owner
    (motive := fun loop => ∀ it x c ps seen closed, BranchAt j x →
      Returns (fun p => BranchAt j p.1) (loop it x c ps seen closed))
  · frame_admissible
  intro loop ih it x c ps seen closed h out run
  dsimp only at run
  obtain ⟨⟨node,next⟩,_,run⟩ := returned run
  cases node
  · cases Result.ok_injective run
    exact h
  obtain ⟨⟨answer,y,_⟩,target,run⟩ := returned run
  have recorded := h.references (path_record target)
  cases answer <;> try exact ih next y _ _ _ _ recorded out run
  obtain ⟨⟨fresh,_⟩,_,run⟩ := returned run
  cases fresh
  · exact ih next y _ _ _ _ recorded out run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,keys⟩,_,run⟩ := returned run
  exact ih next {y with offers := {y.offers with provided := keys}} _ _ _ _ recorded out run

private theorem BranchAt.providers {g s c d} (h : BranchAt j f)
    (run : opens.Facts.providers f g s i c = .ok (t,d)) : BranchAt j t := by
  unfold opens.Facts.providers at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact h
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨x,id,c',ps,closed⟩,scan,run⟩ := returned run
  have scanned : BranchAt j x := providerScan j g s i _ f c _ _ _ h (x,id,c',ps,closed) scan
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  exact scanned.revise write _ (fun _ => rfl)

private theorem BranchAt.detect {g s c u d} (h : BranchAt j f)
    (run : inputs.Facts.detect f g s i c = .ok (t,u,d)) : BranchAt j t := by
  unfold inputs.Facts.detect at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact h
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨a,_⟩,write,run⟩ := returned run
  obtain ⟨⟨_,b⟩,changed,run⟩ := returned run
  have old : a = b := by
    split at changed
    · exact (Prod.mk.inj (Result.ok_injective changed)).2
    obtain ⟨_,_,changed⟩ := returned changed
    exact (Prod.mk.inj (Result.ok_injective changed)).2
  subst b
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact h.revise write _ (fun _ => rfl)

set_option maxHeartbeats 1400000 in
/-- Transport is the only stage that can replace the link. The successful
row read that enables its writes rules out the tracked handle. -/
private theorem BranchAt.transport {g formation c d} (h : BranchAt j f)
    (run : queries.Facts.transport f g i formation c = .ok (t,d)) : BranchAt j t := by
  unfold queries.Facts.transport at run
  obtain ⟨a,read,run⟩ := returned run
  cases row : a.row <;> simp only [row] at run
  case none => cases Result.ok_injective run; exact h
  have apart : i ≠ j := by
    intro here
    subst i
    rw [(h a (slot.mp read)).1] at row
    cases row
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨x,_⟩,extent,run⟩ := returned run
  have sized : BranchAt j x := by
    split at extent
    · obtain ⟨⟨_,_⟩,_,extent⟩ := returned extent
      obtain ⟨_,_,extent⟩ := returned extent
      split at extent
      · cases Result.ok_injective extent; exact h
      obtain ⟨⟨_,_⟩,write,extent⟩ := returned extent
      cases Result.ok_injective extent
      exact h.revise write _ (fun _ => rfl)
    cases Result.ok_injective extent
    exact h
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨y,_⟩,link,run⟩ := returned run
  have linked : BranchAt j y := by
    split at link
    · obtain ⟨_,_,link⟩ := returned link
      obtain ⟨_,_,link⟩ := returned link
      split at link
      · cases Result.ok_injective link; exact sized
      obtain ⟨⟨_,_⟩,write,link⟩ := returned link
      cases Result.ok_injective link
      exact sized.revise write _ (fun here => (apart here).elim)
    cases Result.ok_injective link
    exact sized
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨z,_⟩,endpoint,run⟩ := returned run
  have located : BranchAt j z := by
    split at endpoint
    · obtain ⟨⟨_,_⟩,_,endpoint⟩ := returned endpoint
      obtain ⟨_,_,endpoint⟩ := returned endpoint
      split at endpoint
      · cases Result.ok_injective endpoint; exact linked
      obtain ⟨_,set,endpoint⟩ := returned endpoint
      cases Result.ok_injective endpoint
      exact linked.endpoint set
    cases Result.ok_injective endpoint
    exact linked
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run; exact located
    obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    cases Result.ok_injective run
    exact located.revise write _ (fun _ => rfl)
  cases Result.ok_injective run
  exact located

private theorem BranchAt.directPath {g s n c r d} (h : BranchAt j f)
    (run : opens.Facts.direct_row f g s i n c = .ok (r,t,d)) : BranchAt j t := by
  unfold opens.Facts.direct_row at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨e,_,run⟩ := returned run
  cases term : e.term <;> simp only [term] at run <;> try (cases Result.ok_injective run; exact h)
  case Read =>
    obtain ⟨selected,_,run⟩ := returned run
    cases selected with
    | none =>
      obtain ⟨⟨pending,_⟩,_,run⟩ := returned run
      cases pending
      case true => cases Result.ok_injective run; exact h
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      cases Result.ok_injective run
      exact h
    | some decl =>
      cases decl with
      | Parameter => cases Result.ok_injective run; exact h
      | Property =>
        dsimp only at run
        split at run
        · cases Result.ok_injective run; exact h
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨_,dest,_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨old,_⟩,target,run⟩ := returned run
        obtain ⟨⟨_,_⟩,wait,run⟩ := returned run
        cases Result.ok_injective run
        have targeted := h.revise target {old with direct_target := dest} (fun _ => rfl)
        exact targeted.revise wait _ (fun _ => rfl)
  case Block =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,dest,_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨old,_⟩,target,run⟩ := returned run
    obtain ⟨⟨_,_⟩,wait,run⟩ := returned run
    cases Result.ok_injective run
    have targeted := h.revise target {old with direct_target := dest} (fun _ => rfl)
    exact targeted.revise wait _ (fun _ => rfl)

private theorem BranchAt.direct {g s c d} (h : BranchAt j f)
    (run : opens.Facts.direct_namespace f g s i c = .ok (t,d)) : BranchAt j t := by
  unfold opens.Facts.direct_namespace at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
  cases row : a.row <;> simp only [row] at run
  case none => cases Result.ok_injective run; exact h
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨x,_,_⟩,select,run⟩ := returned run
  have path : BranchAt j x := by
    split at select
    · cases Result.ok_injective select; exact h
    split at select
    · cases Result.ok_injective select; exact h
    split at select
    · obtain ⟨_,_,select⟩ := returned select
      split at select
      · obtain ⟨⟨_,_,_⟩,traced,select⟩ := returned select
        cases Result.ok_injective select
        exact h.directPath traced
      cases Result.ok_injective select; exact h
    cases Result.ok_injective select; exact h
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact path
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨y,miss,run⟩ := returned run
  have marked : BranchAt j y := by
    split at miss
    · obtain ⟨_,_,miss⟩ := returned miss
      obtain ⟨_,_,miss⟩ := returned miss
      obtain ⟨⟨_,_⟩,write,miss⟩ := returned miss
      cases Result.ok_injective miss
      exact path.revise write _ (fun _ => rfl)
    cases Result.ok_injective miss
    exact path
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  exact marked.revise write _ (fun _ => rfl)

set_option maxHeartbeats 1500000 in
private theorem primary (g : graph.Graph) (s : scope.Scopes) (l : Layers) (c : Changes)
    (i : graph.Instance) (h : BranchAt j f) :
    Returns (fun p => BranchAt j p.2.2.1) (Layers.step l g s f i c) := by
  unfold Layers.step
  -- The raw and lower passes supply the guard but never replace f.
  iterate 17 (refine Ownership.Deferred.observe ?_; port_arg)
  refine Ownership.Deferred.observe ?_
  intro gate out run
  obtain ⟨⟨old,_⟩,guard,run⟩ := returned run
  obtain ⟨⟨_,_⟩,project,run⟩ := returned run
  obtain ⟨⟨_,_⟩,providers,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,detect,run⟩ := returned run
  obtain ⟨⟨_,_⟩,transport,run⟩ := returned run
  obtain ⟨⟨_,_⟩,direct,run⟩ := returned run
  cases Result.ok_injective run
  have guarded := h.revise guard {old with guard := gate} (fun _ => rfl)
  have listed := (guarded.projected project).providers providers
  have inputs := listed.detect detect
  exact (inputs.transport transport).direct direct

end BranchFacts

/-- A returned layer step preserves both branch fields at the tracked
handle, with no lookup or alignment premise for either auxiliary layer. -/
theorem source_layer_branches {g : graph.Graph} {s u : scope.Scopes} {f t : «structure».Facts}
    {l k : Layers} {c d : Changes} {i j : graph.Instance}
    (call : Layers.step l g s f i c = .ok (k,u,t,d))
    (before : ∀ a, f.summary j = .ok a → a.row = none ∧ a.link = .Calculation) :
    ∀ a, t.summary j = .ok a → a.row = none ∧ a.link = .Calculation := by
  have start : BranchFacts.BranchAt j f := fun a get => before a (BranchFacts.slot.mpr get)
  have ready : BranchFacts.BranchAt j t := BranchFacts.primary g s l c i start (k,u,t,d) call
  exact fun a get => ready a (BranchFacts.slot.mp get)

end RustM4.SourceAdmission
