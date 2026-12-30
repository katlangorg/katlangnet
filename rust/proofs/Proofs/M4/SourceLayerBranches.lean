import Proofs.M4.PostedResult

/-! A solver step consults two auxiliary layers before updating the primary
facts. Track a single rowless calculation in the primary table. The index
tables need no alignment, and the tracked slot need not be present. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel
open katlang_kernel.«structure».solve

namespace SourceLayerBranches

open katlang_kernel.«structure» Access.Root Lookup.Census

private def Rowless (j : graph.Instance) (x : Facts) : Prop :=
  ∀ a, x.summary j = .ok a → a.row = none ∧ a.link = .Calculation

variable {j i : graph.Instance} {f t : Facts}

/-- A successful edit has an old value at its own index. At every other
index even a missing entry is unchanged. -/
private theorem Rowless.revise {a back} (h : Rowless j f)
    (edit : Facts.edit f i = .ok (a,back)) (v : Summary)
    (same : i = j → (v.row,v.link) = (a.row,a.link)) : Rowless j (back v) := by
  obtain ⟨hit,write⟩ := edited edit v
  rw [write]
  intro b read
  by_cases here : i = j
  · subst i
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    have eq : v = b := by simpa [Facts.summary,fetch,RustM3.write_val,low] using read
    subst b
    obtain ⟨row,link⟩ := Prod.mk.inj (same rfl)
    rw [row,link]
    exact h a (by simp [Facts.summary,fetch,hit])
  have apart : i.val ≠ j.val := fun eq => here (UScalar.eq_of_val_eq eq)
  apply h b
  simpa [Facts.summary,fetch,RustM3.write_val,List.getElem?_set_ne apart] using read

private theorem Rowless.references (h : Rowless j f) (step : References f t) : Rowless j t := by
  unfold References at step
  rw [step]
  exact h

private theorem Rowless.mark {n r back} (h : Rowless j f)
    (write : Facts.at f n = .ok (r,back)) (v : Reference) : Rowless j (back v) :=
  h.references ((show References f f from rfl).write write v)

private theorem answerScan (j : graph.Instance) :
    ∀ x c k, Rowless j x → Returns (fun p => Rowless j p.1) (opens.Facts.keep_loop x c k) := by
  apply opens.Facts.keep_loop.fixpoint_induct
    (motive := fun loop => ∀ x c k, Rowless j x → Returns (fun p => Rowless j p.1) (loop x c k))
  · frame_admissible
  intro loop ih x c k h out run
  dsimp only at run
  obtain ⟨answer,_,run⟩ := returned run
  cases answer
  · cases Result.ok_injective run
    exact h
  obtain ⟨⟨_,keys⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact ih {x with offers := {x.offers with answers := keys}} _ _ h out run

private theorem Rowless.save {c d} (h : Rowless j f)
    (run : opens.Facts.keep f c = .ok (t,d)) : Rowless j t := by
  unfold opens.Facts.keep at run
  obtain ⟨⟨x,b,v,k,l,w,r,n⟩,scan,run⟩ := returned run
  have kept : Rowless j x := answerScan j f c _ h (x,b,v,k,l,w,r,n) scan
  change (if (n != 0#usize) = true then Result.ok (x,_) else Result.ok (x,_)) = .ok (t,d) at run
  split at run <;> cases Result.ok_injective run <;> exact kept

set_option maxHeartbeats 2400000 in
private theorem resolveNames (j : graph.Instance) (g : graph.Graph) (s : scope.Scopes)
    (id : graph.Instance) : ∀ it x c, Rowless j x → Returns (fun p => Rowless j p.1)
      (queries.Facts.reads_loop it x g s id c) := by
  apply queries.Facts.reads_loop.fixpoint_induct g s id
    (motive := fun loop => ∀ it x c, Rowless j x → Returns (fun p => Rowless j p.1) (loop it x c))
  · frame_admissible
  intro loop ih it x c h out run
  dsimp only at run
  obtain ⟨⟨node,next⟩,_,run⟩ := returned run
  cases node
  · cases Result.ok_injective run
    exact h
  obtain ⟨e,_,run⟩ := returned run
  cases term : e.term <;> simp only [term] at run <;> try exact ih next x c h out run
  all_goals
    obtain ⟨site,_,run⟩ := returned run
    cases site
    · exact ih next x c h out run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨result,_⟩,_,run⟩ := returned run
    obtain ⟨⟨y,_,_,_⟩,directive,run⟩ := returned run
    have eq : x = y := by
      cases result <;> try exact (Prod.mk.inj (Result.ok_injective directive)).1
      obtain ⟨_,_,directive⟩ := returned directive
      exact (Prod.mk.inj (Result.ok_injective directive)).1
    subst y
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,write,run⟩ := returned run
    obtain ⟨⟨_,_⟩,retain,run⟩ := returned run
    exact ih next _ _ ((h.mark write _).save retain) out run

private theorem Rowless.resolve {g s c d} (h : Rowless j f)
    (run : queries.Facts.reads f g s i c = .ok (t,d)) : Rowless j t := by
  unfold queries.Facts.reads at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact resolveNames j g s i _ f c h (t,d) run

set_option maxHeartbeats 1500000 in
private theorem Rowless.annotate {g s n c d} (h : Rowless j f)
    (run : queries.Facts.expression f g s n c = .ok (t,d)) : Rowless j t := by
  unfold queries.Facts.expression at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨⟨x,_,_⟩,via,run⟩ := returned run
  have routed : Rowless j x := by
    cases term : e.term <;> simp only [term] at via
    case Read =>
      obtain ⟨_,_,via⟩ := returned via
      obtain ⟨⟨_,_⟩,_,via⟩ := returned via
      cases Result.ok_injective via
      exact h
    case Grace =>
      obtain ⟨_,_,via⟩ := returned via
      cases Result.ok_injective via
      exact h
    case Dot _ _ _ args _ =>
      obtain ⟨_,_,via⟩ := returned via
      obtain ⟨_,_,via⟩ := returned via
      obtain ⟨⟨_,_⟩,write,via⟩ := returned via
      by_cases called : core.option.Option.is_some args = true
      · simp only [ite_eq_left called] at via
        cases Result.ok_injective via
        exact h.mark write _
      simp only [ite_eq_right called] at via
      obtain ⟨⟨_,_⟩,_,via⟩ := returned via
      cases Result.ok_injective via
      exact h.mark write _
    all_goals cases Result.ok_injective via; exact h
  obtain ⟨⟨_,_⟩,receiver,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,path,run⟩ := returned run
  cases Result.ok_injective run
  exact (routed.mark receiver _).mark path _

private theorem projectNodes (j : graph.Instance) (g : graph.Graph) (s : scope.Scopes)
    (ns : alloc.vec.Vec graph.Node) : ∀ x c k, Rowless j x → Returns (fun p => Rowless j p.1)
      (queries.Facts.project_loop x g s c ns k) := by
  apply queries.Facts.project_loop.fixpoint_induct g s ns
    (motive := fun loop => ∀ x c k, Rowless j x → Returns (fun p => Rowless j p.1) (loop x c k))
  · frame_admissible
  intro loop ih x c k h out run
  dsimp only at run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨node,_,run⟩ := returned run
    cases node
    · exact ih _ _ _ h out run
    obtain ⟨⟨_,_⟩,step,run⟩ := returned run
    exact ih _ _ _ (h.annotate step) out run
  cases Result.ok_injective run
  exact h

private theorem Rowless.project {g s c d} (h : Rowless j f)
    (run : queries.Facts.project f g s i c = .ok (t,d)) : Rowless j t := by
  unfold queries.Facts.project at run
  obtain ⟨⟨_,_⟩,read,run⟩ := returned run
  obtain ⟨level,_,run⟩ := returned run
  exact projectNodes j g s level.occurrences _ _ _ (h.resolve read) (t,d) run

/-- Provider scanning records reference paths and may append keys to the
offer index. The subsequent summary edit uses the actual returned owner. -/
private theorem providerScan (j : graph.Instance) (g : graph.Graph) (s : scope.Scopes)
    (owner : graph.Instance) : ∀ it x c ps seen closed, Rowless j x →
      Returns (fun p => Rowless j p.1) (opens.Facts.providers_loop it x g s owner c ps seen closed) := by
  apply opens.Facts.providers_loop.fixpoint_induct g s owner
    (motive := fun loop => ∀ it x c ps seen closed, Rowless j x →
      Returns (fun p => Rowless j p.1) (loop it x c ps seen closed))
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

private theorem Rowless.providers {g s c d} (h : Rowless j f)
    (run : opens.Facts.providers f g s i c = .ok (t,d)) : Rowless j t := by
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
  have scanned : Rowless j x := providerScan j g s i _ f c _ _ _ h (x,id,c',ps,closed) scan
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  exact scanned.revise write _ (fun _ => rfl)

private theorem Rowless.detect {g s c u d} (h : Rowless j f)
    (run : inputs.Facts.detect f g s i c = .ok (t,u,d)) : Rowless j t := by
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

private theorem Rowless.destination {g n e} (h : Rowless j f)
    (run : queries.Facts.set_endpoint f g i n e = .ok t) : Rowless j t := by
  unfold queries.Facts.set_endpoint at run
  obtain ⟨⟨x,_⟩,first,run⟩ := returned run
  have named : Rowless j x := by
    cases e <;> try (cases Result.ok_injective first; exact h)
    obtain ⟨_,check,first⟩ := returned first
    cases Result.ok_injective first
    split at check
    · obtain ⟨_,_,check⟩ := returned check
      obtain ⟨⟨_,_⟩,write,check⟩ := returned check
      cases Result.ok_injective check
      exact h.revise write _ (fun _ => rfl)
    cases Result.ok_injective check
    exact h
  obtain ⟨⟨_,_⟩,write,run⟩ := returned run
  cases Result.ok_injective run
  exact named.revise write _ (fun _ => rfl)

set_option maxHeartbeats 1400000 in
/-- Transport is the only stage that can replace the link. The successful
row read that enables its writes rules out the tracked handle. -/
private theorem Rowless.transport {g formation c d} (h : Rowless j f)
    (run : queries.Facts.transport f g i formation c = .ok (t,d)) : Rowless j t := by
  unfold queries.Facts.transport at run
  obtain ⟨a,read,run⟩ := returned run
  cases row : a.row <;> simp only [row] at run
  case none => cases Result.ok_injective run; exact h
  have apart : i ≠ j := by
    intro here
    subst i
    rw [(h a read).1] at row
    cases row
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨x,_⟩,extent,run⟩ := returned run
  have sized : Rowless j x := by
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
  have linked : Rowless j y := by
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
  have located : Rowless j z := by
    split at endpoint
    · obtain ⟨⟨_,_⟩,_,endpoint⟩ := returned endpoint
      obtain ⟨_,_,endpoint⟩ := returned endpoint
      split at endpoint
      · cases Result.ok_injective endpoint; exact linked
      obtain ⟨_,set,endpoint⟩ := returned endpoint
      cases Result.ok_injective endpoint
      exact linked.destination set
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

private theorem Rowless.directPath {g s n c r d} (h : Rowless j f)
    (run : opens.Facts.direct_row f g s i n c = .ok (r,t,d)) : Rowless j t := by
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

private theorem Rowless.direct {g s c d} (h : Rowless j f)
    (run : opens.Facts.direct_namespace f g s i c = .ok (t,d)) : Rowless j t := by
  unfold opens.Facts.direct_namespace at run
  obtain ⟨a,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run; exact h
  cases row : a.row <;> simp only [row] at run
  case none => cases Result.ok_injective run; exact h
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨x,_,_⟩,select,run⟩ := returned run
  have path : Rowless j x := by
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
  have marked : Rowless j y := by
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
    (i : graph.Instance) (h : Rowless j f) :
    Returns (fun p => Rowless j p.2.2.1) (Layers.step l g s f i c) := by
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
  have listed := (guarded.project project).providers providers
  have inputs := listed.detect detect
  exact (inputs.transport transport).direct direct

end SourceLayerBranches

/-- A returned layer step preserves both branch fields at the tracked
handle, with no lookup or alignment premise for either auxiliary layer. -/
theorem source_layer_branches {g : graph.Graph} {s u : scope.Scopes} {f t : «structure».Facts}
    {l k : Layers} {c d : Changes} {i j : graph.Instance}
    (call : Layers.step l g s f i c = .ok (k,u,t,d))
    (before : ∀ a, f.summary j = .ok a → a.row = none ∧ a.link = .Calculation) :
    ∀ a, t.summary j = .ok a → a.row = none ∧ a.link = .Calculation :=
  SourceLayerBranches.primary g s l c i (j := j) (f := f) before (k,u,t,d) call

end RustM4.SourceAdmission
