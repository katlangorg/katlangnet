import Proofs.M4.SourceBranchQueue

/-! Stamping a module and postponing a clause edit different fields of
an existing slot. Neither changes whether an arm points to a branch. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage modules.acquire

variable {g h : graph.Graph} {i : graph.Instance}

theorem Guarded.mark {unit} (ok : Guarded g) (edit : Marked g h i unit)
    (wait : unit = none → Stored g i) : Guarded h ∧ Carries g h := by
  obtain ⟨a,bs,read,rfl,store⟩ := edit
  have low := (List.getElem?_eq_some_iff.mp read).choose
  have move : Carries g {g with bodies := bs} := by
    rintro j ⟨b,hit,kind⟩
    by_cases same : i.val = j.val
    · cases UScalar.eq_of_val_eq same
      cases Option.some.inj (read.symm.trans hit)
      change ∃ b, bs.val[i.val]? = some b ∧ b.kind = .Branch
      rw [store,List.getElem?_set_self low]
      cases unit <;> exact ⟨_,rfl,kind⟩
    refine ⟨b,?_,kind⟩
    change bs.val[j.val]? = some b
    rwa [store,List.getElem?_set_ne same]
  refine ⟨⟨?_,?_⟩,move⟩
  · intro j b get flag
    change bs.val[j.val]? = some b at get
    rw [store] at get
    by_cases same : i.val = j.val
    · cases UScalar.eq_of_val_eq same
      rw [List.getElem?_set_self low] at get
      cases Option.some.inj get
      cases unit with
      | none => exact (wait rfl).branch a read
      | some => exact ok.waiting i a read flag
    rw [List.getElem?_set_ne same] at get
    exact ok.waiting j b get flag
  intro b mem
  obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mem
  change bs.val[k]? = some b at get
  rw [store] at get
  have prior : PointsToBranches g b := by
    by_cases same : i.val = k
    · subst k
      rw [List.getElem?_set_self low] at get
      cases Option.some.inj get
      cases unit <;> exact ok.arms a (List.mem_of_getElem? read)
    rw [List.getElem?_set_ne same] at get
    exact ok.arms b (List.mem_of_getElem? get)
  exact fun family arm hit => move _ (prior family arm hit)

theorem Guarded.flags {ps} (ok : Guarded g) (steps : Flags g ps h)
    (branches : ∀ p ∈ ps, Stored g p.body) : Guarded h ∧ Carries g h := by
  induction steps with
  | none => exact ⟨ok,fun _ hold => hold⟩
  | next edit _ ih =>
    obtain ⟨next,move⟩ := ok.mark edit (fun _ => branches _ (List.mem_cons_self ..))
    obtain ⟨done,later⟩ := ih next
      (fun p mem => move _ (branches p (List.mem_cons_of_mem _ mem)))
    exact ⟨done,move.trans later⟩

theorem Guarded.postpone {l n inputs c x k m w todo} (ok : Guarded g)
    (q : Queued g (.Visit c x :: todo)) (tag : x.branch = some w)
    (visit : Loader.visit l g n inputs c x = .ok (k,h,m)) :
    k.work = l.work ∧ Guarded h ∧ Queued h todo := by
  have site := q c x (List.mem_cons_self ..) w tag
  obtain ⟨_,_,steps,names⟩ := flag_write (Loading.postponed tag visit)
  obtain ⟨after,move⟩ := ok.flags steps (fun p mem => by
    rw [names p mem]
    exact site)
  refine ⟨?_,after,Queued.later ?_ move⟩
  · obtain ⟨_,rfl⟩ := Loading.pending tag visit
    rfl
  exact fun y z mem => q y z (List.mem_cons_of_mem _ mem)

end RustM4.SourceAdmission.SourceBranches
