import Proofs.M4.RowlessBody

/-! Follow actual enclosures through the work stack. A call to a
directive is always in a term. No task scanning a term can have a
rowless clause as its outermost pending context. -/

namespace RustM4.SourceImage.NoLoads

open Aeneas.Std katlang_kernel modules.discover RustM2 Access.Root

variable {g : graph.Graph} {x y : Scan} {n : graph.Node} {c : modules.discover.Context}

set_option maxHeartbeats 1600000 in
private theorem row (ok : Ready g x) (allow : Writable g c.branch)
    (run : Scan.row x g n c = .ok y) : Ready g y := by
  rw [Scan.row] at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none =>
    cases t : e.term <;> rw [t] at run
    case Block id =>
      obtain ⟨d,lower,run⟩ := returned run
      obtain ⟨p,push,run⟩ := returned run
      cases Result.ok_injective run
      exact ok.add (x := .Body id d) (fun b found blank =>
        (allow b ((Loading.ScanProof.sibling lower).trans found) blank).elim) push
    all_goals
      obtain ⟨p,push,run⟩ := returned run
      cases Result.ok_injective run
      exact ok.add (x := .Children n c 0#usize) allow push
  | some args =>
    obtain ⟨f,_,run⟩ := returned run
    obtain ⟨v,push,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨?_,ok.work⟩
    intro load mem
    change load ∈ v.val at mem
    rw [Host.pushedAny push] at mem
    rcases List.mem_append.mp mem with prior | new
    · exact ok.sites load prior
    cases List.mem_singleton.mp new
    exact allow

private theorem next {task : Task} (zero : Ownership.containsRows g 0#usize [])
    (ok : Ready g x) (valid : Valid g task) (run : Scan.step x g task = .ok y) :
    Ready g y := by
  unfold Scan.step at run
  cases task with
  | Body => exact body zero ok valid run
  | Row => exact row ok valid run
  | Children n c i =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ok
    | some pair =>
      obtain ⟨m,pos⟩ := pair
      obtain ⟨j,_,run⟩ := returned run
      obtain ⟨p,push,run⟩ := returned run
      have more := ok.add (x := .Children n c j) valid push
      obtain ⟨b,_,run⟩ := returned run
      cases b
      · rw [ite_eq_right Bool.false_ne_true] at run
        obtain ⟨d,sub,run⟩ := returned run
        obtain ⟨u,add,run⟩ := returned run
        cases Result.ok_injective run
        exact Ready.add (s := {x with work := p}) (x := .Row m d) more
          (by change Writable g d.branch;rw [Loading.ScanProof.nested sub];exact valid) add
      rw [ite_eq_left rfl] at run
      cases Result.ok_injective run
      exact more

private theorem walk_sites (zero : Ownership.containsRows g 0#usize []) :
    ∀ x, Returns (fun v : alloc.vec.Vec Load => Ready g x → WritableSites g v.val)
      (sites_loop g x) := by
  apply sites_loop.fixpoint_induct g
    (motive := fun loop => ∀ x, Returns
      (fun v : alloc.vec.Vec Load => Ready g x → WritableSites g v.val) (loop x))
  · frame_admissible
  intro loop ih x v run good
  dsimp only at run
  obtain ⟨⟨o,w⟩,pop,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact good.sites
  | some task =>
    obtain ⟨y,edit,run⟩ := returned run
    obtain ⟨valid,rest⟩ := good.work.pop pop
    exact ih y v run (next (x := {x with work := w}) zero ⟨good.sites,rest⟩ valid edit)

theorem writable {key start xs} (zero : Ownership.containsRows g 0#usize [])
    (run : sites g key start = .ok xs) : WritableSites g xs.val := by
  rw [sites] at run
  obtain ⟨p,empty,run⟩ := returned run
  obtain ⟨w,push,run⟩ := returned run
  apply walk_sites zero _ _ run
  refine ⟨by simp [WritableSites,alloc.vec.Vec.new],?_⟩
  have fresh : HoldsCells (Valid g) p := by
    simp [walk.Pending.new] at empty
    subst p
    simp [HoldsCells]
  refine fresh.push ?_ push
  intro b hit
  cases hit

end RustM4.SourceImage.NoLoads
