import Proofs.M4.SourceScheduledReportsDetected
import Proofs.M4.SourceScheduledReportsWritten

/-! The rows of every first level are stored, and the size of its body bounds
their number. The two outer levels have no rows. -/

namespace RustM4.Configured.SourceScheduledReports

open Aeneas.Std katlang_kernel RustM2 Ownership SourceAdmission.SourceBranches
open SourceScheduledSettlement SourceScheduledResolution Structural SourceScheduledTables SourceImage

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g : graph.Graph} {i : graph.Instance}

private theorem paired {α β : Type} {R : α → β → Prop} {xs ys} (rel : List.Forall₂ R xs ys) :
    ∀ (i : Nat) y, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ R x y := by
  induction rel with
  | nil => simp
  | cons head _ ih =>
    intro i x read
    cases i with
    | zero =>
      cases Option.some.inj read
      exact ⟨_,rfl,head⟩
    | succ i => exact ih i x read

private theorem charges {ms : List graph.Member} {cs : List Nat}
    (rel : List.Forall₂ (HolderCost g) ms cs) : total (fromHolder g) ms = cs.sum := by
  induction rel with
  | nil => rfl
  | @cons m c ms cs head _ ih =>
    obtain ⟨q,a,prop,body,cost⟩ := head
    have fee : fromHolder g m = c := by
      unfold fromHolder
      rw [prop]
      dsimp only
      rw [body]
      dsimp only
      cases tag : beforeAssignment a with
      | none =>
        rw [tag] at cost
        simpa using cost.symm
      | some _ =>
        rw [tag] at cost
        obtain ⟨xs,rows,size⟩ := cost
        simpa [← rows.length] using size
    have : total (fromHolder g) (m::ms) = fromHolder g m + total (fromHolder g) ms := by simp [total]
    rw [this,List.sum_cons,fee,ih]

/-- A bare body has no rows. -/
private theorem bare_rows {a : graph.Algorithm} (bare : Bare g i a) {rows : List scope.Row}
    (form : Ownership.Written g i rows) : rows = [] := by
  obtain ⟨read,output,costs,holders,zero⟩ := bare
  have size := form.count read
  unfold rowCount at size
  rw [← output.length,charges holders,zero] at size
  exact List.length_eq_zero_iff.mp (by simpa using size)

/-- The rows of every first level. -/
theorem listed : Listed := by
  intro l input a old start k v b read body
  have actions := Expansion.ParserJobs.source_parser_actions
  have sum := body_total actions input
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨same,_,built⟩ := opened start
  obtain ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,parse,root,run,image,edges,entered'⟩ := input
  rw [same] at body ⊢
  have platform : 4294967295 ≤ Usize.max := RustM3.Driver.platform
  have room : ∀ x ∈ l.program.bodies.val, rowCount l.program x ≤ Usize.max := by
    intro x hit
    have one := at_most_total (bodyCost l.program) hit
    unfold bodyCost at one
    unfold bodyCost at sum
    omega
  have low := (List.getElem?_eq_some_iff.mp body).choose
  have small := low.trans_le l.program.bodies.property
  obtain ⟨j,rfl⟩ : ∃ j : graph.Instance, j.val = k := ⟨Usize.ofNatCore k (by
    simp [Usize.max,Usize.numBits] at small ⊢
    omega),rfl⟩
  obtain ⟨_,_,_,_,outer,_⟩ := id first.owners
  rcases build_rows edges room outer.separate built j v read with nil | ⟨form,place⟩
  · rw [nil]
    exact ⟨by simp,Nat.zero_le _⟩
  refine ⟨?_,(form.count body).le⟩
  rcases place with ordered | rfl | rfl
  · obtain ⟨_,direct⟩ := acquired_names run
    obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨⟨_,_,load⟩,_⟩,_,pairs,_,⟨_,_,top,kind,_,_,_,_,declared,_⟩,
      ⟨_,_,group,other,_,_,_,_,named,_⟩,_⟩ := Idle.acquired_catalogue image
    have shape : Shape l.program :=
      ⟨(image.reserved parse ParserRoom.Meter.parser_storage).rows,direct⟩
    have outside : ∀ b, l.program.bodies.val[l.prelude.owner.val]? = some b ∨
        l.program.bodies.val[l.prelude.math.val]? = some b → b.kind ≠ .Inferred := by
      rintro b (hit | hit)
      · cases Option.some.inj (top.symm.trans hit)
        simp [kind]
      cases Option.some.inj (group.symm.trans hit)
      simp [other]
    have enter : l.root = some i := by
      obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := image
      exact same.trans root
    obtain ⟨_,check,_,views⟩ := first_walk parse image edges
    cases Result.ok_injective (check.symm.trans entered'.2.2)
    obtain ⟨view,shaped,all,below,_⟩ := views i enter
    have held {x : Part} : x ∈ view.nodes ↔ Host.Storage.InRange l.program x := by
      rw [all]
      exact Host.Storage.within ..
    obtain ⟨last,track,_,order,flags⟩ := tracked shape outside first.owners shaped (by
      intro j hit
      cases Option.some.inj (enter.symm.trans hit)
      obtain ⟨_,_,_,stored⟩ := image.position parse enter
      exact ⟨held.mpr (List.getElem?_eq_some_iff.mp stored).choose,below.mp rfl⟩)
    have names := (SourceReachedSettlement.input_reads
      ⟨t,cap,profile,ops,policy,inputs,d,i,fit,legal,parse,root,run,image,edges,entered'⟩).named edges
    obtain ⟨w,was,_,_,rows,_⟩ := paired flags j.val v read
    intro r hit
    exact under_whole shaped names (by omega)
      (track.kept j (order ▸ ordered) w was r (rows ▸ hit))
  · rw [bare_rows outer.module form]
    simp
  · rw [bare_rows outer.bindings form]
    simp

end RustM4.Configured.SourceScheduledReports
