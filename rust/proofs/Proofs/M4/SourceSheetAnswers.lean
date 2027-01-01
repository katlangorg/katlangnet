import Proofs.M4.SourceSheetResolution
import Proofs.M4.SourceSheetAnswersSites
import Proofs.M4.SourceSheetAnswersReads
import Proofs.M4.SourceSheetAnswersVotes
import Proofs.M4.SourceSheetAnswersDetect
import Proofs.M4.SourceSheetAnswersStep
import Proofs.M4.SourceSheetAnswersSeed
import Proofs.M4.SourceSheetAnswersEarlier
import Proofs.M4.SourceSheetAnswersHead
import Proofs.M4.SourceSheetAnswersCycles
import Proofs.M4.SourceSheetAnswersRounds
import Proofs.M4.SourceSheetAnswersParser
import Proofs.M4.SourceSheetAnswersLower
import Proofs.M4.SourceSheetAnswersCoverage

/-! The historical worksheet answers of the extracted solver, relative to
the Aeneas models. Read coverage uses the entered program and the settled
scope trace. Lookup uses the scopes returned by the independently given
sweep. Both inherit the same written tables from the opening. -/

namespace RustM4.Sheet.SourceSheetAnswers

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution Ownership
open Access.Root

open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {o : Opening} {s : scope.Scopes} {i j : graph.Instance} {n : graph.Node}
  {v : Resolution} {f x : Facts} {c z : Changes} {m t : budget.Meter}

/-- Completion is already true at the clear return from the solver loop. -/
theorem source_sheet_summaries : Summaries := fun q => (swept q).2

private theorem quiet (o : Opening) (hit : i ∈ o.s.scopes.order.val) {a}
    (get : graph.Graph.body o.s.program i = .ok a) : Bundle o.s.program a.opens [] := by
  rw [o.start.fields.table] at get ⊢
  have node := (Admit.body_iff ..).mp get
  rw [o.order.1.order] at hit
  rcases List.mem_cons.mp hit with rfl|hit
  · cases Option.some.inj (node.symm.trans (way o).body)
    exact (way o).opens
  cases h : o.c with
  | none => simp [h] at hit
  | some d =>
    simp [h] at hit
    subst i
    obtain ⟨_,data⟩ := clause h
    cases Option.some.inj (node.symm.trans data.body)
    exact data.proc.opens

private theorem failed (run : Changes.settle c m = .ok (false,t)) (clear : t.failure = none) :
    False := by
  rw [Changes.settle] at run
  obtain ⟨⟨b,_⟩,read,run⟩ := returned run
  cases b
  · cases Result.ok_injective run
    rw [budget.Meter.read] at read
    obtain ⟨_,_,read⟩ := returned read
    obtain ⟨_,_,read⟩ := returned read
    obtain ⟨bad,rfl⟩ := Prod.mk.inj (Result.ok_injective read)
    simp [clear] at bad
  obtain ⟨_,_,run⟩ := returned run
  exact allocated run clear

private theorem owner (where_ : AtLevel o i n)
    {l} (get : o.s.scopes.levels.val[j.val]? = some l) (mem : n ∈ l.occurrences.val) :
    i = j := by
  obtain ⟨_,hit,occ⟩ := where_
  obtain ⟨_,a,b,_⟩ := site hit occ
  obtain ⟨_,d,e,_⟩ := site get mem
  cases Option.some.inj (Option.some.inj (a.symm.trans d))
  exact b.symm.trans e

private theorem visits (same : Same o s) (at_ : AtLevel o i n)
    (want : Wants o.s.program s i n v)
    (old : j ≠ i → Points f n v)
    (run : queries.Facts.project f o.s.program s j c = .ok (x,z)) : Points x n v := by
  have levels : s.levels = o.s.scopes.levels := by rw [same.shape]
  apply project run
  · intro l get hit
    rw [levels] at get
    cases owner at_ get hit
    exact want
  intro l get miss
  rw [levels] at get
  apply old
  rintro rfl
  obtain ⟨_,read,hit⟩ := at_
  cases Option.some.inj (read.symm.trans get)
  exact miss hit

-- A reference already selected, or still to come in the suffix.
-- Empty opens leave it untouched, and a failed charge cannot end clear.
private theorem scan (same : Same o s) (at_ : AtLevel o i n)
    (want : Wants o.s.program s i n v)
    {it xs} (rest : Rest it xs) (listed : ∀ j ∈ xs, j ∈ o.s.scopes.order.val)
    (old : i ∉ xs → Points f n v)
    (run : project_final_loop0 it o.s.program s.levels s.order s.earlier s.start s.regions
      s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f m =
      .ok (x,t)) (clear : t.failure = none) : Points x n v := by
  induction xs generalizing it f m with
  | nil =>
    rw [project_final_loop0,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact old (by simp)
  | cons j xs ih =>
    obtain ⟨next,step,later⟩ := RustM2.more rest
    rw [project_final_loop0,step,bind_ok] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨b,_⟩,pay,run⟩ := returned run
    cases b
    · cases Result.ok_injective run
      cases (spent pay).mpr clear
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨y,d⟩,proj,run⟩ := returned run
    obtain ⟨a,body,run⟩ := returned run
    obtain ⟨w,read,nil⟩ := quiet o (listed j List.mem_cons_self) body
    have bundle : graph.Graph.bundle_items o.s.program a.opens = .ok (alloc.vec.Vec.deref w) := by
      simp [graph.Graph.bundle_items,fetch,read]
    rw [bundle,bind_ok] at run
    obtain ⟨_,start,run⟩ := returned run
    cases Result.ok_injective start
    obtain ⟨⟨_,_⟩,targets,run⟩ := returned run
    have empty : Rest ⟨alloc.vec.Vec.deref w,0⟩ [] :=
      by simpa [nil] using rest_start (alloc.vec.Vec.deref w)
    rw [project_final_loop0_loop0,exhausted empty,bind_ok] at targets
    cases Result.ok_injective targets
    obtain ⟨⟨ok,_⟩,apply_,run⟩ := returned run
    cases ok
    · cases Result.ok_injective run
      exact (failed apply_ clear).elim
    refine ih later (fun k h => listed k (List.mem_cons_of_mem _ h)) ?_ run
    intro miss
    apply visits same at_ want _ proj
    exact fun ne => old (by simp [Ne.symm ne,miss])

private theorem projected (q : Swept o) (same : Same o q.s) (at_ : AtLevel o i n)
    (hit : i ∈ o.s.scopes.order.val) (want : Wants o.s.program q.s i n v)
    (run : project_final o.s.program q.s q.f q.b = .ok (x,t)) (clear : t.failure = none) :
    Points x n v := by
  unfold project_final at run
  obtain ⟨_,start,run⟩ := returned run
  cases Result.ok_injective start
  have rest : Rest ⟨alloc.vec.Vec.deref q.s.order,0⟩ o.s.scopes.order.val :=
    by simpa [q.order.1,o.order.1.order] using rest_start (alloc.vec.Vec.deref q.s.order)
  exact scan same at_ want rest (fun _ h => h) (fun miss => (miss hit).elim) run clear

/-- Final projection records every direct callee and the formal, if read.
The supplied settlement gives the occurrence coverage and capture entry. -/
theorem source_sheet_projection : Projection := by
  intro o a q _ enough x run
  have same := (swept q).1
  constructor
  · intro d h i e n r get form read
    have at_ := callAt a h get form read
    obtain ⟨l,hit,mem⟩ := at_
    exact projected q same ⟨l,hit,mem⟩ (by simp [o.order.1.order])
      (direct same h hit mem read) run enough.clear
  rintro d h k read ⟨b,entry⟩
  rw [a.order.2.2.1] at entry
  obtain ⟨l,hit,mem⟩ := itemAt a h read
  obtain ⟨r,get,_,no⟩ := site hit mem
  refine projected q same ⟨l,hit,mem⟩ (by simp [o.order.1.order,h]) ?_ run enough.clear
  exact ⟨k,r,by rw [o.start.fields.table]; exact read,by rw [same.shape]; exact get,no,
    .formal (formalLookup h same entry)⟩

end RustM4.Sheet.SourceSheetAnswers
