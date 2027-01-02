import Proofs.M4.SourceClauseArrivalLocalCopy
import Proofs.M4.SourceClauseArrivalTags
import Proofs.M4.SourceScheduledReportsBudget

/-! The saved open and output rows determine the new charge, even if
the live rows of that same body have changed. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Clauses Clauses.CopyWalk SourceEntering
open SourceImage SourceImage.Discovery materialization.copy

open Ownership SourceAdmission.SourceBranches.Expansion

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g a h : graph.Graph} {root : graph.Instance}
  {text : Slice materialization.Original} {b : Budget a text}
  {c : Copies} {limit : Nat} {left : List graph.Instance}

theorem initial_total {l : Loaded} (source : Schedule.Input l) :
    total (bodyCost l.program) l.program.bodies.val ≤ 301989888 := by
  have actions := ParserJobs.source_parser_actions
  have apart := SourceScheduledReports.separated actions source
  obtain ⟨placed,short,nodes,links⟩ := Schedule.initial_counts actions source
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩ := source
  have arm : (l.program.bodies.val.flatMap RowStorage.branches).Subperm
      (List.range l.program.bodies.val.length) := by
    apply apart.arms.subperm
    intro i hit
    obtain ⟨a,mem,here⟩ := List.mem_flatMap.mp hit
    obtain ⟨b,seen,rfl⟩ := List.mem_map.mp here
    exact List.mem_range.mpr ((edges.entries a mem).2.2.2.2.2 b seen).1
  have few := arm.length_le
  rw [List.length_range] at few
  have left := RowStorage.paid l.program apart.rows
  have right := RowStorage.paid l.program apart.assignments
  unfold HostRules.nodeUnits at nodes
  unfold HostRules.linkUnits at links
  rw [RowStorage.bill,show total propertyCount l.program.bodies.val =
    l.program.members.val.length from placed]
  omega

private theorem pair_cost {α : Type} {xs ys : List α} {R : α → α → Prop}
    (f k : α → Nat) (pairs : List.Forall₂ R xs ys)
    (each : ∀ x ∈ xs, ∀ y, R x y → f x = k y) :
    total f xs = total k ys := by
  induction pairs with
  | nil => rfl
  | cons hit _ ih =>
    simp only [total,List.map_cons,List.sum_cons]
    exact congrArg₂ (· + ·) (each _ List.mem_cons_self _ hit)
      (ih fun _ mem => each _ (List.mem_cons_of_mem _ mem))

theorem old_cost (edges : Edges g) (stay : Preserved g h) :
    total (bodyCost h) g.bodies.val = total (bodyCost g) g.bodies.val := by
  have width : ∀ r : graph.Rows, r.val < g.rows.val.length → rowWidth h r = rowWidth g r := by
    intro r low
    have read := List.getElem?_eq_getElem low
    simp only [rowWidth,read,stay.2.2.2.2.1 _ _ read]
  apply congrArg List.sum
  refine List.map_congr_left fun x mem => ?_
  have valid := edges.entries x mem
  unfold bodyCost rowCount
  rw [width _ valid.1,width _ valid.2.1]
  have equal : total (fromHolder h) x.properties.val = total (fromHolder g) x.properties.val := by
    apply congrArg List.sum
    refine List.map_congr_left fun m hit => ?_
    have member := edges.properties x mem m hit
    have property := List.getElem?_eq_getElem member
    have target := edges.members _ (List.getElem_mem member)
    have entry := List.getElem?_eq_getElem target
    simp only [fromHolder,stay.2.1 _ _ property,property,stay.2.2.1 _ _ entry,entry,
      width _ (edges.entries _ (List.getElem_mem target)).2.1]
  rw [equal]

private theorem resized {r s} (tables : Tables g a) (low : r.val < g.rows.val.length)
    (pair : RowCopy a h c r s) : rowWidth g r = rowWidth h s := by
  obtain ⟨_,_,src,dst,same⟩ := pair
  have read := List.getElem?_eq_getElem low
  cases Option.some.inj (src.symm.trans (at_old tables.rows read))
  simpa only [rowWidth,read,dst,Option.map_some,Option.getD_some] using same.length_eq

theorem copy_cost (tags : ∀ i j, Housed c i j → ∀ x y, h.bodies.val[i.val]? = some x →
    h.bodies.val[j.val]? = some y → beforeAssignment x = beforeAssignment y)
    (done : Copying b h c [] limit left)
    (lists : BodyLists g a) (tables : Tables g a) (saved : Headers g text)
    (tree : Grove g root) (safe : Absent.Readable g) (edges : Edges g)
    (paid : ∀ i j, Housed c i j → Needed g root (.body i) ∧ NestedLocal g root i)
    (counts : ∃ ids, ids.Nodup ∧ (∀ i ∈ ids, ∃ j, Housed c i j) ∧ Sums a h c ids) :
    total (bodyCost h) h.bodies.val ≤ total (bodyCost h) a.bodies.val +
      total (bodyCost g) g.bodies.val := by
  have located : ∀ i j, Housed c i j → i.val < g.bodies.val.length :=
    fun i j hit => (tree.stored safe).1 i (paid i j hit).1
  have source : ∀ i j, Housed c i j → ∀ x, g.bodies.val[i.val]? = some x →
      ∃ y, h.bodies.val[j.val]? = some y ∧
        beforeAssignment x = beforeAssignment y ∧ rowWidth g x.output = rowWidth h y.output := by
    intro i j hit x read
    rcases done.homes _ _ hit with ⟨wait,_⟩ | ⟨_,z,o,y,full⟩
    · simp [waiting] at wait
    cases Option.some.inj (full.saved.symm.trans (saved i x read))
    have same := congrArg (·[i.val]?) lists.fields
    simp only [List.getElem?_map,read,full.source,Option.map_some,Option.some.injEq] at same
    have tag : z.assignment = x.assignment := (congrArg (·.assignment) same :)
    have match_ := tags _ _ hit _ _ (at_old done.state.kept.bodies full.source) full.place
    refine ⟨_,full.place,?_,resized tables (edges.entries x (List.mem_of_getElem? read)).2.1 full.output⟩
    simpa only [beforeAssignment,tag] using match_
  obtain ⟨ids,once,mapped,sums⟩ := counts
  have sub := (prior% SourceEnteringCatalog Configured.SourceEntering.part_sum)
    g.bodies.val (bodyCost g) once (fun i mem =>
      located i _ (mapped i mem).choose_spec)
  refine le_trans (sums _ _ ?_).le (Nat.add_le_add (le_refl _) sub)
  intro i _ j hit y entry
  rcases done.homes i j hit with ⟨wait,_⟩ | ⟨_,z,o,_,full⟩
  · simp [waiting] at wait
  cases Option.some.inj (full.place.symm.trans entry)
  obtain ⟨x,read⟩ : ∃ x, g.bodies.val[i.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem (located i j hit)⟩
  cases Option.some.inj (full.saved.symm.trans (saved i x read))
  have fields := congrArg (·[i.val]?) lists.fields
  simp only [List.getElem?_map,read,full.source,Option.map_some,Option.some.injEq] at fields
  have props : z.properties = x.properties := (congrArg (·.properties) fields :)
  have arms : z.arms = x.arms := (congrArg (·.arms) fields :)
  have links := edges.entries x (List.mem_of_getElem? read)
  have opens := resized tables links.1 full.opens
  have output := resized tables links.2.1 full.output
  have pairs := full.properties
  rw [props] at pairs
  have members : total (fromHolder g) x.properties.val = total (fromHolder h) y.properties.val := by
    apply pair_cost _ _ pairs
    rintro m mem k ⟨p,q,src,dst,_,settle⟩
    rw [lists.members] at src
    have needed := (paid i j hit).2 x read p.body
      (List.mem_append_left _ (List.mem_filterMap.mpr ⟨m,mem,by simp [src]⟩))
    have housed := resolved lists tree safe needed settle
    have place := List.getElem?_eq_getElem (located _ _ housed)
    obtain ⟨v,target,tag,width⟩ := source _ _ housed _ place
    simp only [fromHolder,src,dst,place,target,tag,width]
  have branches := full.arms.length_eq
  rw [arms] at branches
  simp only [read,Option.map_some,Option.getD_some,bodyCost,rowCount,members,opens,output,
    branches,pairs.length_eq]

end RustM4.Configured.SourceClauseArrival
