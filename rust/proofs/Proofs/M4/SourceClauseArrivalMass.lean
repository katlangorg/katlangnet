import Proofs.M4.SourceClauseArrivalNewRows
import Proofs.M4.SourceClauseArrivalCharges
import Proofs.M4.SourceClauseArrivalSuffix

/-! Bound the extra indexing work by local quantities in the parsed
document. Pattern lists, bodies and rows in the old graph stay paid. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceEntering SourceImage
open SourceAdmission SourceAdmission.SourceBranches RowStorage Absent

variable {g h : graph.Graph} {xs : List graph.Algorithm}

def widthSum (g : graph.Graph) := (g.rows.val.map (·.val.length)).sum
def mass (g : graph.Graph) := g.nodes.val.length + total (bodyCost g) g.bodies.val

private def imported (g : graph.Graph) (tree : raw.Tree) :=
  (ParserRoom.Bundles.owned tree).map (g.rows.val.length + ·)

open ParserRoom

private theorem portion_width {tree : raw.Tree} {v : graph.Graph}
    (pay : Portion g h xs) (stay : v.rows.val <+: h.rows.val)
    (source : ∀ i ∈ Bundles.owned tree, lengthAt h (g.rows.val.length + i) = Meter.width tree i)
    (new : ∀ i, 0 < i → Bill.stock v.rows.val.length i + (xs.flatMap Bill.pair).count i ≤
      Bill.stock h.rows.val.length i + (imported g tree).count i) :
    widthSum v + total (lengthAt h) (xs.flatMap (owned h)) ≤
      widthSum h + Buffers.retained tree := by
  let front := imported g tree
  let back := interval v.rows.val.length h.rows.val.length
  have avail := pay.owned
  have once : (xs.flatMap (owned h)).Nodup := by
    obtain ⟨_,perm,sub⟩ := avail
    exact perm.nodup_iff.mp ((List.nodup_range.drop).sublist sub)
  have part : (xs.flatMap (owned h)).Subperm (front ++ back) := by
    apply once.subperm
    intro i mem
    have low := (in_interval.mp (avail.subset mem)).2
    by_cases earlier : v.rows.val.length ≤ i
    · exact List.mem_append_right _ (in_interval.mpr ⟨earlier,low⟩)
    apply List.mem_append_left
    have pos : 0 < i := by
      by_contra no
      have empty := pay.blank
      have zero : i = 0 := by omega
      obtain ⟨x,_,part⟩ := List.mem_flatMap.mp mem
      have nz : ∀ r, i ∉ used h r := by
        intro r
        unfold used
        split
        · simp
        next miss =>
          intro hit
          have eq := (List.mem_singleton.mp hit).symm.trans zero
          apply miss
          unfold Bill.Blank at empty
          simp [rowWidth,eq,empty]
      rcases List.mem_append.mp part with one|two
      · exact nz _ one
      exact nz _ two
    have step := new i pos
    have raw := (prior% BillSeparate Configured.Absent.Bill.raw_count) h xs i
    have := List.count_pos_iff.mpr mem
    apply List.count_pos_iff.mp
    unfold front
    simp only [Bill.stock,low,show i < v.rows.val.length by omega,ite_true] at step
    omega
  have cost : total (lengthAt h) (xs.flatMap (owned h)) ≤ total (lengthAt h) (front ++ back) :=
    subcost part (lengthAt h)
  rw [(prior% ScopeRowBill Ownership.RowStorage.join)] at cost
  have equal : total (lengthAt h) front = Buffers.retained tree := by
    simp only [front,imported,total,List.map_map,Buffers.retained,Meter.reserve]
    exact congrArg List.sum (List.map_congr_left source)
  have tail : total (lengthAt h) back ≤ total (fun v => v.val.length)
      (h.rows.val.drop v.rows.val.length) :=
    part_sum _ _ (List.Subperm.refl _)
  obtain ⟨suffix,eq⟩ := stay
  rw [←eq,List.drop_left] at tail
  have sum : widthSum h = widthSum v + total (fun v => v.val.length) suffix := by
    simp only [widthSum,←eq,List.map_append,List.sum_append,total]
  omega

private theorem portion_cost (pay : Portion g h xs) (eq : g.bodies.val ++ xs = h.bodies.val)
    (stay : Preserved g h) (edges : Edges g) (old : Distributed g) (new : Distributed h)
    {v : graph.Graph} {k} (width : widthSum v + total (lengthAt h) (xs.flatMap (owned h)) ≤
      widthSum h + k) :
    mass h + 2 * widthSum v + g.members.val.length + g.bodies.val.length + g.nodes.val.length ≤
      mass g + 2 * widthSum h + h.members.val.length + h.bodies.val.length + h.nodes.val.length + 2*k := by
  have held := pay.held eq
  have prop : total propertyCount xs + g.members.val.length = h.members.val.length := by
    unfold Distributed at old new
    rw [←eq,(prior% ScopeRowBill Ownership.RowStorage.join)] at new
    omega
  have arms := pay.arms.length_le
  rw [interval,List.length_drop,List.length_range] at arms
  have len := congrArg List.length eq
  rw [List.length_append] at len
  have bill : total (bodyCost h) h.bodies.val =
      total (bodyCost g) g.bodies.val + total (bodyCost h) xs := by
    rw [←eq,(prior% ScopeRowBill Ownership.RowStorage.join),old_cost edges stay]
  unfold mass
  rw [bill,RowStorage.bill h xs]
  omega

open Lowering RustM2 in
theorem append_mass {t cap profile d unit} (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0)
    (access : GraphAccess g) (stored : SourceEntering.Stored g)
    (distinct : PropertyOwners.Distinct h) (before : Distributed g) (after : Distributed h)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h))
    (stay : Preserved g h) : mass h ≤ mass g + 380 * t.val.length + 301 := by
  obtain ⟨xs,eq,pay⟩ := charged read access stored distinct index fit call stay
  obtain ⟨v,_,data,_,_,_,len,_,same,bs,unused,keep,sizes,pass⟩ :=
    initial_keep index fit.tables fit.slots
  rw [pass] at call
  obtain ⟨_,decls,done⟩ := returned call
  rw [(Prod.mk.inj (Result.ok_injective done)).2] at decls
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have added := Declarations.owners rest (by simp [enumerated]) decls
  have step : Bill.Claims v h ((d.tree.bodies.val.flatMap (Bundles.addresses d.tree)).map
      (g.bodies.val.length + ·)) := source_append_claims read fit.slots.addresses decls
  obtain ⟨pairs,_⟩ := LoadedRows.tables len bs unused keep
  have width := portion_width (tree := d.tree) pay added.rows (by
    intro i mem
    have fit := LoadedRows.row_cost (g := g) read (g.rows.val.length + i)
    have pos := List.count_pos_iff.mpr (List.mem_map_of_mem (f := (g.rows.val.length + ·)) mem)
    have low : i < d.tree.bundles.val.length := by
      unfold Bill.stock Bill.cost at fit
      split_ifs at fit <;> omega
    obtain ⟨y,get,paired⟩ := data.rows i _ (List.getElem?_eq_getElem low)
    have hit := Clauses.CopyWalk.at_old added.rows get
    change h.rows.val[g.rows.val.length + i]? = some y at hit
    simp only [lengthAt,hit,Option.map_some,Option.getD_some,Meter.width,
      List.getElem?_eq_getElem low]
    exact paired.length_eq.symm) (by
      intro i pos
      have paid := step.bundles i pos
      simp only [Bill.rows,pairs,List.count_append,Bill.free,←eq,List.flatMap_append]
        at paid
      unfold imported
      omega)
  have charge := portion_cost pay eq stay access.edges before after width
  have paid := added.paid
  unfold Declarations.storage at paid
  rw [len,sizes.nodes,same] at paid
  have alloc := Meter.covers read
  have rate := Buffers.measure read clean
  unfold Meter.footprint at rate
  unfold Lowering.allocationCount at alloc
  unfold widthSum at charge
  omega

end RustM4.Configured.SourceClauseArrival
