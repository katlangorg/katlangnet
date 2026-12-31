import Proofs.M4.SourceCollectionRecord
import Proofs.M4.SourceMemberIndex
import Proofs.M4.SourceScanBound
import Proofs.M4.RegionScreen

/-! Existence of the validator's region table on source graphs. Only
the parts on the selected tour need height bounds. The table still
reads the original arcs when a child is skipped. -/

namespace RustM4.Configured.Schedule.Collection

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph Ownership HostRules HostRules.Regions
open Completion SourceAdmission Host.Storage

variable {g : graph.Graph} {s : admission.order.Order} {d : Diagram} {r : Network}
    {i : graph.Node}

private theorem readable (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (nodes : r.nodes = d.nodes)
    (edges : ∀ q ∈ r.nodes, Children g true q (r.children q) ∧ (r.children q).Perm (d.edges q))
    {p : Part} (hit : Reached (selected g r) (.Expr i) p) : Readable g d p := by
  have full (q : Part) (mem : q ∈ d.nodes) (ok : Structural.Below d q 300) : Readable g d q := by
    obtain ⟨read,perm⟩ := edges q (by rwa [nodes])
    exact ⟨mem,ok,_,read,perm.length_eq.le.trans (layout.bounded q mem)⟩
  induction hit with
  | here => exact full _ start depth
  | @next q _ _ step ih =>
    obtain ⟨e,edge,rfl⟩ := List.mem_map.mp step
    have mem : q ∈ r.nodes := by rw [nodes]; exact ih.1
    have prior := (edges q mem).2.mem_iff.mp (List.mem_filter.mp edge).1
    exact full _ (layout.closed q ih.1 e prior) ((ih.2.1.drop prior).2.raise (Nat.sub_le ..))

theorem regions (parents : g.levels.val = []) (tables : Addressed g g.bodies.val.length)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ q ∈ r.nodes, Children g true q (r.children q) ∧ (r.children q).Perm (d.edges q))
    (scan : admission.order.declarations g (.Expr i) = .ok s)
    (seq : Admit.Walk.Sequence g (selected g r) (.Expr i) s)
    (room : 2 * cells g + 2 ≤ Usize.max) {m : Meter} (account : Account g m) :
    ∃ t w, admission.regions.Regions.new g s m = .ok (t,w) ∧ Advances m w := by
  have members := (source_member_rows parents tables scan).1
  have bound := scan_bound active seq
  obtain ⟨_,tour,_⟩ := seq.visit
  have all (p) (hp : p ∈ s.after.val) : Readable g d p :=
    readable layout start depth nodes edges ((tour.exact p).mp ((seq.same _ tour).mem_iff.mpr hp))
  obtain ⟨links,index,tracked⟩ := alias_names g
  obtain ⟨ix,make,ok,len,absent⟩ := Ownership.empty Usize
  obtain ⟨v,push,eq⟩ := RustM2.push (alloc.vec.Vec.new (alloc.vec.Vec graph.Name))
    (alloc.vec.Vec.new _) (by simp;have := RustM2.room;omega)
  have init : Places ⟨v,ix,alloc.vec.Vec.new _⟩ := by
    refine ⟨ok,by simp [eq],?_⟩
    intro x y k hit
    cases (absent x y k).mpr hit
  have rest : Rest ⟨alloc.vec.Vec.deref s.after,0⟩ s.after.val := by simp [Rest]
  obtain ⟨w,z,loop⟩ := rows layout members tracked.ok rest all init account
    (by simp [eq]; omega) (by simp [len])
  have run : ∃ t, admission.regions.Regions.new g s m = .ok (t,w) := by
    simp only [admission.regions.Regions.new,make,push,index,core.slice.Slice.iter,
      bind_ok,loop,uncurry_apply_pair]
    cases many : decide (1 < z.lists.val.length)
    · exact ⟨z,by simp [admission.regions.Regions.has_dependencies,UScalar.lt_equiv,many]⟩
    obtain ⟨bits,compute,_⟩ := screen_flags g z
    exact ⟨{z with absent := bits},by
      simp [admission.regions.Regions.has_dependencies,UScalar.lt_equiv,many,compute]⟩
  obtain ⟨t,call⟩ := run
  exact ⟨t,w,call,SourceMeter.region_scan_charge call⟩

end RustM4.Configured.Schedule.Collection
