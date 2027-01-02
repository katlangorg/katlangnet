import Proofs.M4.SourceClauseArrivalSites
import Proofs.M4.SourceCopyExtent

/-! Accounting for the member table of a copy. Pair each allocated body
with its unique original. The empty work stack means every paid close
has written precisely its property vector. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Clauses Clauses.CopyWalk materialization.copy SourceEntering
open Ownership (Distributed total propertyCount)

variable {a g : graph.Graph} {text : Slice materialization.Original}
  {c : Copies} {limit : Nat} {left : List graph.Instance}
  {b : Budget a text} {roots : Slice graph.Instance}

def Sums (a g : graph.Graph) (c : Copies) (ids : List graph.Instance) :=
  ∀ (fee : graph.Algorithm → Nat) (pay : graph.Instance → Nat),
    (∀ i ∈ ids, ∀ j, Housed c i j → ∀ y, g.bodies.val[j.val]? = some y → pay i = fee y) →
    total fee g.bodies.val = total fee a.bodies.val + (ids.map pay).sum

private theorem suffix_widths (done : Copying b g c [] limit left) (f : Catalog a text)
    (ids : List graph.Instance) (once : ids.Nodup) (inside : ids ⊆ f.domain)
    (mapped : ∀ i ∈ ids, ∃ j, Housed c i j)
    (size : g.bodies.val.length = a.bodies.val.length + ids.length) :
    (∀ i j, Housed c i j → i ∈ f.domain) ∧ Sums a g c ids := by
  classical
  let addr (i : graph.Instance) := if h : i ∈ ids then (mapped i h).choose else i
  have hit : ∀ i ∈ ids, Housed c i (addr i) := by
    intro i mem
    simp only [addr,dite_eq_left mem]
    exact (mapped i mem).choose_spec
  let offset (i : graph.Instance) := (addr i).val - a.bodies.val.length
  have bounds : ∀ i ∈ ids, a.bodies.val.length ≤ (addr i).val ∧
      (addr i).val < g.bodies.val.length := by
    intro i mem
    obtain ⟨low,_,read,_⟩ := done.state.dest.mapped _ _ (hit i mem)
    exact ⟨low,(List.getElem?_eq_some_iff.mp read).choose⟩
  have unique : (ids.map offset).Nodup := by
    refine once.map_on fun i m j n eq => ?_
    have hi := (bounds i m).1
    have hj := (bounds j n).1
    unfold offset at eq
    have same : addr i = addr j := UScalar.eq_of_val_eq (by omega)
    exact done.single i j (addr j) (same ▸ hit i m) (hit j n)
  have part : ids.map offset ⊆ List.range ids.length := by
    intro k mem
    obtain ⟨i,at_,rfl⟩ := List.mem_map.mp mem
    have := bounds i at_
    exact List.mem_range.mpr (by unfold offset; omega)
  have perm := (unique.subperm part).perm_of_length_le (by simp)
  constructor
  case left =>
    intro i j housed
    obtain ⟨low,_,read,_⟩ := done.state.dest.mapped _ _ housed
    have hi := (List.getElem?_eq_some_iff.mp read).choose
    have off : j.val - a.bodies.val.length ∈ List.range ids.length := List.mem_range.mpr (by omega)
    obtain ⟨k,mem,eq⟩ := List.mem_map.mp (perm.symm.subset off)
    have := (bounds k mem).1
    have same : addr k = j := UScalar.eq_of_val_eq (by unfold offset at eq; omega)
    rw [done.single i k j housed (same ▸ hit k mem)]
    exact inside mem
  intro fee pay each
  obtain ⟨suffix,eq⟩ := done.state.kept.bodies
  have len : suffix.length = ids.length := by
    rw [← eq,List.length_append] at size
    omega
  let cost := fun k : Nat => ((suffix[k]?).map fee).getD 0
  have same : ids.map pay = (ids.map offset).map cost := by
    rw [List.map_map]
    refine List.map_congr_left fun i mem => ?_
    obtain ⟨_,y,place,_⟩ := done.state.dest.mapped _ _ (hit i mem)
    have price := each i mem _ (hit i mem) _ place
    rw [← eq,List.getElem?_append_right (bounds i mem).1] at place
    simp only [Function.comp_apply,cost,offset,place,Option.map_some,Option.getD_some,
      price]
  have range : (List.range ids.length).map cost = suffix.map fee := by
    apply List.ext_getElem
    · simp [len]
    intro i _ low
    rw [List.length_map] at low
    simp [cost,List.getElem?_eq_getElem low]
  rw [← eq,total,List.map_append,List.sum_append,same,(perm.map cost).sum_eq,range]
  rfl

theorem copy_distributed (old : Distributed a) (f : Catalog a text)
    (inside : roots.val ⊆ f.domain) (space : a.bodies.val.length + roots.val.length ≤ Usize.max)
    (room : Room a f.space) (call : Copies.of a text roots = .ok (c,g))
    (done : Copying b g c [] limit left) :
    Distributed g ∧ (∀ i j, Housed c i j → i ∈ f.domain) ∧
      ∃ ids, ids.Nodup ∧ (∀ i ∈ ids, ∃ j, Housed c i j) ∧ Sums a g c ids := by
  obtain ⟨_,_,_,run,path,empty,_⟩ := SourceCopyExtent.source_copy_visits f inside space room
  cases Result.ok_injective (call.symm.trans run)
  obtain ⟨_,xs,ids,stack,once,sub,mapped,_,_,size,members,_⟩ :=
    (prior% SourceCopyExtent Configured.SourceCopyExtent.Prefix.account) path f inside space room
  cases xs with
  | cons =>
    obtain ⟨_,get,_⟩ := Stack.pop stack
    cases Result.ok_injective ((Stack.nil empty).symm.trans get)
  | nil =>
    change g.members.val.length + 0 = a.members.val.length + (ids.map f.properties).sum at members
    obtain ⟨paid,sums⟩ := suffix_widths done f ids once sub mapped size
    have widths := sums propertyCount f.properties (by
      intro i mem j hit y get
      obtain ⟨x,_,_,_,read,_,_,_,_,_,_,price,_⟩ := f.bodies i (sub mem)
      rcases done.homes _ _ hit with ⟨wait,_⟩ | ⟨_,_,_,_,full⟩
      · simp [waiting] at wait
      cases Option.some.inj (read.symm.trans full.source)
      cases Option.some.inj (get.symm.trans full.place)
      exact price.trans full.properties.length_eq)
    refine ⟨?_,paid,ids,once,mapped,sums⟩
    unfold Distributed at old ⊢
    rw [widths,old]
    exact members.symm

end RustM4.Configured.SourceClauseArrival
