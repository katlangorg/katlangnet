import Proofs.M4.SourceScheduledReadingsPiles

/-! One state of the crossings. Every path is stored, a receiver has at
most one path for each view, and the paths still to come are counted. -/

namespace RustM4.Configured.SourceScheduledReadings

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open SourceScheduledChecks
open exposure.crossing (Crossings Path Selected)

variable {p g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {map : overlay.Map}
  {x y : Crossings} {P e k : Nat} {i : Usize} {id : graph.Instance} {n : graph.Node} {q : Path}

/-- An expression of the program. -/
def Stored (g : graph.Graph) (n : graph.Node) : Prop := n.val < g.nodes.val.length

/-- A check of a stored member over a stored receiver. -/
def Chosen (g : graph.Graph) (c : Selected) : Prop :=
  c.member.val < g.members.val.length ∧ c.receiver.val < g.nodes.val.length

structure Laid (g : graph.Graph) (q : Path) : Prop where
  steps : ∃ m c, Pile (Stored g) m c q.steps
  here : ∀ i, q.at = some i → i.val < g.bodies.val.length
  checks : ∀ c ∈ q.checks.val, Chosen g c

/-- Paths for at most `P` starts, of which `e` are still to come. -/
structure Calm (g : graph.Graph) (P e : Nat) (x : Crossings) : Prop where
  known : Kept x.known g.bodies.val.length 3
  marks : ∀ i ∈ x.known.entries.val, i.val < x.paths.val.length
  room : x.paths.val.length + owed x.known (fun _ _ => 1) g.bodies.val.length 3 + e ≤ P
  paths : ∀ q ∈ x.paths.val, Laid g q
  pieces : Aligned x.reads.pieces
  owners : x.limit.val = 0 ∨
    (Kept x.owners P g.bodies.val.length ∧ P * g.bodies.val.length < Usize.max)

/-- What no step undoes. -/
structure Onward (x y : Crossings) : Prop where
  limit : y.limit = x.limit
  reads : y.reads = x.reads
  longer : x.paths.val.length ≤ y.paths.val.length
  left : left y.clock ≤ left x.clock

theorem Onward.refl (x : Crossings) : Onward x x := ⟨rfl,rfl,le_rfl,le_rfl⟩

theorem Onward.trans {z : Crossings} (h : Onward x y) (k : Onward y z) : Onward x z :=
  ⟨k.limit.trans h.limit,k.reads.trans h.reads,h.longer.trans k.longer,k.left.trans h.left⟩

/-- Only the clock changes. -/
theorem Calm.clock (h : Calm g P e x) (m : budget.Meter) : Calm g P e {x with clock := m} :=
  ⟨h.known,h.marks,h.room,h.paths,h.pieces,h.owners⟩

theorem ticked {m : budget.Meter} (le : left m ≤ left x.clock) : Onward x {x with clock := m} :=
  ⟨rfl,rfl,le_rfl,le⟩

theorem path_runs (low : i.val < x.paths.val.length) :
    Crossings.path x i ⦃ q => x.paths.val[i.val]? = some q ⦄ := by
  have read := List.getElem?_eq_getElem low
  exact returns (x := x.paths.val[i.val]) (by simp [Crossings.path,fetch,read]) read

/-- One path is replaced. -/
theorem edit_runs (low : i.val < x.paths.val.length) :
    Crossings.edit x i ⦃ q back => x.paths.val[i.val]? = some q ∧
      ∀ r, back r = {x with paths := RustM3.write x.paths i r} ⦄ := by
  have read := List.getElem?_eq_getElem low
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Path)
      x.paths.slice i = .ok (x.paths.val[i.val]?,x.paths.slice.set_opt i) := RustM3.update _ _
  exact returns (x := (_,fun r => {x with paths := RustM3.write x.paths i r}))
    (by simp [Crossings.edit,lift,alloc.vec.Vec.deref_mut,write,read]; rfl) ⟨read,fun _ => rfl⟩

theorem Calm.edit (h : Calm g P e x) (i : Usize) {r : Path} (ok : Laid g r) :
    Calm g P e {x with paths := RustM3.write x.paths i r} := by
  have size : (RustM3.write x.paths i r).val.length = x.paths.val.length := by
    rw [RustM3.write_val,List.length_set]
  refine ⟨h.known,?_,?_,?_,h.pieces,h.owners⟩
  · exact fun j hit => size.symm ▸ h.marks j hit
  · exact size.symm ▸ h.room
  · intro q hit
    have hit : q ∈ x.paths.val.set i.val r := by rw [← RustM3.write_val]; exact hit
    rcases List.mem_or_eq_of_mem_set hit with old | rfl
    · exact h.paths q old
    · exact ok

theorem edited (i : Usize) (r : Path) : Onward x {x with paths := RustM3.write x.paths i r} :=
  ⟨rfl,rfl,by simp [RustM3.write_val],le_rfl⟩

theorem tag_runs (v : exposure.crossing.View) : exposure.crossing.tag v ⦃ i => i.val < 3 ⦄ := by
  cases v <;> exact returns rfl (by decide)

theorem Calm.begun_runs (h : Calm g P e x) (id : graph.Instance) (v : exposure.crossing.View) :
    Crossings.begun x id v ⦃ o => ∀ i, o = some i → i.val < x.paths.val.length ⦄ := by
  unfold Crossings.begun
  go tag_runs v as i _
  go index_runs h.known.aligned id i as o hit
  cases o with
  | none => exact returns rfl (by simp)
  | some i =>
    refine returns rfl fun j eq => ?_
    obtain ⟨_,_,_,_,_,get⟩ := hit j eq
    exact h.marks j (List.mem_of_getElem? get)

theorem Calm.end_runs (h : Calm g P e x) (low : i.val < x.paths.val.length) :
    Crossings.end x i ⦃ o => ∀ i, o = some i → i.val < g.bodies.val.length ⦄ := by
  unfold Crossings.end
  go path_runs low as q read
  split
  · exact returns rfl (h.paths q (List.mem_of_getElem? read)).here
  · exact returns rfl (by simp)

theorem Calm.fixed_runs (h : Calm g P e x) (id : graph.Instance) :
    exposure.clause.Reads.fixed x.reads id ⦃ _ => True ⦄ := by
  unfold exposure.clause.Reads.fixed
  split
  · go index_runs h.pieces id 0#usize as o _
    cases o with
    | none => quick
    | some q =>
      dsimp only
      go get_runs _ _ as r _
      quick
  · quick

end RustM4.Configured.SourceScheduledReadings
