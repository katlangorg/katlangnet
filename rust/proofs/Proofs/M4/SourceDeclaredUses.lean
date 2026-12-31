import Proofs.M4.SourceWrittenImage
import Proofs.M4.BundleBodies

/-! A written scope requests the bodies of its own declarations. The
parser names each of those bodies once, and raw records without a
repeated head read each scope at most once, so no body is requested
twice. Positions tell two scopes apart even when their contents agree.
Requests of expressions are left out, and no listed scope has to be
reachable. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel ParserRoom SourceImage.Discovery SourceBranches.Expansion

namespace SourceDeclaredUses

open SourceBranches

variable {tree : raw.Tree}

/-- A group requests the body of each clause. Any other declaration
requests the one body it names. -/
private theorem addressed (q : raw.Declaration) :
    (SourceDeclaredJobs.destinations tree q).map (·.val) = Bundles.destinations tree q := by
  cases q with
  | Property | Assignment => rfl
  | Clauses i =>
    cases get : tree.groups.val[i.val]? <;>
      simp [SourceDeclaredJobs.destinations,Bundles.destinations,Registry.posted,Registry.bodies,
        Registry.arms,Blocks.prop,Shells.cell,get]

/-- The rows of a scope hold expressions, so they add no body. -/
private theorem requested {f : Job → Option Nat} (body : ∀ i, f (.body i) = some i.val)
    (row : ∀ n, f (.row n) = none) (s : raw.Scope) :
    (source_rows tree s ++ declared tree s.declarations.val).filterMap f =
      Bundles.addresses tree s := by
  have rows (b : raw.Bundle) : (SourceFormJobs.rows tree b).filterMap f = [] := by
    simp [SourceFormJobs.rows,List.filterMap_map,row]
  have scopes (is : List raw.Body) : (is.map Job.body).filterMap f = is.map (·.val) := by
    simp [List.filterMap_map,body]
  have front : (source_rows tree s).filterMap f = [] := by
    refine (List.filterMap_append ..).trans ?_
    rw [rows,rows,List.append_nil]
  rw [List.filterMap_append,front,List.nil_append]
  refine (scopes _).trans ?_
  rw [List.map_flatMap]
  exact congrArg (List.flatMap · _) (funext addressed)

/-- All requests of the list are read at the positions of its scopes.
The two equations describe the reader on each kind of raw record. -/
private theorem positions {g : Record → List Nat} (row : ∀ i js, g ⟨.row i,js,0⟩ = [])
    (scope : ∀ i s, g ⟨.body i,source_rows tree s ++ declared tree s.declarations.val,0⟩ =
      Bundles.addresses tree s) {rs : List Record} (original : ∀ a ∈ rs, Original tree a) :
    ∃ ks : List raw.Body, (ks.map Job.body).Sublist (rs.map Record.head) ∧
      (∀ k ∈ ks, k.val < tree.bodies.val.length) ∧
      rs.flatMap g = (ks.map (·.val)).flatMap fun k =>
        tree.bodies.val[k]?.toList.flatMap (Bundles.addresses tree) := by
  induction rs with
  | nil => exact ⟨[],.slnil,by simp,rfl⟩
  | cons a rs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp original
    obtain ⟨ks,part,low,same⟩ := ih rest
    cases first with
    | row => exact ⟨ks,part.cons _,low,by rw [List.flatMap_cons,row,same,List.nil_append]⟩
    | @scope i s get =>
      have bound := (List.getElem?_eq_some_iff.mp get).choose
      refine ⟨i :: ks,part.cons_cons _,List.forall_mem_cons.mpr ⟨bound,low⟩,?_⟩
      rw [List.flatMap_cons,scope,same,List.map_cons,List.flatMap_cons,get]
      simp

/-- All positions together read the whole table. -/
private theorem whole {α : Type} (f : α → List Nat) (xs : List α) :
    (List.range xs.length).flatMap (fun k => xs[k]?.toList.flatMap f) = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [List.range_succ_eq_map,List.flatMap_map] using ih

/-- Distinct positions read no entry of a table twice. -/
private theorem reads {α : Type} (xs : List α) (f : α → List Nat) {ks : List Nat}
    (once : ks.Nodup) (low : ∀ k ∈ ks, k < xs.length) :
    (ks.flatMap fun k => xs[k]?.toList.flatMap f).Subperm (xs.flatMap f) := by
  obtain ⟨_,perm,part⟩ := once.subperm fun k mem => List.mem_range.mpr (low k mem)
  rw [←whole f xs]
  exact ⟨_,perm.flatMap_right _,part.flatMap _⟩

/-- A requested address is a clause arm, a property body or a holder. -/
private theorem pooled {x : Nat} (mem : x ∈ tree.bodies.val.flatMap (Bundles.addresses tree)) :
    x ∈ Blocks.claimed tree ++ Shells.cells tree := by
  obtain ⟨s,scope,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨q,item,mem⟩ := List.mem_flatMap.mp mem
  simp only [Bundles.destinations,List.mem_append] at mem
  rcases mem with (arm | single) | holder
  · obtain ⟨i,_,inside⟩ := List.mem_flatMap.mp arm
    obtain ⟨g,found,named⟩ := List.mem_flatMap.mp inside
    have group : g ∈ tree.groups.val := List.mem_of_getElem? (by simpa using found)
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g,group,named⟩))
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨s,scope,List.mem_flatMap.mpr ⟨q,item,single⟩⟩))
  exact List.mem_append_right _
    (List.mem_flatMap.mpr ⟨s,scope,List.mem_flatMap.mpr ⟨q,item,holder⟩⟩)

end SourceDeclaredUses

open SourceDeclaredUses

/-- On every returned parse, even one with errors or without a root,
the listed scopes request no body twice. All their requests lie in the
pool of clause arms, property bodies and assignment holders. -/
theorem source_declared_uses {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} (read : parser.parse t cap profile = .ok d) {rs : List Record}
    (original : ∀ a ∈ rs, Original d.tree a) (once : (rs.map Record.head).Nodup) :
    let owners := rs.flatMap fun a => match a.head with
      | .body _ => a.below.filterMap (fun j => match j with
        | .body i => some i.val
        | _ => none)
      | _ => []
    owners.Nodup ∧ owners.Subperm (Blocks.claimed d.tree ++ Shells.cells d.tree) := by
  intro owners
  obtain ⟨ks,part,low,same⟩ : ∃ ks : List raw.Body, _ ∧ _ ∧ owners = _ :=
    positions (fun _ _ => rfl) (fun _ => requested (fun _ => rfl) fun _ => rfl) original
  have within : owners.Subperm (d.tree.bodies.val.flatMap (Bundles.addresses d.tree)) := by
    rw [same]
    exact reads _ _ ((part.nodup once).of_map.map fun _ _ eq => UScalar.eq_of_val_eq eq)
      (by simpa using low)
  have unique : owners.Nodup := List.nodup_iff_count_le_one.mpr fun i =>
    (within.count_le i).trans ((Bundles.consumed read i).trans (by split <;> omega))
  exact ⟨unique,unique.subperm fun _ mem => pooled (within.subset mem)⟩

end RustM4.SourceAdmission
