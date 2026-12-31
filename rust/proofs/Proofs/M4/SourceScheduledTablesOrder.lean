import Proofs.M4.ScopeCensus
import Proofs.M4.MemberSlots
import Proofs.M4.SourceScheduledTablesStore

/-! No body is enrolled twice. Distinct bodies declare distinct slots
of the member table, and every occurrence belongs to one level. The
stored tables themselves therefore pay for all entries of the loop. -/

namespace RustM4.Configured.SourceScheduledTables

open Aeneas.Std katlang_kernel RustM2 Ownership SourceImage

/-- Property slots of one stored body. -/
def slots (g : graph.Graph) (i : graph.Instance) : List graph.Member :=
  match g.bodies.val[i.val]? with
  | none => []
  | some a => a.properties.val

/-- Expressions enrolled directly in one body. -/
def visits (s : scope.Scopes) (i : Nat) : Nat :=
  match s.levels.val[i]? with
  | none => 0
  | some l => occurrences l

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {o n k : Nat}

theorem slots_fit (owned : PropertyOwners.Listed g) (single : PropertyOwners.Distinct g)
    {xs : List graph.Instance} (once : xs.Nodup) :
    (xs.flatMap (slots g)).length ≤ g.members.val.length := by
  have valid : ∀ i, ∀ m ∈ slots g i, ∃ p, g.members.val[m.val]? = some p ∧ p.owner = i := by
    intro i m hit
    unfold slots at hit
    split at hit
    · cases hit
    exact owned.2 i _ ‹_› m hit
  have unique : (xs.flatMap (slots g)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => ?_,once.imp fun {i j} other m one two => ?_⟩
    · unfold slots
      split
      · exact List.nodup_nil
      exact single i _ ‹_›
    obtain ⟨p,read,rfl⟩ := valid i m one
    obtain ⟨q,again,rfl⟩ := valid j m two
    cases Option.some.inj (read.symm.trans again)
    exact other rfl
  have inside : (xs.flatMap (slots g)).map (fun m => m.val) ⊆
      List.range g.members.val.length := by
    intro x hit
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp hit
    obtain ⟨i,_,own⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,read,_⟩ := valid i m own
    exact List.mem_range.mpr (List.getElem?_eq_some_iff.mp read).choose
  have positions := unique.map (f := fun m : graph.Member => m.val)
    fun _ _ eq => UScalar.eq_of_val_eq eq
  simpa using positions.length_le_of_subset inside

theorem visits_fit {xs : List graph.Instance} (once : xs.Nodup)
    (inside : ∀ i ∈ xs, i.val < s.levels.val.length) :
    (xs.map fun i => visits s i.val).sum ≤ total occurrences s.levels.val := by
  have positions := once.map (f := fun i : graph.Instance => i.val)
    fun _ _ eq => UScalar.eq_of_val_eq eq
  obtain ⟨ys,perm,part⟩ : (xs.map fun i => i.val).Subperm (List.range s.levels.val.length) := by
    refine positions.subperm fun {x} hit => ?_
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
    exact List.mem_range.mpr (inside i mem)
  have all : (List.range s.levels.val.length).map (visits s) = s.levels.val.map occurrences := by
    apply List.ext_getElem
    · simp
    intro i low _
    have bound : i < s.levels.val.length := by simpa using low
    simp [visits,List.getElem?_eq_getElem bound]
  have shorter {ps qs : List Nat} (h : ps.Sublist qs) : ps.sum ≤ qs.sum := by
    induction h with
    | slnil => exact le_rfl
    | cons | cons_cons => simp only [List.sum_cons] at *; omega
  have moved : (xs.map fun i => visits s i.val) = (xs.map fun i => i.val).map (visits s) := by simp
  rw [total,←all,moved,←(perm.map (visits s)).sum_eq]
  exact shorter (part.map _)

/-- Every enrolled body is counted, then published. No summary is
drawn twice when the table was empty before this extension. -/
theorem rounds (look : Lookups g s) (levels : s.levels.val.length = g.bodies.val.length)
    (members : ∀ a ∈ g.bodies.val, ∀ m ∈ a.properties.val, m.val < g.members.val.length)
    (reads : ∀ l ∈ s.levels.val, ∀ x ∈ l.occurrences.val, x.val < g.nodes.val.length)
    {xs : List graph.Instance} {it : Iter graph.Instance} (pending : Rest it xs)
    (inside : ∀ i ∈ xs, i.val < g.bodies.val.length) (h : Stored g f o n k)
    (one : o + (xs.flatMap (slots g)).length ≤ Usize.max)
    (two : n + (xs.flatMap (slots g)).length ≤ Usize.max)
    (three : k + (xs.map fun i => visits s i.val).sum ≤ Usize.max) :
    Halts («structure».Facts.extend_loop2 it f g.levels g.next_identity g.names g.nodes g.rows
      g.links g.patterns g.bodies g.members s.levels s.order s.earlier s.start s.regions s.unused
      s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads 0#usize) := by
  induction xs generalizing it f o n k with
  | nil =>
    rw [«structure».Facts.extend_loop2,exhausted pending,bind_ok]
    exact .value f
  | cons i xs ih =>
    obtain ⟨next,get,left⟩ := RustM2.more pending
    have low := inside i List.mem_cons_self
    have read := List.getElem?_eq_getElem low
    have here := List.getElem?_eq_getElem (levels ▸ low : i.val < s.levels.val.length)
    have width : slots g i = (g.bodies.val[i.val]).properties.val := by simp [slots,read]
    have cost : visits s i.val = (s.levels.val[i.val]).occurrences.val.length := by
      simp [visits,here,occurrences]
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,width,cost]
      at one two three
    have own := members _ (List.getElem_mem low)
    obtain ⟨v,counts,ok⟩ := counted look read own here (reads _ (List.getElem_mem _)) h
      (by omega) (by omega)
    obtain ⟨w,offers,done⟩ := published look read own ok (by omega)
    have first : ¬ i < 0#usize := by
      change ¬ i.val < 0
      omega
    rw [«structure».Facts.extend_loop2,get,bind_ok]
    simp only [uncurry_apply_pair,ite_eq_right first,bind_ok]
    refine .after counts (.after offers ?_)
    exact ih left (fun j hit => inside j (List.mem_cons_of_mem _ hit)) done
      (by omega) (by omega) (by omega)

end RustM4.Configured.SourceScheduledTables
