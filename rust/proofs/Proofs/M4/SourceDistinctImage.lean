import Proofs.M4.SourceWrittenImage

/-! Combine disjoint batches in source occurrence order. The
declaration loop allocated its helper records in scope order, so
concatenation in this proof need not preserve physical order. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery Lowering

def moreAt (jobs : Nat → List Record) : Job → List Job
  | .body b => (jobs b.val).map Record.head
  | .row _ | .rest .. => []

variable {jobs : Nat → List Record} {g h : graph.Graph} {r : lower.Region}
  {rs : List Record} {tree : raw.Tree}

theorem distinct_more
    (extra : ∀ i, NewJobs g h ((jobs i).map Record.head))
    (apart : ∀ i j, i ≠ j → ((jobs i).map Record.head).Disjoint ((jobs j).map Record.head))
    {xs : List Job} (once : xs.Nodup) :
    (xs.flatMap (moreAt jobs)).Nodup ∧ ∀ j ∈ xs.flatMap (moreAt jobs), Since g j := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨avoid,tail⟩ := List.nodup_cons.mp once
    obtain ⟨one,rest⟩ := ih tail
    cases x with
    | row | rest => simpa [moreAt] using And.intro one rest
    | body b =>
      rw [List.flatMap_cons,moreAt]
      refine ⟨List.nodup_append.mpr ⟨(extra _).1,one,?_⟩,?_⟩
      · intro j hit k mem eq
        obtain ⟨y,pos,hereAt⟩ := List.mem_flatMap.mp mem
        cases y with
        | row | rest => simp [moreAt] at hereAt
        | body c =>
          have different : b.val ≠ c.val := by
            intro same
            have eq : b = c := UScalar.eq_of_val_eq same
            subst c
            exact avoid pos
          exact apart _ _ different hit (eq.symm ▸ hereAt)
      intro j hit
      exact (List.mem_append.mp hit).elim (fun old => ((extra _).2 _ old).1) (rest _)

theorem images (each : ∀ a ∈ rs, ∃ rows, Image r h [a] rows (moreAt jobs a.head)) :
    ∃ rows, Image r h rs rows ((rs.map Record.head).flatMap (moreAt jobs)) := by
  induction rs with
  | nil => exact ⟨[],by constructor <;> simp⟩
  | cons x xs ih =>
    obtain ⟨first,one⟩ := each x List.mem_cons_self
    obtain ⟨last,rest⟩ := ih (fun a hit => each a (List.mem_cons_of_mem _ hit))
    exact ⟨_,one.append rest⟩

theorem separate_more (bodies : g.bodies.val.length = r.bodies.val + tree.bodies.val.length)
    (nodes : g.nodes.val.length = r.nodes.val + tree.nodes.val.length)
    (items : ∀ a ∈ rs, Original tree a)
    {extra : List Job} (after : ∀ j ∈ extra, Since g j) :
    ((rs.map Record.head).map (atBase r)).Disjoint (extra.map here) := by
  intro i hit mem
  obtain ⟨x,occ,rfl⟩ := List.mem_map.mp hit
  obtain ⟨a,pos,rfl⟩ := List.mem_map.mp occ
  obtain ⟨y,slot,eq⟩ := List.mem_map.mp mem
  have high := after _ slot
  cases items _ pos with
  | row get | scope get =>
    have low := (List.getElem?_eq_some_iff.mp get).choose
    cases y <;> simp [atBase,here,shift,Since] at eq high
    omega

end RustM4.SourceAdmission.SourceBranches.Expansion
