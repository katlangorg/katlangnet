import Proofs.M4.SourceExtendedScan
import Proofs.M4.SourceWrittenPaths

/-! Address arithmetic for the discovery count. Count occurrences
in unbounded naturals, keeping expression and algorithm positions
separate. Generated jobs appear once on each side of the balance.
No assumption about the uniqueness of computed values is needed. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery Lowering

inductive Position where
  | body (n : Nat)
  | row (n : Nat)
  | rest (n : Nat) (k : Usize)

def shift (b n : Nat) : Job → Position
  | .body i => .body (b + i.val)
  | .row i => .row (n + i.val)
  | .rest i k => .rest (n + i.val) k

abbrev here := shift 0 0
abbrev atBase (r : lower.Region) := shift r.bodies.val r.nodes.val

theorem distinguish (b n : Nat) (x y : Job) (same : shift b n x = shift b n y) : x = y := by
  cases x <;> cases y <;> simp only [shift] at same <;> try contradiction
  · exact congrArg Job.body (UScalar.eq_of_val_eq (Nat.add_left_cancel (Position.body.inj same)))
  · exact congrArg Job.row (UScalar.eq_of_val_eq (Nat.add_left_cancel (Position.row.inj same)))
  obtain ⟨eq,rfl⟩ := Position.rest.inj same
  rw [UScalar.eq_of_val_eq (Nat.add_left_cancel eq)]

variable {r : lower.Region} {g : graph.Graph} {x y : Job} {xs ys : List Job}

theorem address (pair : SourceFormJobs.placed r x y) : atBase r x = here y := by
  cases x <;> cases y <;> simp [SourceFormJobs.placed,Edge] at pair <;>
    simp [atBase,here,shift,pair]

theorem addresses (pairs : List.Forall₂ (SourceFormJobs.placed r) xs ys) :
    xs.map (atBase r) = ys.map here := by
  induction pairs with
  | nil => rfl
  | cons pair _ ih => rw [List.map_cons,List.map_cons,address pair,ih]

theorem exchange {α : Type} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    ((show (b ++ c).Perm (c ++ b) from List.perm_append_comm).append_right d).append_left a

/-- A raw entry can expand into several physical records. Only
the new addresses may appear on both sides without a raw partner. -/
structure Image (r : lower.Region) (g : graph.Graph) (raw rows : List Record)
    (extra : List Job) : Prop where
  actual : ∀ a ∈ rows, Written g a
  heads : ((rows.map Record.head).map here).Perm
    ((raw.map Record.head).map (atBase r) ++ extra.map here)
  edges : ((rows.flatMap Record.below).map here).Perm
    ((raw.flatMap Record.below).map (atBase r) ++ extra.map here)

variable {raw rows : List Record} {extra : List Job}

theorem Image.append {more physical : List Record} {later : List Job}
    (a : Image r g raw rows extra) (b : Image r g more physical later) :
    Image r g (raw ++ more) (rows ++ physical) (extra ++ later) := by
  constructor
  · intro v mem
    exact (List.mem_append.mp mem).elim (a.actual v) (b.actual v)
  · simp only [List.map_append]
    exact (a.heads.append b.heads).trans (exchange ..)
  simp only [List.flatMap_append,List.map_append]
  exact (a.edges.append b.edges).trans (exchange ..)

theorem Image.single {b : katlang_kernel.raw.Body} {root : graph.Instance}
    (img : Image r g raw rows extra) (start : Edge r.bodies b root)
    (balanced : Balance raw [.body b]) (once : (raw.map Record.head).Nodup)
    (fresh : extra.Nodup)
    (apart : ((raw.map Record.head).map (atBase r)).Disjoint (extra.map here)) :
    Single g root := by
  have one := List.Nodup.map_on (fun x _ y _ => distinguish r.bodies.val r.nodes.val x y) once
  have two := List.Nodup.map_on (fun x _ y _ => distinguish 0 0 x y) fresh
  have unique := img.heads.nodup_iff.mpr (List.nodup_append.mpr
    ⟨one,two,fun _ left _ right eq => apart left (eq.symm ▸ right)⟩)
  have rootAt : atBase r (.body b) = here (.body root) :=
    address (r := r) (x := .body b) (y := .body root) start
  have rawOrder := (List.Perm.map (atBase r) balanced).append_right (extra.map here)
  rw [List.singleton_append,List.map_cons,List.cons_append,rootAt] at rawOrder
  have order : ((rows.map Record.head).map here).Perm ((requests rows root).map here) :=
    (img.heads.trans rawOrder).trans (img.edges.symm.cons _)
  refine source_single_of_requests img.actual ?_ (List.Nodup.of_map here (order.nodup_iff.mp unique))
  intro j hit
  obtain ⟨k,inside,eq⟩ := List.mem_map.mp (order.symm.subset (List.mem_map_of_mem hit))
  cases distinguish 0 0 k j eq
  exact inside

end RustM4.SourceAdmission.SourceBranches.Expansion
