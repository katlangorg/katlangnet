import Relations.M4.DependencyOrder

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {h : Table} {d : Domain} {a : Assignment} {s base : Reading} {decode : Decode}
variable {sys : signature.System} {prior ks : List Key} {atKey : Home} {i : Usize}

theorem fresh_guards {ks : List Key} {xs : Bits} (set : List.Forall₂ (Value base) ks xs)
    (complete : Complete xs) (k : Key) (whereAt : k ∈ ks) :
    base.unassigned.val[k.val]? ≠ some true := by
  induction set with
  | nil => cases whereAt
  | @cons n x ns xs v _ ih =>
    rcases List.mem_cons.mp whereAt with rfl|rest
    · have notNone : x ≠ none := fun eq => complete (by simp [eq])
      rw [v.2]
      cases x with
      | none => exact False.elim (notNone rfl)
      | some => simp
    exact ih (fun mem => complete (List.mem_cons_of_mem _ mem)) rest

theorem peer {k : Key} (located : (atKey k).map UScalar.val = some i.val) :
    atKey k = some i := by
  obtain ⟨index,get,eq⟩ := Option.map_eq_some_iff.mp located
  exact get.trans (congrArg some (UScalar.eq_of_val_eq eq))

theorem done_edge {g : graph.Graph} (plan : Earlier sys d base atKey i.val prior ks)
    (marked : List.Forall₂ (Value base) d.links.val a.values.val)
    (all : Complete a.values.val) (sweep : Sweep h d decode a base s prior)
    {k : Key} (mem : k ∈ ks) {e} (get : sys.equations.val[k.val]? = some e)
    {r : signature.Read} (use : r ∈ e.reads.val) :
    awaits g s atKey i r = false := by
  have clear : r.guard.any (fun n => s.unassigned.val[n.val]? == some true) = false := by
    cases g : r.guard with
    | none => rfl
    | some n =>
      have fixed : base.unassigned.val[n.val]? ≠ some true := by
        rcases plan.guards k mem e get r use n g with inside|ok
        · exact fresh_guards marked all n inside
        exact ok
      simp [sweep.guard,fixed]
  rw [awaits,clear,sweep.active]
  cases active : enabled base.classes.val r
  · rfl
  cases t : r.target with
  | External => rfl
  | Equation x =>
    rcases plan.edges k mem e get r use active x t with same|lower|⟨external,ready⟩
    · simp [peer same]
    · simp [sweep.done all x lower]
    have outside : x ∉ prior := fun mem => external (sweep.inside x mem)
    simp [(sweep.other x outside).1,ready]

end RustM4.Support
