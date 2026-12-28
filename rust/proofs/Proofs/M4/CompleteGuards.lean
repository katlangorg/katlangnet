import Proofs.M4.DependencyOrder
import Proofs.M4.ComponentFacts

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {h : Table} {d : Domain} {a : Assignment} {s base : Reading} {decode : Decode}
variable {sys : signature.System} {prior ks : List Key} {atKey : Home} {i : Usize}

theorem clear_guards {g : graph.Graph} (plan : Earlier sys d base atKey i.val prior ks)
    (marked : List.Forall₂ (Value base) d.links.val a.values.val)
    (all : Complete a.values.val) (sweep : Sweep h d decode a base s prior) :
    ks.any (delayed g s sys atKey i) = false := by
  rw [List.any_eq_false]
  intro k mem
  unfold delayed
  cases get : sys.equations.val[k.val]? with
  | none => simp
  | some e =>
    intro prev
    obtain ⟨r,use,b⟩ := List.any_eq_true.mp
      (show e.reads.val.any (awaits g s atKey i) = true from prev)
    cases b.symm.trans (done_edge plan marked all sweep mem get use)

theorem Sweep.final (order : KeyOrder h d) (sweep : Sweep h d decode a base s prior)
    (cover : ∀ k ∈ d.keys.val, k ∈ prior) (ready : Ready) :
    Independent d.links.val h.bits a s ∧
      (Complete a.values.val → (stateView h d decode ready).computed a s) := by
  have subset : ∀ k ∈ d.links.val, k ∈ prior :=
    fun k mem => cover k (order.inside k mem)
  exact ⟨informed (sweep.agrees.subset subset)
    (fun done k mem => sweep.done done k (subset k mem)),
    fun done => ⟨sweep.size.valid,fun k mem => sweep.done done k (cover k mem),
      sweep.agrees.subset cover⟩⟩

end RustM4.Support
