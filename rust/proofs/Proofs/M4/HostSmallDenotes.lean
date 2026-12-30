import Proofs.M4.HostField

/-! Every successful step from a written occurrence ends at
another such occurrence, with the module boundary respected. -/

namespace RustM4.HostRules.Small

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph
open Admit.Walk (Table Finishes Surveyed)

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {d : Network} {root p q : Part} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {i j : graph.Instance} {a : graph.Algorithm}
    {e : host.Entry} {xs : List Part} {path : Path} {f : Frame}


variable {x y : Place} {n : graph.Name} {t : graph.Node}

private theorem from_name (fld : Field g s keep (Occurs g keep root))
    (at' : Occurs g keep root i path) {ps : Path} (suffix : ps <:+ inside g keep i path)
    (read : lexical g n ps = some x) : Occurs g keep root x.id x.path := by
  induction ps with
  | nil => cases read
  | cons j ps ih =>
    cases get : declared g j n with
    | none =>
      exact ih ((List.suffix_cons j ps).trans suffix) (by simpa [lexical,get] using read)
    | some k =>
      simp [lexical,get] at read
      subst x
      exact (fld.around at' suffix).2 n k get

private theorem from_path (fld : Field g s keep (Occurs g keep root))
    (at' : Occurs g keep root x.id x.path) {ns : List graph.Name}
    (read : follow g keep ns x = some y) : Occurs g keep root y.id y.path := by
  induction ns generalizing x with
  | nil =>
    cases Option.some.inj read
    exact at'
  | cons n ns ih =>
    rw [follow] at read
    obtain ⟨z,hit,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨k,get,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ih (fld.member at' get) more

theorem denotes_at (fld : Field g s keep (Occurs g keep root))
    (at' : Occurs g keep root i path) (tar : target g i = some t)
    (route : Denotes g keep (inside g keep i path) t (some y)) :
    ∃ ps, Occurs g keep root y.id ps ∧ y.path = outside g y.id ps := by
  generalize eq : some y = dest at route
  cases route with
  | @path h ns e spine get =>
    obtain ⟨z,found,rfl⟩ := Option.map_eq_some_iff.mp eq.symm
    obtain ⟨x,hit,more⟩ := Option.bind_eq_some_iff.mp found
    refine ⟨z.path,from_path fld (x := x) ?_ more,rfl⟩
    cases shape : e.term <;> simp only [origin,shape] at hit <;> try cases hit
    case Read => exact from_name fld at' (List.suffix_refl _) hit
    case Block =>
      split at hit
      · cases hit
      cases hit
      exact fld.block at' tar spine get shape

end RustM4.HostRules.Small
