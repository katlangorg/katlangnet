import Proofs.M4.HostSmallDenotes
import Proofs.M4.HostSmallFrames

/-! A cover must be closed under alias steps. Filter the two possible
contexts per body by occurrence and the existence of an alias target,
so even a spurious place cannot require an unbounded spine. -/

namespace RustM4.HostRules.Small

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph
open Admit.Walk (Table Finishes Surveyed)
open Host.Storage (addresses covered)

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {d : Network} {root p q : Part} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {i j : graph.Instance} {a : graph.Algorithm}
    {e : host.Entry} {xs : List Part} {path : Path} {f : Frame}


def Possible (g : graph.Graph) (keep : graph.Instance → Bool) (root : Part) (x : Place) : Prop :=
  (target g x.id).isSome ∧ ∃ ps, Occurs g keep root x.id ps ∧ x.path = outside g x.id ps

theorem places (small : Short g) (fld : Field g s keep (Occurs g keep root))
    {y : Path} (paths : ∀ f, Seen g keep root f → f.path = [] ∨ f.path = y) :
    ∃ ps : List Place, ps.length ≤ 16 ∧ ∀ x, x ∈ ps ↔ Possible g keep root x := by
  classical
  let bs := addresses g.bodies
  let pairs : List Place := bs.map (fun i => ⟨i,[]⟩) ++ bs.map (fun i => ⟨i,y⟩)
  refine ⟨pairs.filter (fun x => decide (Possible g keep root x)),?_,?_⟩
  · apply (List.length_filter_le _ _).trans
    have := (units small).1
    simp only [pairs,bs,addresses,List.length_append,List.length_map,List.length_ofFn]
    omega
  intro x
  rw [List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun possible => ⟨?_,possible⟩⟩
  revert possible
  rintro ⟨_,p,at',eq⟩
  obtain ⟨a,get⟩ := fld.stored at'
  have present : x.id ∈ bs := (Host.Storage.covered _ _).mpr
    (List.getElem?_eq_some_iff.mp (show g.bodies.val[x.id.val]? = some a from get)).choose
  obtain ⟨n,seen⟩ := at'
  have pos : x.path = [] ∨ x.path = y := by
    rw [eq,outside]
    split
    · exact .inl rfl
    exact paths _ seen
  rcases pos with empty|same
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨x.id,present,by rw [←empty]⟩)
  exact List.mem_append_right _ (List.mem_map.mpr ⟨x.id,present,by rw [←same]⟩)

theorem steps (table : Table g d) (here : root ∈ d.nodes) (sv : Surveyed g d root s)
    (fld : Field g s keep (Occurs g keep root)) (short : s.after.val.length ≤ 24)
    (height : ∀ f, Seen g keep root f → f.path.length ≤ 1) {x : Place}
    (ok : Possible g keep root x) :
    (inside g keep x.id x.path).length ≤ 1 ∧ ∀ t, target g x.id = some t →
      (∃ h ns, Spine g t h ns ∧ ns.length ≤ 24) ∧
      ∀ z, Denotes g keep (inside g keep x.id x.path) t (some z) →
        (target g z.id).isSome = true → Possible g keep root z := by
  obtain ⟨hit,p,at',eq⟩ := ok
  obtain ⟨t,tar⟩ := Option.isSome_iff_exists.mp hit
  rw [eq,inside_outside]
  obtain ⟨n,seen⟩ := at'.target table here tar
  refine ⟨height _ seen,?_⟩
  intro u other
  cases Option.some.inj (tar.symm.trans other)
  obtain ⟨h,ns,_,spine,_,lt⟩ := spine_total table sv.finished (surveyed_nodes table here sv)
    t ((sv.reached _).mpr (seen.reached table here).1)
  exact ⟨⟨h,ns,spine,by omega⟩,fun z route active => ⟨active,denotes_at fld at' tar route⟩⟩

end RustM4.HostRules.Small
