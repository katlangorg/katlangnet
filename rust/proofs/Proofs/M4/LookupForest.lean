import Proofs.M4.OriginRank
import Proofs.M4.AccessSource

/-! Transport the lexical ranks and holder placement from the
actual source lookup to the returned scopes. Reuse the enrollment
trace instead of asking for a second traversal bound. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel RustM3.Projection SourceImage

structure Deconstructions (l : Loaded) : Prop where
  authors : Authors l.program
  root : ∀ i, l.root = some i → ¬Holder l.program i.val
  arms : ∀ a ∈ l.program.bodies.val, ∀ b ∈ a.arms.val, ¬Holder l.program b.body.val
  blocks : ∀ x ∈ l.program.nodes.val, ∀ i, x.term = .Block i → ¬Holder l.program i.val

theorem physical_from_origins {text cap profile ops policy inputs a id l s}
    (call : with_modules text cap profile ops policy inputs = .ok a)
    (root : a.root = some id) (ok : Eligible a)
    (load : katlang_kernel.acquire text a.document profile ops policy inputs = .ok l)
    (image : Acquired text a.document profile ops inputs l)
    (build : scope.build l.program l.prelude l.root = .ok s)
    (owners : Completion.ScopeOrigins l.program l.prelude l.root s)
    (facts : Deconstructions l) :
    Forest (physical a.program a.scopes) := by
  have room : ¬Loading.Over text inputs := by
    intro over
    cases (Route.refused_root call over).hidden.symm.trans root
  have present := (Route.entry call room).2.2.2.mpr ⟨ok,by rw [root];rfl⟩
  obtain ⟨v,verdict⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨_,_,read,built,parents⟩ := lineage call verdict
  cases Result.ok_injective (read.symm.trans load)
  cases Result.ok_injective (built.symm.trans build)
  have data : Addresses l.program :=
    ⟨member_owner (PropertyOwners.acquired load),facts.arms,facts.blocks⟩
  have roots : Roots l.program l.prelude l.root := by
    apply native_roots image
    obtain ⟨_,_,_,_,_,_,_,_,entry,_⟩ := image
    exact fun i eq => facts.root i (entry.trans eq)
  obtain ⟨size,_,rank⟩ := Ownership.ordered_origins owners
  have frame := admitted call verdict load
  have form := transfer frame parents size (hoisting (origins data roots owners) facts.authors)
  exact lexical (records call root ok).1 form (by rw [parents.length,size,frame.length,Nat.max_self])
    (parents.order rank)

end RustM4.Access.Placement
