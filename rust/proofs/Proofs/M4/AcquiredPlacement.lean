import Proofs.M4.HolderOrigins
import Proofs.M4.MemberSource
import Proofs.M4.AcquiredRoot
import Proofs.M4.IdentityPlacement

/-! The properties and native roots of a loaded program. These facts also apply
before the last validation and publication of a program. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel SourceImage SourceImage.PropertyOwners RustM3.Projection

variable {g h : graph.Graph}

theorem Stable.listed (s : Stable g h) (prior : Listed g) : Listed h := by
  refine ⟨by rw [s.levels,prior.1],?_⟩
  intro i a hit m mem
  have atSlot := congrArg (fun xs : List graph.Algorithm => xs[i.val]?) s.fields
  simp only [List.getElem?_map,hit,Option.map_some] at atSlot
  obtain ⟨b,old,same⟩ := Option.map_eq_some_iff.mp atSlot.symm
  have eq := congrArg graph.Algorithm.properties same
  change b.properties = a.properties at eq
  rw [s.members]
  exact prior.2 i b old m (by rwa [eq])

theorem member_owner (prior : Listed g) (i : graph.Instance) a m v
    (hit : g.bodies.val[i.val]? = some a) (read : m ∈ a.properties.val)
    (get : g.members.val[m.val]? = some v) : v.owner = i := by
  obtain ⟨_,atKey,owner⟩ := prior.2 i a hit m read
  cases Option.some.inj (atKey.symm.trans get)
  exact owner

theorem native_roots {text d profile ops inputs l}
    (image : Acquired text d profile ops inputs l)
    (root : ∀ i, d.root = some i → ¬Holder l.program i.val) :
    Roots l.program l.prelude l.root := by
  obtain ⟨_,_,_,_,_,_,_,_,entry,_,_,_,_,_,_,_,_,_,_,_,_,_,cat,_⟩ := image
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,top,math,_⟩ := cat
  obtain ⟨_,_,read,_,_,_,clear,_⟩ := top
  obtain ⟨_,_,get,_,_,_,off,_⟩ := math
  refine ⟨?_,?_,fun i eq => root i (entry.symm.trans eq)⟩
  · simp [Holder,read,clear]
  simp [Holder,get,off]

structure Deconstructions (l : Loaded) : Prop where
  authors : Authors l.program
  root : ∀ i, l.root = some i → ¬Holder l.program i.val
  arms : ∀ a ∈ l.program.bodies.val, ∀ b ∈ a.arms.val, ¬Holder l.program b.body.val
  blocks : ∀ x ∈ l.program.nodes.val, ∀ i, x.term = .Block i → ¬Holder l.program i.val

end RustM4.Access.Placement
