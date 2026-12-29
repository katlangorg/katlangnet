import Proofs.M4.MemberPublication
import Proofs.M4.LoadedScopes

/-! A source program has two native lexical roots. The property part
of the placement argument follows from acquisition even when a load
replaces a member. The remaining graph premises concern actual holder
allocations, their uses and safety of the initial traversal. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel SourceImage RustM3.Projection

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

structure Locations (l : Loaded) : Prop where
  safe : AllowsTraversal l
  authors : Authors l.program
  root : ∀ i, l.root = some i → ¬Holder l.program i.val
  arms : ∀ a ∈ l.program.bodies.val, ∀ b ∈ a.arms.val, ¬Holder l.program b.body.val
  blocks : ∀ x ∈ l.program.nodes.val, ∀ i, x.term = .Block i → ¬Holder l.program i.val

theorem source_records {text cap profile ops policy inputs a id}
    (storage : Completion.ParserStorage) (fit : CallerTables.Fits ops inputs)
    (call : with_modules text cap profile ops policy inputs = .ok a)
    (root : a.root = some id) (ok : Eligible a) :
    ∃ l, katlang_kernel.acquire text a.document profile ops policy inputs = .ok l ∧
      (Acquired text a.document profile ops inputs l → Locations l →
        Layout a.program a.scopes ∧ Forest (physical a.program a.scopes) ∧
        ∃ b, a.program.bodies.val[id.val]? = some b ∧
          ∀ r, a.exposure.rows = some r → Rows.Current r id b ∧
            ∃ xs ns, a.program.rows.val[b.output.val]? = some xs ∧
              xs.val.length = r.names.val.length ∧
              Rows.First (r.names.val.map (·.val)) r.first.val ns) := by
  have room : ¬Loading.Over text inputs := by
    intro over
    cases (Route.refused_root call over).hidden.symm.trans root
  obtain ⟨parse,_,_,gate⟩ := Route.entry call room
  have present := gate.mpr ⟨ok,by rw [root]; rfl⟩
  obtain ⟨_,verdict⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨l,_,load,_⟩ := lineage call verdict
  refine ⟨l,load,?_⟩
  intro image facts
  have data : Addresses l.program :=
    ⟨member_owner (PropertyOwners.acquired load),facts.arms,facts.blocks⟩
  have roots : Roots l.program l.prelude l.root := by
    apply native_roots image
    obtain ⟨_,_,_,_,_,_,_,_,entry,_⟩ := image
    exact fun i eq => facts.root i (entry.trans eq)
  have terms := image.traversable parse storage fit facts.safe
  obtain ⟨layout,rows⟩ := records call root ok
  exact ⟨layout,source call root ok load terms data roots facts.authors,rows⟩

end RustM4.Access.Placement
