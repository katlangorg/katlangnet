import Proofs.M4.SourceInterval
import Proofs.M4.AbsentCoverage

/-! The prelude and recovery body are installed after the source.
The original sections survive both operations, and every returned
source root indexes a body of the final graph. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Lowering ParserRoom
open Configured.Absent (Indexed Indices)
open Host.Storage (TermAddress)

variable {r : lower.Region} {t : Slice U16} {d : raw.Document} {g h : graph.Graph}
  {i j : Usize} {cap : Usize} {profile : reader.Profile}

theorem Preserved.retains (keep : Preserved g h) : Retains g h := by
  obtain ⟨nodes,members,bodies,links,rows,patterns,words,_⟩ := keep
  refine ⟨words,nodes,rows,links,patterns,members,?_,?_⟩
  · by_contra! high
    have bad := List.getElem?_eq_some_iff.mp
      (bodies _ _ (List.getElem?_eq_getElem high))
    exact (Nat.lt_irrefl _ bad.choose)
  intro i x hit
  exact ⟨x,bodies _ _ hit,.refl _⟩

theorem Sections.preserved (before : Sections r t d g) (stay : Preserved g h) :
    Sections r t d h := by
  obtain ⟨k,old⟩ := before.shells
  exact ⟨stay.retains.tables before.data,k,stay.retains.shells old⟩

open Configured Configured.Absent

variable {ops : Slice prelude.Operation} {policy : budget.Policy} {l : Loaded}

theorem original_sections
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l) :
    Sections l.region t d l.program ∧ SourceEdges l.region d l.program ∧
      (∀ id, l.root = some id → id.val < l.program.bodies.val.length) := by
  obtain ⟨_,_,again,start,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨h,p,v,stage⟩ := initial start budget (sufficient (allocation_room read) fit)
  obtain ⟨safe,limit⟩ := indexed stage fit read (Extent.indices read)
  obtain ⟨_,_,actual,acquired,_,_,_,slot⟩ := loaded stage safe limit profile policy
  cases Result.ok_injective (actual.symm.trans run)
  obtain ⟨_,_,_,_,_,blank,put,_,root,_⟩ := acquired
  cases Result.ok_injective (blank.symm.trans start)
  obtain ⟨region,_⟩ := Prod.mk.inj (Result.ok_injective (stage.appended.symm.trans put))
  obtain ⟨_,_,get,_,kept⟩ := recovery (g := v) (by have := stage.ready.room.space.bodies;omega)
  cases Result.ok_injective (get.symm.trans slot)
  have first : Sections _ t d h := ⟨stage.linked.tables,stage.linked.shells⟩
  have final := (first.preserved stage.ready.holds).preserved kept
  rw [←region]
  have edges := final.edges read
  refine ⟨final,edges,?_⟩
  intro id hit
  apply edges.root id (root.symm.trans hit) id
  simp [Edge,baseOf,(offsets start).bodies]

end RustM4.SourceImage
