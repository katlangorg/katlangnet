import Proofs.M4.PreludeAddresses
import Proofs.M4.Acquired
import Proofs.M4.SourceCount
import Proofs.M4.Route
import Proofs.M4.PreludeOrigin
import Proofs.M4.OriginQueries

/-! Parsing fixes the root slot before the prelude is installed.
This bounds the root of the acquired graph before settlement or
publication has run. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM3 RustM3.Projection Ownership

theorem root_stored {t cap profile d id}
    (law : Spec Grammar.language t cap profile d) (atRoot : d.root = some id) :
    ∃ b, d.tree.bodies.val[id.val]? = some b := by
  obtain ⟨_,out,_,_,reads,_⟩ := law
  unfold Storage.Corresponds at reads
  rw [atRoot] at reads
  cases hx : out.root <;> rw [hx] at reads
  case none => exact False.elim reads
  case some s =>
    change Storage.Reads d.tree (.body id) (.scope s) at reads
    cases reads with
    | body get _ _ _ => exact ⟨_,get⟩

end RustM4.Access

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Ownership

variable {t : RustM3.Units} {cap : Usize} {d : raw.Document} {profile : reader.Profile}
    {l : Loaded} {ops : Slice prelude.Operation} {inputs : Option modules.source.Inputs}

theorem Acquired.position (read : parser.parse t cap profile = .ok d)
    (source : Acquired t d profile ops inputs l) {i} (root : l.root = some i) :
    i.val < l.prelude.owner.val ∧ l.prelude.owner.val < l.prelude.math.val ∧
      ∃ b, l.program.bodies.val[i.val]? = some b := by
  obtain ⟨_,parse,spec⟩ := RustM3.source_parser t cap profile
  cases Result.ok_injective (parse.symm.trans read)
  obtain ⟨_,_,_,_,_,_,append,_,eq,_,install,_,_,_,_,_,_,_,_,_,_,_,cat,_⟩ := source
  obtain ⟨_,hit⟩ := Access.root_stored spec (eq.symm.trans root)
  obtain ⟨_,size⟩ := Lowering.SlotCount.appended append
  obtain ⟨atOwner,after⟩ := Lowering.PreludeSlots.addresses install
  have earlier := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hit).choose size
  rw [←atOwner] at earlier
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,owner,_⟩ := cat
  obtain ⟨_,_,stored,_⟩ := owner
  have fits := lt_trans earlier (List.getElem?_eq_some_iff.mp stored).choose
  exact ⟨earlier,after,_,List.getElem?_eq_getElem fits⟩

def AllowsTraversal (l : Loaded) : Prop :=
  ∀ i b base math, l.root = some i → i.val < l.prelude.owner.val →
    l.program.bodies.val[i.val]? = some b →
    Outer l.program l.prelude base math → SafeGraph l.program l.prelude i b base math

theorem Acquired.traversable (read : parser.parse t cap profile = .ok d)
    (storage : Completion.ParserStorage) (fit : CallerTables.Fits ops inputs)
    (source : Acquired t d profile ops inputs l) (safe : AllowsTraversal l) :
    Traversable l.program l.prelude l.root := by
  obtain ⟨base,math,outer⟩ := source.outer read storage fit
  refine ⟨base,math,outer,?_⟩
  intro i root
  obtain ⟨lt,_,b,stored⟩ := source.position read root
  exact ⟨b,stored,safe i b base math root lt stored outer⟩

end RustM4.SourceImage
