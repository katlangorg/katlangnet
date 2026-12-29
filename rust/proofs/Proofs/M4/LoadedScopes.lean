import Proofs.M4.PreludeOrigin
import Proofs.M4.OriginLookup
import Proofs.M4.RootSource

/-! Address zero is reserved only for rows and signatures. The original
body number precedes both members of the prelude. Even a deferred root
must be drawn from the actual source and be in bounds on the later graph. -/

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

theorem owner_answers {policy a} (storage : Completion.ParserStorage)
    (fit : CallerTables.Fits ops inputs) (room : ¬Loading.Over t inputs)
    (run : with_modules t cap profile ops policy inputs = .ok a) (done : a.rewrites.complete = true) :
    ∃ d l, parser.parse t cap profile = .ok d ∧ katlang_kernel.acquire t d profile ops policy inputs = .ok l ∧
      a.facts.settled = true ∧
      ∃ s, scope.build l.program l.prelude l.root = .ok s ∧
        (Acquired t d profile ops inputs l → AllowsTraversal l →
          Directory l.program s ∧ Completion.ScopeOrigins l.program l.prelude l.root s ∧
          Queries l.program s) := by
  obtain ⟨_,_,parse,load,settled,_,build,answers⟩ := source_queries run room done
  exact ⟨_,_,parse,load,settled,_,build,fun source safe =>
    answers (source.traversable parse storage fit safe)⟩

end RustM4.SourceImage
