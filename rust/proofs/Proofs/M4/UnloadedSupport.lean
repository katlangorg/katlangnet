import Proofs.M4.UnloadedLinks

/-! Changes to the spelling table and pending flags preserve all
body and pattern references and the total property count. The
body bound also covers the final recovery slot. -/

namespace RustM4.Configured.Unloaded

open Aeneas.Std katlang_kernel Ownership SourceImage Absent

variable {g h : graph.Graph} {l : Loaded} {inputs : Option modules.source.Inputs}

theorem Flags.readable (keep : Flags g h) (old : Readable g) : Readable h := by
  rw [keep.other]
  refine ⟨?_,?_,?_,?_,old.callees⟩
  · intro a hit
    obtain ⟨b,mem,flag,rfl⟩ := keep.bodies _ hit
    exact old.opens b mem
  · intro a hit
    obtain ⟨b,mem,flag,rfl⟩ := keep.bodies _ hit
    exact old.outputs b mem
  · intro a hit
    obtain ⟨b,mem,flag,rfl⟩ := keep.bodies _ hit
    exact old.properties b mem
  intro e hit
  have term : Term g e := ⟨old.terms _ hit,old.callees _ hit⟩
  exact (term.tables (h := {g with names := h.names, bodies := h.bodies}) rfl rfl rfl).1

theorem Flags.sound (keep : Flags g h) (old : Wiring.Sound g) : Wiring.Sound h := by
  rw [keep.other]
  refine ⟨old.blank,?_,?_⟩
  · intro a hit
    obtain ⟨b,mem,flag,rfl⟩ := keep.bodies _ hit
    change Wiring.Body h.bodies.val.length g.patterns.val.length _
    rw [keep.count]
    have body := old.bodies b mem
    exact ⟨body.parent,body.head,body.signature,body.arms⟩
  intro m hit
  change m.body.val < h.bodies.val.length
  rw [keep.count]
  exact old.members m hit

theorem Flags.distributed (keep : Flags g h) (old : Distributed g) : Distributed h := by
  rw [Distributed,keep.cost,keep.other]
  exact old

theorem Flags.narrow {n} (keep : Flags g h) (old : Narrow g n) : Narrow h n := by
  intro a hit
  obtain ⟨b,mem,flag,rfl⟩ := keep.bodies _ hit
  exact old b mem

def Local (l : Loaded) (inputs : Option modules.source.Inputs) :=
  inputs = none ∨ NoUnit l.modules

theorem paired {t cap profile ops policy d}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : Local l inputs) :
    ∃ plain, katlang_kernel.acquire t d profile ops policy none = .ok plain ∧
      Flags plain.program l.program := by
  rcases localOnly with rfl | unused
  · exact ⟨l,run,rfl,.refl _,rfl,rfl,fun x mem => ⟨x,mem,x.pending,rfl⟩⟩
  exact no_unit read fit image unused policy

theorem physical {t cap profile ops policy d}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l) (localOnly : Local l inputs) :
    Edges l.program ∧ Readable l.program ∧ Wiring.Sound l.program ∧
      Wiring.Nested l.program ∧ Distributed l.program := by
  obtain ⟨plain,actual,same⟩ := paired read fit run image localOnly
  have room := without_resources fit
  have stored := available read room actual
  have sound := Wiring.connected read room actual
  have nested := Wiring.lists read room actual
  exact ⟨same.edges (Wiring.route stored sound nested),same.readable stored.readable,
    same.sound sound,by rw [same.other]; exact nested,
    same.distributed (Wiring.distribution read room actual)⟩

end RustM4.Configured.Unloaded
