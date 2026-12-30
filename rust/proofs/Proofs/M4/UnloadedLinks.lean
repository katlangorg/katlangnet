import Proofs.M4.UnloadedFlags
import Proofs.M4.ScopeLayout

/-! Address validity survives the embedding of the spelling table.
The spelling bound is needed for string literals, parameters and
member names, even though children are independent of spellings. -/

namespace RustM4.Configured.Unloaded

open Aeneas.Std katlang_kernel Host.Storage Ownership
open Absent (Term Readable)

variable {g : graph.Graph} {w : graph.Names}

private theorem stored {n : graph.Name} (emb : Words.Embeds g.names w)
    (low : n.val < g.names.words.val.length) : n.val < w.words.val.length := by
  have spelt := emb n (Words.label g.names.words.val[n.val])
    (by simp [Words.Spells,low])
  by_contra later
  simp [Words.Spells,List.getElem?_eq_none (Nat.le_of_not_gt later)] at spelt

private theorem operand {e count} {bs : alloc.vec.Vec graph.Algorithm} (emb : Words.Embeds g.names w)
    (valid : Host.Bounds.Term g count e) :
    Host.Bounds.Term {g with names := w, bodies := bs} count e := by
  cases e
  case Dot => exact ⟨valid.1,stored emb valid.2.1,valid.2.2⟩
  case Text => exact stored emb valid
  case Read => exact stored emb valid
  case Parameter => exact stored emb valid
  all_goals exact valid

private theorem transfer {bs : alloc.vec.Vec graph.Algorithm}
    (emb : Words.Embeds g.names w)
    (len : bs.val.length = g.bodies.val.length)
    (same : ∀ a ∈ bs.val, ∃ b ∈ g.bodies.val, ∃ flag, a = {b with pending := flag})
    (old : Edges g) : Host.Storage.Traversable {g with names := w, bodies := bs}
      g.bodies.val.length := by
  refine ⟨old.groups,?_,?_,⟨?_,?_,old.room.parents,old.room.links⟩,
    len.ge,?_,old.members,?_,old.rows,old.chains,?_⟩
  · intro a hit
    obtain ⟨b,mem,flag,rfl⟩ := same a hit
    exact old.properties b mem
  · intro r mem
    change r.view.val < bs.val.length
    rw [len]
    exact old.levels r mem
  · simpa only [cells,len] using old.room.slots
  · intro a hit
    obtain ⟨b,mem,flag,rfl⟩ := same a hit
    exact old.room.arms b mem
  · intro a hit
    obtain ⟨b,mem,flag,rfl⟩ := same a hit
    have data := old.entries b mem
    refine ⟨data.1,data.2.1,data.2.2.1,data.2.2.2.1,?_,data.2.2.2.2.2⟩
    have form := data.2.2.2.2.1
    change (match b.kind with
      | .Alias target _ _ => target.val < g.nodes.val.length
      | _ => True)
    generalize b.kind = k at form ⊢
    cases k <;> exact form
  · intro q hit
    rcases old.termsAt q hit with term|bare
    · left
      generalize q.term = t at term ⊢
      cases term with
      | hole => exact .hole
      | grace ok => exact .grace ok
      | ordinary ok => exact .ordinary (operand emb ok)
    exact .inr bare
  intro ps hit p mem
  have read := old.patternsAt ps hit p mem
  generalize (Structural.subgroup p).part = part at read ⊢
  cases part <;> simpa only [InRange,len] using read

theorem extended (emb : Words.Embeds g.names w) (old : Edges g) :
    Edges {g with names := w} :=
  transfer emb rfl (fun x mem => ⟨x,mem,x.pending,rfl⟩) old

theorem Flags.edges {h} (keep : Flags g h) (old : Edges g) : Edges h := by
  unfold Edges
  rw [keep.count,keep.other]
  exact transfer keep.names keep.count keep.bodies old

theorem no_import_edges {t cap profile ops d inputs l}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops inputs)
    (image : SourceImage.Acquired t d profile ops inputs l)
    (idle : NoUnit l.modules) : Edges l.program := by
  obtain ⟨_,actual,same⟩ := no_unit read fit image idle l.deferred.policy
  have room := without_resources fit
  exact same.edges (Absent.Wiring.route (Absent.available read room actual)
    (Absent.Wiring.connected read room actual) (Absent.Wiring.lists read room actual))

theorem readable (old : Readable g) (names : graph.Names) : Readable {g with names} := by
  refine ⟨old.opens,old.outputs,old.properties,?_,old.callees⟩
  intro e hit
  have term : Term g e := ⟨old.terms _ hit,old.callees _ hit⟩
  exact (term.tables (h := {g with names}) rfl rfl rfl).1

end RustM4.Configured.Unloaded
