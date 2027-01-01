import Proofs.M4.SourceLocatingDepth
import Proofs.M4.SourceSettling

/-! The selection can start from the free expressions, the recorded ones that
are no open target. Every part of a free expression is free, so the copies that
the detection makes of them are trees over free expressions. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel Ownership SourceAdmission.SourceBranches
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledChecks (Deep)
open SourceSettling (Placed Grows)
open SourceChoosing (World Planted Furnished Tree)

section

variable {b g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map}
  {P R T : graph.Node → Prop} {D k : Nat} {n z : graph.Node}

/-- A tree whose written expressions all lie in another set is a tree for that set. -/
private theorem narrowed (tree : Tree g t P k z) : ∀ d, Drawn t g R d z → Tree g t R k z := by
  induction tree with
  | intro kept read parts known _ size ih =>
    intro d drawn
    cases drawn with
    | intro read' parts' place origin next =>
      cases Option.some.inj (read.symm.trans read')
      cases Option.some.inj (parts.symm.trans parts')
      exact .intro ⟨kept.1,_,place,origin⟩ read parts known (fun x hit => ih x hit _ (next x hit))
        size

/-- The copy of a free expression is a tree over free expressions. -/
private theorem free_tree (held : Hold b s T D t g) (parted : Parted b s)
    (deep : ∀ n, Placed s n → Deep b 300 n) {p} (free : Free b s n)
    (place : t.places.val[n.val]? = some p) (tree : Tree g t (Placed s) k p.detected) :
    Tree g t (Free b s) k p.detected :=
  narrowed tree _ (held.copies _ parted.free n p.detected 300 free (deep n free.1)
    ⟨p,place,(held.same n p free.1 place).symm⟩)

/-- A free expression of the detected program has only free parts. -/
private theorem free_parts (parted : Parted b s) (deep : ∀ n, Placed s n → Deep b 300 n)
    (grow : Grows b g) {e} (free : Free b s n) (read : g.nodes.val[n.val]? = some e) :
    ∃ es, children b e.term = some es ∧ ∀ x ∈ es, Free b s x.1 := by
  cases deep n free.1 with
  | intro here list _ =>
    cases Option.some.inj ((before grow.nodes here).symm.trans read)
    exact ⟨_,list,parted.free.parts n _ _ free here list⟩

end

variable {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map}

/-- What a clean detection keeps for the open targets and for all other recorded expressions. -/
theorem mapped_holds (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    Hold a.program s (Targeted a.program s) 600 t g ∧
      Opened a.program s (Targeted a.program s) 600 t g := by
  have parted := settled_parted state.toSettled
  obtain ⟨_,start⟩ := state.start
  obtain ⟨_,extend,detect,_⟩ := state.mapped
  exact detection_holds (SourceSettling.settled_ready narrow few state.toSettled clean)
    ⟨parted.placed,fun n aim => ⟨300,by omega,settled_deep state.toSettled n (parted.placed n aim)⟩,
      parted.grace⟩
    (SourceScheduledRewriting.blank_map state.input start) extend parted.starts (detect clean)

/-- A detected program is a fixed input of the selection also with the free expressions as its
sources. -/
theorem source_free_world (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    World g s f t (Free a.program s) := by
  have world := SourceSettling.source_selection_world narrow few state clean
  have parts := fun {n e} => free_parts (n := n) (e := e) (settled_parted state.toSettled)
    (settled_deep state.toSettled) (mapped_holds narrow few state clean).1.grow
  refine {world with
    sources := ⟨fun n free => world.sources.low n free.1,fun n free => world.sources.walk n free.1,
      fun n e m x y free read term => ?_,fun n e m r free read term => ?_,
      fun n e m i x o c free read term => ?_⟩}
  · obtain ⟨es,list,all⟩ := parts free read
    rw [term] at list
    cases Option.some.inj list
    exact all _ List.mem_cons_self
  · obtain ⟨es,list,all⟩ := parts free read
    rw [term] at list
    obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp list
    exact all _ List.mem_cons_self
  · obtain ⟨es,list,all⟩ := parts free read
    rw [term] at list
    cases o with
    | none =>
      cases Option.some.inj list
      exact all _ (List.mem_cons_of_mem _ List.mem_cons_self)
    | some r =>
      obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp list
      exact all _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The detected rows of all levels are trees over free expressions. -/
theorem source_free_rows (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    ∃ W, Planted g s t (Free a.program s) W := by
  obtain ⟨W,rows,total⟩ := SourceSettling.source_selection_rows narrow few state clean
  have parted := settled_parted state.toSettled
  refine ⟨W,fun i v level => ?_,total⟩
  obtain ⟨w,trees,sum⟩ := rows i v level
  refine ⟨w,fun x hit => ?_,sum⟩
  obtain ⟨p,place,tree⟩ := trees x hit
  exact ⟨p,place,free_tree (mapped_holds narrow few state clean).1 parted
    (settled_deep state.toSettled) (parted.rows _ _ level x hit) place tree⟩

/-- The tour of the selection over all bodies meets only free expressions. -/
theorem source_free_bodies (narrow : NarrowRoom) (few : FallbackRoom)
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    ∃ D, Furnished g s t (Free a.program s) D 1342177280 := by
  obtain ⟨D,bodies,total⟩ := SourceSettling.source_selection_bodies narrow few state clean
  have parted := settled_parted state.toSettled
  refine ⟨D,fun i low => ?_,total⟩
  obtain ⟨named,opened,v,w,one,two,inside,level,trees,size⟩ := bodies i low
  refine ⟨named,opened,v,w,one,two,inside,level,fun x hit => ?_,size⟩
  obtain ⟨p,place,tree⟩ := trees x hit
  exact ⟨p,place,free_tree (mapped_holds narrow few state clean).1 parted
    (settled_deep state.toSettled) (parted.rows _ _ level x hit) place tree⟩

end RustM4.Configured.SourceLocating
