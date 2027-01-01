import Proofs.M4.SourceLocatingFree
import Proofs.M4.SourceLocatingRewrite

/-! The open rows of a resolved program. The detection copies an open target
below the same written expressions. The selection keeps only rows that stay
inside the free expressions, so the rewrite does not touch the open rows. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (Elections)
open SourceScheduledChecks (Heads)
open SourceSettling (Targets Weighed Imported)
open SourceChoosing (World Planted Furnished Stored)

/-- What the selection promises about the kept nodes of its bodies, for every set `R` of source
expressions that it can start from. MODA proves this together with `Schedule.Choosing`. -/
def Rowing : Prop := ∀ l a s f k m g t h c n, Schedule.Chosen l a s f k m g t h c n →
  m.failure = none → c.finished = true → signature.Selection.refused c 0#usize = .ok false →
    ∀ R W D T, World g s f t R → Planted g s t R W → Furnished g s t R D T → T + 1 < Usize.max →
      ∀ v ∈ c.system.rows.val, Stored h t R v

/-- Every head below a copy has its source in the set of that copy. -/
private theorem heads_drawn {g : graph.Graph} {t : overlay.Map} {R : graph.Node → Prop}
    {n m : graph.Node} (heads : Heads g n m) : ∀ d, Drawn t g R d n →
      ∃ p, t.places.val[m.val]? = some p ∧ ∀ q, p.origin = .Written q → R q := by
  induction heads with
  | here n =>
    intro d drawn
    cases drawn with
    | intro _ _ place origin _ => exact ⟨_,place,origin⟩
  | next read dot _ ih =>
    intro d drawn
    cases drawn with
    | intro read' parts _ _ next =>
      cases Option.some.inj (read.symm.trans read')
      rw [dot] at parts
      cases Option.some.inj parts
      exact ih _ (next _ List.mem_cons_self)

/-- The open rows of a resolved program stay shallow, and their written expressions stay in
their tables. -/
theorem source_open_targets (wide : Usize.max ≠ 4294967295) (narrow : NarrowRoom)
    (few : FallbackRoom) (elect : Elections) (rows : Rowing) : Targets := by
  intro l input a old start r run clean i hit x v body row n mem
  obtain ⟨_,_,_,g,t,h,c,_,_,state⟩ := SourceSettling.resolved input start run clean
  have fine := SourceSettling.unspoiled state clean
  have more := elect.extended _ _ _ _ _ _ _ _ _ _ _ state.toChosen fine
  have bodies : h.bodies = g.bodies := by rw [more.program]
  have joined : SourceSettling.Grows g h := by
    rw [more.program]
    exact ⟨List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,rfl,rfl⟩
  have placed := (settled_parted state.toSettled).placed
  obtain ⟨held,opened⟩ := mapped_holds narrow few state.toMapped fine
  obtain ⟨_,planted⟩ := source_free_rows narrow few state.toMapped fine
  obtain ⟨_,furnished⟩ := source_free_bodies narrow few state.toMapped fine
  have final := rewritten_opened wide elect state fine
    (fun n aim => held.own n (settled_deep state.toSettled n (placed n aim)).low)
    (fun n z aim out => (held.tops n z aim out).later (Steady.refl _) joined)
    (opened.later joined bodies fun z top => top.later (Steady.refl _) joined)
    (fun finished passed v level z mem => by
      obtain ⟨_,tree⟩ := rows _ _ _ _ _ _ _ _ _ _ _ state.toChosen fine finished passed _ _ _ _
        (source_free_world narrow few state.toMapped fine) planted furnished (by scalar_tac)
        v level z mem
      obtain ⟨_,p,place,origin⟩ := tree.kept
      exact ⟨p,place,fun q eq => (origin q eq).2⟩)
  obtain ⟨x',v',body',row',all⟩ := final i hit
  cases Option.some.inj (body.symm.trans body')
  cases Option.some.inj (row.symm.trans row')
  obtain ⟨_,_,_,drawn,_⟩ := all n mem
  refine ⟨drawn.deep.weaken (by omega),fun m q raw heads place origin => ?_⟩
  obtain ⟨p,here,known⟩ := heads_drawn heads _ drawn
  cases Option.some.inj (place.symm.trans here)
  obtain ⟨v,level,seen⟩ := known raw origin
  exact (SourceSettling.source_settled_facts narrow few state.toSettled fine).ground.occurrences v
    level raw seen

/-- A resolution within its limits leaves everything that validation and classification read. -/
theorem source_resolved_standings (wide : Usize.max ≠ 4294967295) (narrow : NarrowRoom)
    (few : FallbackRoom) (elect : Elections) (rows : Rowing) (weigh : Weighed) (count : Imported) :
    SourceScheduledChecks.Standings :=
  SourceSettling.standings_of_targets wide narrow few elect weigh count
    (source_open_targets wide narrow few elect rows)

end RustM4.Configured.SourceLocating
