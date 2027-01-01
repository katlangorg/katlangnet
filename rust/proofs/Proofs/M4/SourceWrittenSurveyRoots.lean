import Proofs.M4.SourceWrittenSurveyDetection

/-! The written roots in the actual levels are primary, including rows
from a holder. Strengthen discovery's predicate on body-owned nodes and
use the same result about weaving as in the settlement bound. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel Ownership SourceFinalSurvey
open SourceSettling (Sole settled_built settled_forest begin_fields priced_rows)
open SourceScheduledChecks (Deep)
open SourceImage.Discovery (Job)

variable {g : graph.Graph} {s : scope.Scopes} {b : Analysis} {x : Run b}
  {F : Nat → Prop} {bodies : graph.Instance → Prop} {nodes side : graph.Node → Prop}
  {up : Parent} {write : graph.Instance → Option graph.Member}

private theorem primary (part : Sole g bodies nodes side up write) (ok : Apart.Safe g F) :
    Sole g bodies (fun n => nodes n ∧ ∀ j, up n = some (.body j) → ¬ F n.val) side up write := by
  refine ⟨?_,?_,part.side⟩
  · intro i here
    obtain ⟨a,at_,old⟩ := part.body i here
    obtain ⟨v,read,all⟩ := old.opens
    obtain ⟨w,hit,once,each⟩ := old.output
    exact ⟨a,at_,⟨v,read,fun n mem => ⟨all n mem,fun _ _ =>
      (ok.rows _ (List.mem_of_getElem? read) n mem).2⟩⟩,
      ⟨w,hit,once,fun n mem => ⟨⟨(each n mem).1,
        fun _ _ => (ok.rows _ (List.mem_of_getElem? hit) n mem).2⟩,(each n mem).2⟩⟩,
      old.family,old.arms,old.members⟩
  rintro n ⟨here,_⟩
  obtain ⟨e,es,read,parts,one,all,scope⟩ := part.node n here
  refine ⟨e,es,read,parts,one,fun a hit => ⟨(all a hit).1,fun take => ?_⟩,scope⟩
  obtain ⟨main,child⟩ := (all a hit).2 take
  exact ⟨⟨main,fun _ eq => by cases Option.some.inj (child.symm.trans eq)⟩,child⟩

private theorem finite {k n} (paid : SourceSettling.Paid g k n) : Deep g k n := by
  induction paid with
  | @intro n e es w k read list _ size ih =>
    have le : 1 ≤ SourceSettling.cost e.term := by cases e.term <;> simp [SourceSettling.cost]
    refine (Deep.intro (h := (es.map w).sum) read list ?_).weaken (by omega)
    exact fun x hit => (ih x hit).weaken (List.le_sum_of_mem (List.mem_map_of_mem hit))

def starts (l : scope.Level) := l.written.val.map scope.Row.value

structure Roots (x : Run b) (d : Forest x.first.program) : Prop where
  once : (b.scopes.levels.val.flatMap starts).Nodup
  start : ∀ l ∈ b.scopes.levels.val, ∀ n ∈ starts l, d.Here n ∧ ¬d.Side n ∧
    (∃ i, d.up n = some (.body i)) ∧ ∃ k, Deep x.first.program k n
  copies : Detection.Copies d x.map x.picked

private theorem loaded (x : Run b) : ∃ F, Apart.Safe x.first.program F := by
  obtain ⟨_,start⟩ := x.mapped.start
  rw [(begin_fields start).1]
  obtain ⟨_,_,_,_,_,_,_,_,fit,legal,read,_,call,_⟩ := x.mapped.input
  exact Apart.lasting.loaded fit legal read call

theorem from_run (x : Run b) : ∃ d, Roots x d := by
  have state := x.mapped.toSettled
  have base := ready state x.clean
  obtain ⟨bodies,nodes,side,up,write,part,built,_⟩ := settled_built state
  obtain ⟨form,_,listed,single⟩ := settled_forest state base.known.ground.members
  obtain ⟨F,ok⟩ := loaded x
  let d : Forest x.first.program :=
    ⟨up,F,nodes,ok,by
      intro n here e es read parts
      obtain ⟨_,_,hit,list,once,all,_⟩ := part.node n here
      cases Option.some.inj (read.symm.trans hit)
      cases Option.some.inj (parts.symm.trans list)
      exact ⟨once,fun x mem => (all x mem).2⟩⟩
  obtain ⟨once,inside⟩ := (survey_step% priced_rows rows_once) (primary part ok) listed single
    (bodies := bodies) built form
  obtain ⟨_,start⟩ := state.start
  obtain ⟨same,_,_⟩ := begin_fields start
  have actions := RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  have ledger := SourceReachedSettlement.Marks.input_ledger actions state.input
  rw [← same] at ledger
  obtain ⟨w,paid,_⟩ := priced_rows part ledger.1 listed single built form
  refine ⟨d,once,?_,?_⟩
  · intro l mem n hit
    obtain ⟨⟨here,main⟩,i,byBody⟩ := inside n (List.mem_flatMap.mpr ⟨l,mem,hit⟩)
    obtain ⟨r,row,rfl⟩ := List.mem_map.mp hit
    exact ⟨fun _ => ⟨here,_,.start byBody⟩,main i byBody,⟨i,byBody⟩,_,finite (paid l mem r row)⟩
  have source : SourceSettling.Ready x.first.program b.scopes :=
    ⟨fun n ⟨l,mem,hit⟩ => base.known.uses l mem n hit,built.parts⟩
  obtain ⟨_,extend,detect,_⟩ := x.mapped.mapped
  have copies := Detection.from_empty d source
    (SourceScheduledRewriting.blank_map state.input start) extend (detect x.clean)
  rw [x.tables.1.program]
  exact ⟨copies.grow.trans ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,rfl,rfl⟩,
    copies.own,fun n z k deep out =>
    (copies.outputs n z k deep out).later (SourceLocating.Steady.refl _).origins
      ⟨List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,rfl,rfl⟩⟩

end RustM4.Configured.SourceWrittenSurvey
