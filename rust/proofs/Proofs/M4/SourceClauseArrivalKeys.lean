import Proofs.M4.SourceClauseArrivalAnswers
import Proofs.M4.SourceKeepingDetect
import Proofs.M4.SourceFinalPlans

/-! Before replay each equation still uses its inferred body's head. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open SourceFinalSurvey
open SourceSettling (Placed)
open Aeneas Result RustM2
open SourceChoosing SourceSelecting SourceSealing SourceScheduledSettlement
open SourceReplaying (settled_paid source_settled_limits empty_fields)
open SourceScheduledRewriting (blank_map)

theorem registered {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m u v : budget.Meter} {g h out : graph.Graph} {t : overlay.Map}
    {c c1 d e : signature.Selection} {y : signature.System}
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none)
    (start : signature.Selection.empty = .ok c)
    (one : signature.Selection.reopen c g = .ok c1)
    (two : signature.equations.System.analyze c1.system g s f m = .ok (y,h,u))
    (three : signature.Selection.prepare {c1 with system := y} = .ok d) (paid : u.failure = none)
    (select : signature.select.Selection.select d h s f t u = .ok (e,out,v)) :
    Registered out e.system ∧
      (∀ r ∈ d.system.equations.val, Owning h r) ∧ Adds g h := by
  have settled := state.toSettled
  have found := detected_of state clean
  obtain ⟨W,planted⟩ := (prior% SourceFinalSurveyReturned Configured.SourceFinalSurvey.source_selection_rows) state clean
  obtain ⟨D,furnished⟩ := (prior% SourceFinalSurveyReturned Configured.SourceFinalSurvey.source_selection_bodies) state clean
  obtain ⟨first,entered,regions⟩ := settled_paid settled clean
  obtain ⟨walks,sum⟩ := (prior% SourceFinalSurveyReturned Configured.SourceFinalSurvey.source_detected_lists) state clean
  obtain ⟨storage,_⟩ := source_settled_limits _ _ _ _ _ _ settled
  have words := (prior% SourceFinalSurveyReturned Configured.SourceFinalSurvey.source_detected_words) state clean
  have lists := ((prior% SourceFinalSurveyReturned Configured.SourceFinalSurvey.source_detected_handles) state clean).patterns
  have base := ready settled clean
  have units := base.counts.1
  unfold HostRules.nodeUnits at units
  obtain ⟨input,⟨old,entry⟩,_⟩ := settled
  have size : g.patterns.val.length ≤ 33554432 := by
    obtain ⟨_,x,extend,detect,_⟩ := state
    obtain ⟨⟨_,_⟩,run,_,_,lists⟩ := finishes (base.detects (N := Usize.max + 1) (blank_map input entry) extend
      fun _ _ n o _ => Nat.lt_succ_of_le (by scalar_tac))
    cases Result.ok_injective (run.symm.trans (detect clean))
    have := lists.room
    omega
  have large : 4294967295 ≤ Usize.max := RustM3.spaceForSource
  have shelf : Shelf g 134217728 150994944 := by
    refine ⟨walks,?_⟩
    obtain ⟨ns,count,sources,stored⟩ := (prior% SourceReplayingBegin Configured.SourceReplaying.spelled_words) sum
    have low : ∀ v ∈ g.patterns.val, ∀ p ∈ v.val, ∀ n, spelled p = some n →
        n.val < g.names.words.val.length := by
      intro v hit p inside n read
      have good := (lists v hit p inside).1
      unfold spelled at read
      cases kind : p.kind <;> rw [kind] at read good <;> dsimp only at read good
      · cases read; exact good
      all_goals first
        | (cases read; exact good)
        | cases read
    refine ⟨ns,count,?_,fun v hit p inside => ⟨fun n read => ⟨stored v hit p inside n read,?_⟩,(lists v hit p inside).2⟩⟩
    · intro x mem
      obtain ⟨v,hit,p,inside,n,read,rfl⟩ := sources x mem
      exact low v hit p inside n read
    · have := low v hit p inside n read
      omega
  have limit : m.max_storage.val ≤ 16777216 := by rw [storage]; exact (opened_meter entry first).1
  obtain ⟨_,_,_,plans,equations,uses⟩ := empty_fields start
  have rest : Rested g t (Placed s) W c 0 0 := source_selection_rested start
  have run : starting c g s f m = .ok (d,h,u) := by
    unfold starting
    rw [one,bind_ok,two,bind_ok]
    simp only [uncurry_apply_pair]
    rw [three,bind_ok]
  have total := planted.total
  have conflicts : c.system.conflicts.val = [] := by
    simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,catalog.Catalog.new,
      bind_ok] at start
    cases Result.ok_injective start
    simp
  obtain ⟨⟨d',h',u'⟩,run',adds,_,good,_⟩ := finishes (source_selection_begins (M := 402653184) (P := 52428800)
    ((prior% SourceFinalSurveyReturned Configured.SourceFinalSurvey.source_selection_world) state clean) planted furnished (by omega)
    (detected_inside state clean).bodies ((prior% SourceFinalSurveyReturned Configured.SourceFinalSurvey.source_scope_tree) state.toSettled clean) rest (by omega)
    (fun own alone _ => by have := total own alone; omega) (by rw [conflicts]; simp) (by rw [equations]; simp; omega)
    (by omega) shelf (by omega) (by omega) (by omega) clean (by omega)
    (counted_first state.toSettled found))
  cases Result.ok_injective (run'.symm.trans run)
  obtain ⟨own,begun⟩ := good paid
  obtain ⟨⟨_,_,_⟩,choose,picked⟩ := finishes (source_selected begun)
  cases Result.ok_injective (choose.symm.trans select)
  obtain ⟨_,_,known⟩ := source_begun_uses one two three
    (fun q mem => by rw [uses] at mem; simp at mem) (fun q mem => by rw [plans] at mem; simp at mem)
    ⟨by rw [equations]; simp,fun q mem => by rw [equations] at mem; simp at mem⟩ begun.once
    (fun i _ q mem => by rw [equations] at mem; simp at mem) begun.good
  exact ⟨SourceReplaying.registered_same (SourceReplaying.registered_adds known picked.adds)
    picked.chose.2,known.own,adds⟩

open SourceLocating SourceAdmission.SourceBranches

theorem naming {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m : budget.Meter} {g : graph.Graph} {t : overlay.Map}
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none) :
    ∀ x ∈ g.bodies.val, x.kind = .Inferred →
      ∃ v, g.patterns.val[x.parameters.val]? = some v ∧ ∀ p ∈ v.val, ∃ b, p.kind = .Bind b := by
  have facts := SourceFinalSurvey.detected_of state clean
  have input := state.toSettled.input
  have sound := Stock.input_sound Expansion.ParserJobs.source_parser_actions input
  obtain ⟨_,start⟩ := state.toSettled.start
  have same := (SourceScheduledSettlement.opened start).1
  rw [← same] at sound
  obtain ⟨_,x,_,detect,_⟩ := state
  have fits := (prior% SourceLocatingInferred Configured.SourceLocating.Inferring.detected) (detect clean)
    ⟨Nat.le_refl a.program.patterns.val.length,fun b hit free => .inl (sound.idle b hit free)⟩
  intro b hit free
  rcases fits.2 b hit free with zero | ⟨low,high⟩
  · obtain ⟨v,read,empty⟩ := sound.blank
    obtain ⟨rest,table⟩ := facts.patterns
    refine ⟨v,?_,by simp [empty]⟩
    rw [zero,← table,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
    exact read
  exact ⟨_,List.getElem?_eq_getElem high,
    facts.flat _ _ low (List.getElem?_eq_getElem high)⟩

theorem flat_own {b : Analysis} (x : Run b) :
    ∀ id ∈ x.choice.system.equations.val.map (·.own),
      ∃ v, x.ready.patterns.val[id.val]? = some v ∧ children v.val = [] := by
  obtain ⟨_,_,_,_,_,one,two,three,clean,select⟩ := x.select
  have known := (registered x.mapped x.clean x.empty one two three clean select).1
  have names := SourceReplaying.naming_adds (naming x.mapped x.clean) x.selected.1
  intro id hit
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨a,at_,kind,eq⟩ := known.own e mem
  obtain ⟨v,read,all⟩ := names _ (List.mem_of_getElem? at_) kind
  refine ⟨_,by rw [eq]; exact read,List.filterMap_eq_nil_iff.mpr fun p hp => ?_⟩
  obtain ⟨_,tag⟩ := all p hp
  simp [Patterns.child,tag]

end RustM4.Configured.SourceClauseArrival.Nesting
