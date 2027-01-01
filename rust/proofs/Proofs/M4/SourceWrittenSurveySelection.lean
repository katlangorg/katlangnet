import Proofs.M4.SourceWrittenSurveyReplay
import Proofs.M4.SourceFinalPlansCompleted
import Proofs.M4.SourceFinalPlansStart
import Proofs.M4.SourceSealingBegun

/-! Follow the order and the table sizes into the closing pass. Isolate
the actual call and the fields preserved from its return to the final
selection. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open SourceFinalSurvey
open SourceChoosing SourceSelecting SourceSealing SourceScheduledSettlement
open SourceReplaying (settled_paid source_settled_limits empty_fields)
open SourceScheduledRewriting (blank_map)
open SourceSettling (Placed)

structure Entered (s : scope.Scopes) (g : graph.Graph) (y : signature.System) : Prop where
  all : s.order.val ⊆ y.order.val
  once : y.order.val.Nodup
  sole : Inferring g y
  rows : y.rows.val.length = g.bodies.val.length
  uses : y.uses.val.length = g.nodes.val.length
  low : ∀ (i : graph.Instance) v, y.rows.val[i.val]? = some v → ∀ n ∈ v.val, n.val < g.nodes.val.length
  keys : y.signatures.val.length = g.bodies.val.length

variable {b : Analysis}

/-- Use the same startup bounds as `selected_tables`, retaining the
invariants on the order and the owners from the intermediate state. -/
private theorem choice {l : Loaded} {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
    {k : «structure».solve.Layers} {m u v : budget.Meter} {g h out : graph.Graph} {t : overlay.Map}
    {c c1 d e : signature.Selection} {y : signature.System}
    (state : Schedule.Mapped l a s f k m g t) (clean : m.failure = none)
    (start : signature.Selection.empty = .ok c)
    (one : signature.Selection.reopen c g = .ok c1)
    (two : signature.equations.System.analyze c1.system g s f m = .ok (y,h,u))
    (three : signature.Selection.prepare {c1 with system := y} = .ok d) (paid : u.failure = none)
    (select : signature.select.Selection.select d h s f t u = .ok (e,out,v))
    (covered : s.order.val ⊆ y.order.val) :
    Entered s out e.system ∧ (v.failure = none → Valid out s e.gates) := by
  have settled := state.toSettled
  have found := detected_of state clean
  obtain ⟨W,planted⟩ := (survey_step% selected_tables source_selection_rows) state clean
  obtain ⟨D,furnished⟩ := (survey_step% selected_tables source_selection_bodies) state clean
  obtain ⟨first,entered,regions⟩ := settled_paid settled clean
  obtain ⟨walks,sum⟩ := (survey_step% selected_tables source_detected_lists) state clean
  obtain ⟨storage,_⟩ := source_settled_limits _ _ _ _ _ _ settled
  have words := (survey_step% selected_tables source_detected_words) state clean
  have lists := ((survey_step% selected_tables source_detected_handles) state clean).patterns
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
    obtain ⟨ns,count,sources,stored⟩ := (survey_step% SourceReplaying.awaited spelled_words) sum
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
    refine ⟨ns,count,?_,fun v hit p inside =>
      ⟨fun n read => ⟨stored v hit p inside n read,?_⟩,(lists v hit p inside).2⟩⟩
    · intro x mem
      obtain ⟨v,hit,p,inside,n,read,rfl⟩ := sources x mem
      exact low v hit p inside n read
    · have := low v hit p inside n read
      omega
  have limit : m.max_storage.val ≤ 16777216 := by rw [storage]; exact (opened_meter entry first).1
  obtain ⟨_,_,_,_,equations,_⟩ := empty_fields start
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
    ((survey_step% selected_tables source_selection_world) state clean) planted furnished (by omega)
    (detected_inside state clean).bodies
    ((survey_step% selected_tables source_scope_tree) state.toSettled clean) rest (by omega)
    (fun own alone _ => by have := total own alone; omega) (by rw [conflicts]; simp) (by rw [equations]; simp; omega)
    (by omega) shelf (by omega) (by omega) (by omega) clean (by omega)
    (counted_first state.toSettled found))
  cases Result.ok_injective (run'.symm.trans run)
  obtain ⟨own,begun⟩ := good paid
  obtain ⟨⟨_,_,_⟩,choose,picked⟩ := finishes (source_selected begun)
  cases Result.ok_injective (choose.symm.trans select)
  refine ⟨?_,Gates.picked begun select⟩
  have sys : d.system = y := ((survey_step% SourceSealing.source_begun_uses prepare_ran) three).1
  have frame := picked.chose.1
  refine ⟨?_,?_,?_,picked.good.system.rows,picked.good.system.uses,?_,picked.good.system.signatures⟩
  · rw [frame]
    change s.order.val ⊆ d.system.order.val
    rw [sys]
    exact covered
  · rw [frame]
    exact begun.once
  · intro i key
    unfold Keyed at key
    rw [frame] at key
    exact inferring_adds picked.adds begun.sole i key
  · intro i v read n mem
    obtain ⟨_,_,hit,_⟩ := (picked.filed i v read).1 n mem
    exact (List.getElem?_eq_some_iff.mp hit).choose

open SourceFinalPlans

private theorem first_zero {l : Loaded} {a : Analysis} {old root}
    (run : katlang_kernel.begin l = .ok (a,old,root)) : a.scopes.start = 0#usize := by
  unfold katlang_kernel.begin at run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,built,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact build_start built

/-- Selection after closing preserves the row vectors and both fields of
every use that the survey observes. -/
structure KeptRows (c d : signature.Selection) : Prop where
  alike : Alike c d
  rows : d.system.rows = c.system.rows
  order : d.system.order = c.system.order
  earlier : d.system.earlier = c.system.earlier

theorem closing_cached (x : Run b) :
    ∃ c m d u, Entered b.scopes x.picked c.system ∧
      signature.equations.Selection.close c x.picked b.scopes b.facts x.map m = .ok (d,u) ∧
      u.failure = none ∧ KeptRows d b.selection ∧
      (m.failure = none → Valid x.picked b.scopes c.gates) := by
  obtain ⟨_,⟨_,entry⟩,settle⟩ := x.mapped.toSettled
  have start := (settle_start settle).trans (first_zero entry)
  obtain ⟨_,_,_,_,_,one,two,three,paid,select⟩ := x.select
  obtain ⟨picked,cache⟩ := choice x.mapped x.clean x.empty one two three paid select (analyzed_order x two paid)
  obtain ⟨equations,answers,plans⟩ := empty_selection x.empty
  have old := (source_begun equations answers plans one two three).kept
    (select_kept _ _ _ _ _ _ _ select)
  have clean := (Applied.all x.rewrite x.complete).2.1
  have run := x.prepare
  unfold signature.prepare_rewrite at run
  obtain ⟨⟨lifted,h,c1,m1⟩,replay,run⟩ := returned run
  obtain ⟨⟨c2,m2⟩,close,run⟩ := returned run
  obtain ⟨⟨c3,m3⟩,finishSeal,run⟩ := returned run
  obtain ⟨⟨c4,m4⟩,mark,run⟩ := returned run
  have rest : h = x.picked ∧ x.finished = {c4 with bundles := x.finished.bundles} ∧ m4.failure = none := by
    simp only [uncurry_apply_pair] at run
    split at run
    · split at run
      · rename_i live
        obtain ⟨⟨_,_⟩,arrange,run⟩ := returned run
        cases Result.ok_injective run
        refine ⟨rfl,arrange_same arrange,?_⟩
        cases fail : m4.failure with
        | none => rfl
        | some _ => simp [core.option.Option.is_none,fail] at live
      cases Result.ok_injective run
      exact ⟨rfl,rfl,clean⟩
    cases Result.ok_injective run
    exact ⟨rfl,rfl,clean⟩
  obtain ⟨rfl,last,clear⟩ := rest
  have same : c1.system = x.choice.system := by
    obtain ⟨p,_⟩ := (survey_step% Run.replayed_heads replay_fields) replay
    exact p
  have next := resolved_adds replay
  have initial : Entered b.scopes x.picked c1.system := by
    rw [same]
    refine ⟨picked.all,picked.once,inferring_adds next picked.sole,?_,?_,?_,?_⟩
    · rw [next.program]; exact picked.rows
    · rw [next.program]; exact picked.uses
    · rw [next.program]; exact picked.low
    · rw [next.program]; exact picked.keys
  have begun : SourceFinalPlans.Begun b.scopes c2 := (old.kept (resolve_kept _ _ _ _ _ _ replay)).kept
    (close_kept _ _ _ _ _ _ _ close)
  have good := marked_clean mark clear
  obtain ⟨_,built⟩ := sealed_ready finishSeal good start (by rw [begun.plans]; exact Nat.zero_le _)
    begun.sound begun.answers begun.located
  have flags := marked_flags mark
  refine ⟨_,_,_,_,initial,close,?_,?_,?_⟩
  · unfold signature.seal.Selection.seal at finishSeal
    dsimp only at finishSeal
    cases fail : m2.failure with
    | none => rfl
    | some _ =>
      simp only [fail,core.option.Option.is_some] at finishSeal
      cases Result.ok_injective finishSeal
      exact fail.symm.trans good
  · rw [x.result,last]
    refine ⟨(sealed_alike built start).trans ((flagged_alike flags).trans
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩),?_,?_,?_⟩ <;> rw [flags.1,built.2.1]
  · intro paid
    obtain ⟨gates,before⟩ := Gates.replay replay
    rw [gates]
    exact (cache (before paid)).after next.patterns

end RustM4.Configured.SourceWrittenSurvey
