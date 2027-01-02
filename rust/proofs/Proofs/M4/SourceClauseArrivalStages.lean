import Proofs.M4.SourceClauseArrivalKeys

/-! Link the selection phases to this very first analysis and its plans. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open SourceFinalSurvey SourceRecording SourceAdmission.SourceBranches

theorem stages {a b : Analysis} {l : Loaded} (input : Schedule.Input l) {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) (step : resolve a l.root = .ok b)
    (trace : Applied.Resolution a b) (active : b.rewrites.complete = true)
    (empty : signature.Selection.empty = .ok a.selection) :
    ∃ x : Run b, x.loaded = l ∧ x.first = a ∧
      signature.complete x.detected b.scopes b.facts x.map a.selection x.meter =
        .ok (x.picked,b.selection,x.charged) := by
  obtain ⟨_,k,m,t,g,h,n,x,settle,extend,detect,call,applyStep⟩ :=
    Applied.rewrite_route step (Applied.initial_selection empty) active
  have done := trace.finished
  have accepted := trace.accepted
  have done' := call
  unfold signature.complete at call
  obtain ⟨c,one,call⟩ := returned call
  have idle := (SourceReplaying.reopened_fields one).2.2.2.1
  rw [trace.settled,ite_eq_left rfl] at call
  dsimp only at call
  split at call
  · have eq := congrArg (fun z => z.2.1.finished) (Result.ok_injective call)
    exact absurd (eq.symm.trans idle) (by rw [done]; decide)
  next ok =>
  have clean : m.failure = none := by
    cases bad : m.failure with
    | none => rfl
    | some _ => simp [core.option.Option.is_some,bad] at ok
  have mapped : Schedule.Mapped l a b.scopes b.facts k m g t :=
    ⟨⟨input,⟨_,start⟩,settle⟩,x,extend,fun _ => detect,fun bad => (bad clean).elim⟩
  obtain ⟨⟨y,g1,m1⟩,two,call⟩ := returned call
  obtain ⟨d,three,call⟩ := returned call
  obtain ⟨⟨p,z,u⟩,phase,last⟩ := returned call
  obtain ⟨rfl,same⟩ := Prod.mk.inj (Result.ok_injective last)
  obtain ⟨result,rfl⟩ := Prod.mk.inj same
  rw [← result] at done accepted
  have clear : u.failure = none := by
    cases bad : u.failure with
    | none => rfl
    | some _ => simp [core.option.Option.is_none,bad] at done
  have final : b.selection = {z with finished := true} := by
    rw [← result,clear]; rfl
  split at phase
  swap
  · rename_i off
    cases Result.ok_injective phase
    simp [core.option.Option.is_none,clear] at off
  rename_i on
  have fresh : m1.failure = none := by
    cases bad : m1.failure with
    | none => rfl
    | some _ => simp [core.option.Option.is_none,bad] at on
  obtain ⟨⟨e,g2,m2⟩,select,phase⟩ := returned phase
  obtain ⟨flag,asked,phase⟩ := returned phase
  cases flag with
  | true =>
    simp only [↓reduceIte] at phase
    cases Result.ok_injective phase
    rw [Lifting.refusal_range] at asked
    have barred : Lifting.blocked z 0#usize = true := Result.ok_injective asked
    exact absurd barred (by rw [show Lifting.blocked z 0#usize = false from accepted]; decide)
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at phase
    split at phase
    · exact ⟨⟨l,a,k,m,g,t,g2,e,m2,p,z,u,mapped,empty,clean,
        ⟨c,y,g1,m1,d,one,two,three,fresh,select⟩,phase,final,active,applyStep⟩,rfl,rfl,done'⟩
    rename_i failed
    cases Result.ok_injective phase
    simp [core.option.Option.is_none,clear] at failed

theorem staged {b : Analysis} (x : Run b)
    (choose : signature.complete x.detected b.scopes b.facts x.map x.first.selection x.meter =
      .ok (x.picked,b.selection,x.charged)) :
    b.program.patterns = x.picked.patterns ∧
    ∀ (i : Nat) (y z : graph.Algorithm), x.detected.bodies.val[i]? = some y → b.program.bodies.val[i]? = some z →
      z.parameters = y.parameters ∨ ∃ p ∈ b.selection.plans.val, p.parameters = z.parameters := by
  obtain ⟨_,_,_,_,_,_,_,steps,_⟩ := Applied.all x.rewrite x.complete
  have keep := (prior% SourceFinalPlans Configured.SourceFinalPlans.process_lists) steps
  obtain ⟨nodes,rows,_,filled⟩ := SourceEntering.selection_same choose
    ((prior% SourceEnteringTables Configured.SourceEntering.empty_rows) x.empty)
  have old := x.mapped.toSettled
  have det := detected_of x.mapped x.clean
  have P : Sited (fun _ => False) x.picked.nodes.val.length Shut x.picked x.map := by
    refine ⟨le_rfl,nofun,nofun,fun n p read => ⟨nofun,fun late => ?_⟩⟩
    have low := (List.getElem?_eq_some_iff.mp read).choose
    rw [det.places,← nodes] at low
    omega
  obtain ⟨_,started⟩ := old.start
  obtain ⟨⟨v,read,empty⟩,_⟩ := loaded_empty old.input
  rw [← (SourceScheduledSettlement.opened started).1] at read
  have zero : Row (fun _ => False) x.picked.nodes.val.length Shut x.picked 0#usize :=
    ⟨not_false,v,by rw [rows]; exact Clauses.CopyWalk.at_old det.rows read,by rw [empty]; nofun⟩
  have out := applied_pass (Q := fun id => ∃ p ∈ b.selection.plans.val, p.parameters = id)
    P zero (fun _ _ => by rw [nodes]; exact filled) (fun _ p hit => ⟨p,hit,rfl⟩) x.rewrite
  refine ⟨keep,fun i y z get hit => out.lists i y z ?_ hit⟩
  rw [x.tables.1.program]
  exact get

end RustM4.Configured.SourceClauseArrival.Nesting
