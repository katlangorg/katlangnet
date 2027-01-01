import Proofs.M4.SourceSettlingRows
import Proofs.M4.SourceChoosingTour
import Proofs.M4.SourceScheduledChecksArms

/-! What the walk of the selection finds in every body. The trees of all bodies
together take at most `2 ^ 30` steps. The fixed steps, the declared members and
the opened blocks are paid by the stored bodies, members and expressions. -/

namespace RustM4.Configured.SourceSettling

open Aeneas Aeneas.Std Result katlang_kernel Ownership RustM2
open SourceScheduledResolution (NarrowRoom FallbackRoom)
open SourceScheduledRewriting (ready distinct_sum)
open SourceScheduledSettlement (finishes iter_runs)
open SourceChoosing (World Planted Furnished)

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude} {root : Option graph.Instance}

private theorem same_occurrences {xs ys : List scope.Level}
    (flags : List.Forall₂ (fun old now : scope.Level =>
      now = {old with
        reaches := now.reaches
        opens_module := now.opens_module
        fixed_list := now.fixed_list}) xs ys) :
    ys.map occurrences = xs.map occurrences := by
  induction flags with
  | nil => rfl
  | cons eq _ ih => rw [List.map_cons,List.map_cons,eq,ih]; rfl

/-- Each recorded expression fills one place of its own. -/
private theorem origin_uses (origin : Completion.ScopeOrigins g p root s) :
    total occurrences s.levels.val ≤ g.nodes.val.length := by
  obtain ⟨_,_,u,t,data,start,_,_,_,history,_,_,_,_,_,_,_,flags⟩ := origin
  have census : Census g t := by
    cases root with
    | none =>
      change t = u at history
      rw [history]
      exact start.census
    | some i =>
      obtain ⟨_,_,trace⟩ := history
      exact trace.census start.census
  unfold total
  rw [same_occurrences flags]
  exact (Nat.le_add_right _ _).trans_eq census.visits

/-- The same count after the settlement. -/
theorem settled_uses {l : Loaded} {a : Analysis} {s f k m} (state : Schedule.Settled l a s f k m) :
    total occurrences s.levels.val ≤ a.program.nodes.val.length := by
  have actions := RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  obtain ⟨input,⟨old,start⟩,run⟩ := state
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨same,_,_⟩ := begin_fields start
  have kept := Settlement.tracks run
  have eq := congrArg (List.map occurrences) kept.levels
  simp only [List.map_map] at eq
  change s.levels.val.map occurrences = a.scopes.levels.val.map occurrences at eq
  unfold total
  rw [eq,same]
  exact origin_uses first.owners

private theorem named_runs (bodies : ∀ p ∈ g.members.val, p.body.val < g.bodies.val.length) :
    ∀ (xs : List graph.Member) it (out : alloc.vec.Vec scope.Inner), Rest it xs →
      (∀ m ∈ xs, m.val < g.members.val.length) → out.val.length + xs.length ≤ Usize.max →
      (∀ x ∈ out.val, x.body.val < g.bodies.val.length) →
      ∃ v, scope.named_loop it g out = .ok v ∧ v.val.length ≤ out.val.length + xs.length ∧
        ∀ x ∈ v.val, x.body.val < g.bodies.val.length := by
  intro xs
  induction xs with
  | nil =>
    intro it out rest _ _ low
    rw [scope.named_loop.eq_def,exhausted rest,bind_ok]
    exact ⟨out,rfl,Nat.le_add_right _ _,low⟩
  | cons m xs ih =>
    intro it out rest members room low
    obtain ⟨jt,get,later⟩ := more rest
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp members
    obtain ⟨q,known⟩ : ∃ q, g.members.val[m.val]? = some q := ⟨_,List.getElem?_eq_getElem here⟩
    have inside := bodies q (List.mem_of_getElem? known)
    obtain ⟨c,found⟩ : ∃ c, g.bodies.val[q.body.val]? = some c :=
      ⟨_,List.getElem?_eq_getElem inside⟩
    simp only [List.length_cons] at room
    rw [scope.named_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    rw [(Admit.property_iff ..).mpr known,bind_ok,(Admit.body_iff ..).mpr found,bind_ok]
    have skip : ∃ v, scope.named_loop jt g out = .ok v ∧
        v.val.length ≤ out.val.length + (m :: xs).length ∧
        ∀ x ∈ v.val, x.body.val < g.bodies.val.length := by
      obtain ⟨v,run,size,ok⟩ := ih jt out later rest (by omega) low
      exact ⟨v,run,by simp only [List.length_cons]; omega,ok⟩
    have keep : ∃ v, (do
          let found1 ← alloc.vec.Vec.push out ({body := q.body, site := q.site} : scope.Inner)
          scope.named_loop jt g found1 : Result (alloc.vec.Vec scope.Inner)) = .ok v ∧
        v.val.length ≤ out.val.length + (m :: xs).length ∧
        ∀ x ∈ v.val, x.body.val < g.bodies.val.length := by
      obtain ⟨w,put,same⟩ := RustM2.push out ({body := q.body, site := q.site} : scope.Inner)
        (by omega)
      rw [put,bind_ok]
      obtain ⟨v,run,size,ok⟩ := ih jt w later rest
        (by rw [same,List.length_append,List.length_singleton]; omega) (by
          intro x hit
          rw [same,List.mem_append,List.mem_singleton] at hit
          rcases hit with old | rfl
          · exact low x old
          · exact inside)
      rw [same,List.length_append,List.length_singleton] at size
      exact ⟨v,run,by simp only [List.length_cons]; omega,ok⟩
    cases c.assignment with
    | none =>
      simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
      exact keep
    | some d =>
      cases d <;> simp only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] <;>
        first | exact skip | exact keep

private theorem arms_runs : ∀ (xs : List graph.Arm) it (out : alloc.vec.Vec scope.Inner),
    Rest it xs → (∀ b ∈ xs, b.body.val < g.bodies.val.length) →
      out.val.length + xs.length ≤ Usize.max →
      (∀ x ∈ out.val, x.body.val < g.bodies.val.length) →
      ∃ v, scope.declared_loop it out = .ok v ∧ v.val.length ≤ out.val.length + xs.length ∧
        ∀ x ∈ v.val, x.body.val < g.bodies.val.length := by
  intro xs
  induction xs with
  | nil =>
    intro it out rest _ _ low
    rw [scope.declared_loop.eq_def,exhausted rest,bind_ok]
    exact ⟨out,rfl,Nat.le_add_right _ _,low⟩
  | cons b xs ih =>
    intro it out rest arms room low
    obtain ⟨jt,get,later⟩ := more rest
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp arms
    simp only [List.length_cons] at room
    rw [scope.declared_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    obtain ⟨w,put,same⟩ := RustM2.push out ({body := b.body, site := none} : scope.Inner)
      (by omega)
    rw [put,bind_ok]
    obtain ⟨v,run,size,ok⟩ := ih jt w later rest
      (by rw [same,List.length_append,List.length_singleton]; omega) (by
        intro x hit
        rw [same,List.mem_append,List.mem_singleton] at hit
        rcases hit with old | rfl
        · exact low x old
        · exact here)
    rw [same,List.length_append,List.length_singleton] at size
    exact ⟨v,run,by simp only [List.length_cons]; omega,ok⟩

/-- The declared bodies of one body: its members and its clauses. -/
private theorem declared_runs (bodies : ∀ p ∈ g.members.val, p.body.val < g.bodies.val.length)
    {i : graph.Instance} {a : graph.Algorithm} (read : g.bodies.val[i.val]? = some a)
    (members : ∀ m ∈ a.properties.val, m.val < g.members.val.length)
    (arms : ∀ b ∈ a.arms.val, b.body.val < g.bodies.val.length)
    (room : a.properties.val.length + a.arms.val.length ≤ Usize.max) :
    ∃ v, scope.declared g i = .ok v ∧
      v.val.length ≤ a.properties.val.length + a.arms.val.length ∧
      ∀ x ∈ v.val, x.body.val < g.bodies.val.length := by
  have body := (Admit.body_iff g i a).mpr read
  obtain ⟨it,first,rest⟩ := finishes (iter_runs a.properties)
  obtain ⟨jt,second,later⟩ := finishes (iter_runs a.arms)
  obtain ⟨v,run,size,ok⟩ := named_runs bodies _ it (alloc.vec.Vec.new scope.Inner) rest members
    (by simp) (by simp)
  obtain ⟨w,last,width,good⟩ := arms_runs _ jt v later arms (by simp at size; omega) ok
  refine ⟨w,?_,by simp at size; omega,good⟩
  unfold scope.declared scope.named
  simp only [body,bind_ok,first,run,second,last]

private theorem opened_runs : ∀ (xs : List graph.Node) it (out : alloc.vec.Vec scope.Inner),
    Rest it xs → (∀ n ∈ xs, ∃ e, g.nodes.val[n.val]? = some e ∧
      ∀ i, e.term = .Block i → i.val < g.bodies.val.length) →
      out.val.length + xs.length ≤ Usize.max →
      (∀ x ∈ out.val, x.body.val < g.bodies.val.length) →
      ∃ v, scope.Scopes.opened_loop it s g out = .ok v ∧
        v.val.length ≤ out.val.length + xs.length ∧
        ∀ x ∈ v.val, x.body.val < g.bodies.val.length := by
  intro xs
  induction xs with
  | nil =>
    intro it out rest _ _ low
    rw [scope.Scopes.opened_loop.eq_def,exhausted rest,bind_ok]
    exact ⟨out,rfl,Nat.le_add_right _ _,low⟩
  | cons n xs ih =>
    intro it out rest nodes room low
    obtain ⟨jt,get,later⟩ := more rest
    obtain ⟨⟨e,here,block⟩,rest⟩ := List.forall_mem_cons.mp nodes
    simp only [List.length_cons] at room
    have skip : ∃ v, scope.Scopes.opened_loop jt s g out = .ok v ∧
        v.val.length ≤ out.val.length + (n :: xs).length ∧
        ∀ x ∈ v.val, x.body.val < g.bodies.val.length := by
      obtain ⟨v,run,size,ok⟩ := ih jt out later rest (by omega) low
      exact ⟨v,run,by simp only [List.length_cons]; omega,ok⟩
    rw [scope.Scopes.opened_loop.eq_def,get,bind_ok,uncurry_apply_pair]
    dsimp only
    rw [(Admit.expr_iff ..).mpr here,bind_ok]
    cases form : e.term
    case Block i =>
      dsimp only
      have keep : ∃ v, (do
            let found1 ← alloc.vec.Vec.push out ({body := i, site := e.site} : scope.Inner)
            scope.Scopes.opened_loop jt s g found1 : Result (alloc.vec.Vec scope.Inner)) = .ok v ∧
          v.val.length ≤ out.val.length + (n :: xs).length ∧
          ∀ x ∈ v.val, x.body.val < g.bodies.val.length := by
        obtain ⟨w,put,same⟩ := RustM2.push out ({body := i, site := e.site} : scope.Inner)
          (by omega)
        rw [put,bind_ok]
        obtain ⟨v,run,size,ok⟩ := ih jt w later rest
          (by rw [same,List.length_append,List.length_singleton]; omega) (by
            intro x hit
            rw [same,List.mem_append,List.mem_singleton] at hit
            rcases hit with old | rfl
            · exact low x old
            · exact block i form)
        rw [same,List.length_append,List.length_singleton] at size
        exact ⟨v,run,by simp only [List.length_cons]; omega,ok⟩
      unfold scope.Scopes.site
      simp only [deref_val,fetch,bind_ok]
      rcases s.sites.val[n.val]? with _ | _ | r
      · simpa only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] using skip
      · simpa only [bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] using skip
      · cases flag : r.in_open
        · simpa only [flag,bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte] using skip
        · simpa only [flag,bind_ok,uncurry_apply_pair,↓reduceIte] using keep
    all_goals exact skip

/-- The declared bodies and the clauses of one body. -/
private def owned (a : graph.Algorithm) : Nat := a.properties.val.length + a.arms.val.length

/-- The walk of the selection finds everything stored, within one budget for all bodies. -/
theorem source_selection_bodies {l : Loaded} {a : Analysis} {f k m} {t : overlay.Map}
    (narrow : NarrowRoom) (few : FallbackRoom) (state : Schedule.Mapped l a s f k m g t)
    (clean : m.failure = none) : ∃ D, Furnished g s t (Placed s) D 1342177280 := by
  have actions := RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  have base := ready narrow few state.toSettled clean
  have under := detected_under narrow few state clean
  have inside := detected_inside narrow few state clean
  have world := source_selection_world narrow few state clean
  obtain ⟨W,trees,total⟩ := source_selection_rows narrow few state clean
  have uses := settled_uses state.toSettled
  obtain ⟨_,start⟩ := state.start
  obtain ⟨same,_,_⟩ := begin_fields start
  have units := base.counts.1
  unfold HostRules.nodeUnits at units
  have steady : Access.Placement.Stable l.program g := same ▸ under.stable
  have arms := SourceScheduledChecks.few_arms state.input steady
  have members := (Schedule.census actions state.input steady).1
  have count := under.count
  have same_members : g.members.val.length = a.program.members.val.length := by
    rw [under.stable.members]
  have large := RustM3.Driver.platform
  have both : (g.bodies.val.map owned).sum ≤ g.members.val.length + g.bodies.val.length := by
    have flat : ∀ bs : List graph.Algorithm, (bs.map owned).sum =
        (bs.flatMap (·.properties.val)).length + (bs.map fun a => a.arms.val.length).sum := by
      intro bs
      induction bs with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.map_cons,List.sum_cons,ih,List.flatMap_cons,List.length_append,owned]
        omega
    rw [flat]
    unfold SourceScheduledChecks.arms at arms
    unfold Admit.Walk.total at members
    omega
  let seen : graph.Instance → Nat := fun i => match s.levels.val[i.val]? with
    | some v => occurrences v
    | none => 0
  let held : graph.Instance → Nat := fun i => match g.bodies.val[i.val]? with
    | some b => owned b
    | none => 0
  refine ⟨fun i => 4 + seen i + held i + 8 * W i,fun i low => ?_,fun xs once inner => ?_⟩
  · obtain ⟨b,read⟩ : ∃ b, g.bodies.val[i.val]? = some b := ⟨_,List.getElem?_eq_getElem low⟩
    obtain ⟨v,level⟩ : ∃ v, s.levels.val[i.val]? = some v :=
      ⟨_,List.getElem?_eq_getElem (world.levels.symm ▸ low)⟩
    have stored := inside.bodies b (List.mem_of_getElem? read)
    have mem := List.mem_of_getElem? level
    have width : owned b ≤ g.members.val.length + g.bodies.val.length :=
      (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? read))).trans both
    obtain ⟨_,_,listed,_⟩ := settled_forest state.toSettled base.known.ground.members
    have listed := under.stable.listed listed
    obtain ⟨named,declare,few_named,low_named⟩ := declared_runs world.members read
      (fun q hit => by
        obtain ⟨_,at_,_⟩ := listed.2 i b read q hit
        exact (List.getElem?_eq_some_iff.mp at_).choose)
      (fun c hit => (stored.2.2.2.2.2 c hit).1) (by unfold owned at width; omega)
    obtain ⟨it,first,rest⟩ := finishes (iter_runs v.occurrences)
    obtain ⟨opened,run,few_opened,low_opened⟩ := opened_runs (s := s) _ it
      (alloc.vec.Vec.new scope.Inner) rest (fun n hit => by
        cases world.sources.walk n ⟨v,mem,hit⟩ with
        | intro read _ _ _ _ block => exact ⟨_,read,block⟩) (by simp) (by simp)
    obtain ⟨w,rows,sum⟩ := trees i v level
    refine ⟨named,opened,v,w,declare,?_,?_,level,rows,?_⟩
    · unfold scope.Scopes.opened
      simp only [(SourceScheduledTables.level_iff (s := s) (i := i) v).mpr level,bind_ok,first,run]
    · intro x hit
      rcases List.mem_append.mp hit with hit | hit
      · exact low_opened x hit
      · exact low_named x hit
    · simp only [seen,held,level,read]
      simp at few_opened
      unfold occurrences owned
      omega
  · have one : (xs.map seen).sum ≤ a.program.nodes.val.length :=
      distinct_levels s occurrences uses once
    have two := distinct_sum g.bodies.val owned once inner held
      (fun i _ b read => by simp only [held,read]; exact le_rfl)
    have three := total xs once
    have four := distinct_sum g.bodies.val (fun _ => 1) once inner (fun _ => 1)
      (fun _ _ _ _ => le_rfl)
    have split : ∀ ys : List graph.Instance,
        (ys.map fun i => 4 + seen i + held i + 8 * W i).sum =
          4 * (ys.map fun _ => 1).sum + (ys.map seen).sum + (ys.map held).sum +
            8 * (ys.map W).sum := by
      intro ys
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        simp only [List.map_cons,List.sum_cons,ih]
        omega
    rw [split]
    simp only [List.map_const',List.sum_replicate,smul_eq_mul,mul_one] at four ⊢
    omega

end RustM4.Configured.SourceSettling
