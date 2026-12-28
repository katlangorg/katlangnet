import Relations.M4.Selected
import Proofs.M4.Sealed
import Proofs.M4.Meter
import Proofs.M4.RegionGate

/-! The plan prefix belongs to earlier selections. New entries start at
that prefix length and follow the equation and answer order. A refused
region or absent answer retains the equation's own parameters. -/

namespace RustM4.Lifting

open Aeneas.Std katlang_kernel RustM2

variable {s : signature.Selection} {g : graph.Graph} {m : budget.Meter} {env : scope.Scopes}

private theorem stable (p : Vec Plan) (rs : List signature.Read) (seen : List graph.Instance) :
    targets {s with plans := p} g rs seen = targets s g rs seen := by
  induction rs generalizing seen with
  | nil => rfl
  | cons r rs ih =>
    simp only [targets,ih]
    rfl

private theorem build (valid : Ready s g env) {i : Usize} {eqs answers}
    (es : s.system.equations.val.drop i.val = eqs)
    (chosen : s.answers.val.drop i.val = answers)
    {p : Vec Plan} (pos : p.val.length = i.val)
    (clean : m.failure = none)
    (room : m.storage.val + (eqs.map (capacity g s)).sum ≤ m.max_storage.val) :
    ∃ t b ps, signature.seal.Selection.seal_loop s.finished s.system p s.forms s.bundles
        s.gates s.cycles s.answers s.refusals s.ranges s.rounds s.classifications s.interrupted g env m i = .ok (t,b) ∧
      b.failure = none ∧ b.storage.val = m.storage.val + (eqs.map (capacity g s)).sum ∧
      t.plans.val = p.val ++ ps ∧ Plans s g env eqs answers ps ∧
      SealedFrom {s with plans := t.plans} t g env.start.val := by
  have length : eqs.length = answers.length := by simp [←es,←chosen,valid.size]
  induction eqs generalizing i p m answers with
  | nil =>
    have zero := List.eq_nil_of_length_eq_zero length.symm
    cases zero
    obtain ⟨t,uses,keep⟩ := uses_from (s := {s with plans := p}) (g := g) valid.uses env.start
    have same : t.plans = p := congrArg signature.Selection.plans keep.1
    have endAt := List.getElem?_eq_none (List.drop_eq_nil_iff.mp chosen)
    refine ⟨t,m,[],?_,clean,by simp,by simp [same],.empty,by rwa [same]⟩
    rw [signature.seal.Selection.seal_loop]
    simp [fetch,endAt]
    rw [uses,bind_ok]
  | cons e eqs ih =>
    cases answers with
    | nil => simp at length
    | cons a answers =>
      obtain ⟨read,rest⟩ := advance s.system.equations es
      obtain ⟨answer,tail⟩ := advance s.answers chosen
      obtain ⟨level,whereAt⟩ := valid.located _ (List.mem_of_getElem? read)
      let params := match a with
        | none => e.own
        | some z => if blocked s level.region then e.own else z.patterns
      have choice : Parameters s env e a params := by
        cases a with
        | none => exact .absent
        | some _ => exact .answer whereAt
      have stored : signature.System.equation s.system i = .ok e := by
        simp [signature.System.equation,fetch,read]
      have owner : scope.Scopes.level env e.owner = .ok level := by
        simp [scope.Scopes.level,fetch,whereAt]
      have denial : signature.Selection.refused {s with plans := p} level.region =
          .ok (blocked s level.region) := refusal_range _ _
      obtain ⟨d,get,list⟩ := plan (s := {s with plans := p}) (g := g) read
        (valid.reads _ (List.mem_of_getElem? read)) params
      rw [stable] at list
      simp only [List.map_cons,List.sum_cons] at room
      have amount : capacity g s e = d.val.length + 1 := by rw [capacity,list]
      have upper : m.max_storage.val ≤ Usize.max := by
        simp only [Usize.max,Usize.numBits]
        exact Nat.le_sub_one_of_lt m.max_storage.hBounds
      let price := core.num.Usize.saturating_add (alloc.vec.Vec.len d) 1#usize
      have size : price.val = capacity g s e := by
        unfold price
        rw [RustM3.add_val _ _ (by simp; omega)]
        simp [amount]
      obtain ⟨b,allocate,ready,spent,keep,_⟩ :=
        Resources.fits (amount := price) clean (by omega)
      have bound := (List.getElem?_eq_some_iff.mp answer).choose.trans_le s.answers.property
      let newPlan : Plan := ⟨e.own,params,d⟩
      obtain ⟨updated,push,append⟩ := RustM2.push p newPlan (by omega)
      have place : updated.val.length = (core.num.Usize.saturating_add i 1#usize).val := by
        simp [append,pos,RustM3.add_val i 1#usize (by simp; omega)]
      obtain ⟨t,out,ps,run,clear,usage,order,built,done⟩ :=
        ih rest tail place ready (by rw [keep]; omega) (by simpa using length)
      refine ⟨t,out,newPlan::ps,?_,clear,?_,by simpa [append] using order,
        .step choice list built,done⟩
      · rw [signature.seal.Selection.seal_loop]
        unfold price at allocate
        unfold newPlan at push
        simp [fetch,answer,stored]
        cases a <;> cases b : blocked s level.region <;>
          simp [owner,params,denial,b] at get push ⊢
        all_goals rw [get,bind_ok]
        all_goals simp [lift,allocate,push,run]
      simp only [List.map_cons,List.sum_cons]
      omega

theorem selected (valid : Ready s g env) (clean : m.failure = none)
    (room : m.storage.val + ((pending s).map (capacity g s)).sum ≤ m.max_storage.val) :
    ∃ t b, signature.seal.Selection.seal s g env m = .ok (t,b) ∧ b.failure = none ∧
      Prepared s t g env ∧
      b.storage.val = m.storage.val + ((pending s).map (capacity g s)).sum := by
  obtain ⟨t,b,ps,run,ok,total,arr,built,done⟩ := build valid (i := alloc.vec.Vec.len s.plans)
    (p := s.plans) (eqs := pending s) (answers := s.answers.val.drop s.plans.val.length)
    rfl rfl rfl clean room
  exact ⟨t,b,by simp [signature.seal.Selection.seal,clean,core.option.Option.is_some,run],ok,
    ⟨⟨ps,arr,built⟩,done⟩,total⟩

theorem failed_seal (s : signature.Selection) (g : graph.Graph) (env : scope.Scopes)
    (m : budget.Meter) (stop : m.failure ≠ none) :
    signature.seal.Selection.seal s g env m = .ok (s,m) := by
  cases fail : m.failure with
  | none => exact (stop fail).elim
  | some => simp [signature.seal.Selection.seal,fail,core.option.Option.is_some]

end RustM4.Lifting
