import Proofs.Heap

/-! All plain parameters receive their source addresses, even beyond a collecting binding. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution

def Installs (s t : EvalState) (addr : Nat) : NeedSource Nat → Prop
  | .cell i => addr = i
  | .collector js =>
    s.needs.size ≤ addr ∧ t.needs[addr]? = some { suspension := .collector js }
  | .missing => False

variable {s t u : EvalState} {addr : Nat} {src : NeedSource Nat}

theorem Installs.after (h : Installs s t addr src) (k : Extends t u) : Installs s u addr src := by
  cases src with
  | collector _ => exact ⟨h.1,k.get h.2⟩
  | _ => exact h

theorem Installs.before (h : Installs t u addr src) (k : Extends s t) : Installs s u addr src := by
  cases src with
  | collector _ => exact ⟨Nat.le_trans k.size h.1,h.2⟩
  | _ => exact h

theorem install (s : EvalState) (h : src ≠ .missing) :
    ∃ a t, (needSourceAddress src).runState s = (.ok a,t) ∧ Silent s t ∧ Installs s t a src := by
  cases src with
  | cell i => exact ⟨i,s,rfl,.refl s,rfl⟩
  | collector js =>
    exact ⟨_,_,allocation _ _,silent_alloc _ _,Nat.le_refl _,allocate_get _ _⟩
  | missing => exact False.elim (h rfl)

theorem rebind (ns : NeedEnv) (n k : Ident) (a : Nat) :
    lookupAssoc k (ns.rebind n a) = if k = n then some a else lookupAssoc k ns := by
  induction ns with
  | nil => simp [NeedEnv.rebind,lookupAssoc]
  | cons pair rest ih =>
    obtain ⟨m,b⟩ := pair
    by_cases h : m = n
    · subst m
      simp only [NeedEnv.rebind,List.filter_cons,bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte,lookupAssoc] at *
      rw [ih]
      split <;> simp_all
    · simp [NeedEnv.rebind,lookupAssoc,h] at ih ⊢
      by_cases k' : k = m
      · subst k; simp [h]
      · simp [k',ih]

def Represents (s t : EvalState) (ns : List Ident) (srcs : List (NeedSource Nat))
    (bound : NeedEnv) : Prop :=
  ∀ n ∈ ns, ∀ source, srcs[ns.idxOf n]? = some source →
    ∃ a, lookupAssoc n bound = some a ∧ Installs s t a source

theorem plain (s : EvalState) (ns : List Ident) (srcs : List (NeedSource Nat))
    (acc : NeedBindState) (unique : ns.Nodup) (len : srcs.length = ns.length)
    (all : .missing ∉ srcs) :
    ∃ out t, (plainNeedBinding ns srcs acc).runState s = (.ok (some out),t) ∧ Silent s t ∧
      (∀ k ∉ ns, lookupAssoc k out.bound = lookupAssoc k acc.bound) ∧
      Represents s t ns srcs out.bound := by
  induction ns generalizing s srcs acc with
  | nil => exact ⟨acc,s,rfl,.refl s,fun _ _ => rfl,by simp [Represents]⟩
  | cons n rest ih =>
    cases srcs with
    | nil => simp at len
    | cons src xs =>
      simp only [List.mem_cons,not_or] at all
      have ⟨fresh,uniq⟩ := List.nodup_cons.mp unique
      obtain ⟨a,u,get,extend,installed⟩ := install s (Ne.symm all.1)
      obtain ⟨out,t,run,silent,prior,now⟩ := ih u xs (acc.withPlain n a) uniq
        (by simpa using len) all.2
      refine ⟨out,t,?_,extend.trans silent,?_,?_⟩
      · rw [plainNeedBinding]
        simp only [List.headD_cons,List.tail_cons,bind_value get]
        exact run
      · intro k absent
        simp only [List.mem_cons,not_or] at absent
        rw [prior _ absent.2,NeedBindState.withPlain,rebind]
        simp [absent.1]
      · intro k hk source atIndex
        rcases List.mem_cons.mp hk with eq|mem
        · subst k
          simp at atIndex
          subst source
          refine ⟨a,?_,installed.after silent.heap⟩
          rw [prior _ fresh,NeedBindState.withPlain,rebind]
          simp
        · have ne : n ≠ k := fun he => fresh (he ▸ mem)
          rw [List.idxOf_cons_ne rest ne,List.getElem?_cons_succ] at atIndex
          obtain ⟨i,look,hit⟩ := now k mem _ atIndex
          exact ⟨i,look,hit.before extend.heap⟩

namespace Invocation

variable (w : Invocation)

def ns := names w.text w.app.parameters.val

theorem plain_names : w.ps.map NeedPattern.plainName? = w.ns.map some := by
  simp [ps,ns,patterns,names,Function.comp_def,NeedPattern.plainName?]

theorem once : needRepeatedNames w.ps = [] := by
  have eq : w.ps.flatMap NeedPattern.names = w.ns := by
    unfold ps ns patterns names
    induction w.app.parameters.val with
    | nil => rfl
    | cons hd tl ih => simp only [List.map_cons,List.flatMap_cons,NeedPattern.names,ih]; rfl
  unfold needRepeatedNames
  rw [eq]
  apply List.filter_eq_nil_iff.mpr
  intro n _
  have lim : w.ns.count n ≤ 1 := List.nodup_iff_count_le_one.mp w.unique n
  rw [List.count_eq_length_filter] at lim
  simpa only [decide_eq_true_eq,gt_iff_lt,not_lt] using lim

theorem user_head (cells : List Nat) :
    EvalBody.bindUserHead evalUnbounded w.ps cells =
      bindNeedPatterns (EvalRec.bindingChannels evalUnbounded) w.ps cells := by
  have eq : unpackingHead? w.ps cells = none := by
    unfold ps patterns
    cases w.app.parameters.val <;> rfl
  rw [EvalBody.bindUserHead,EvalBody.unpackedHead,eq]
  rfl

theorem bind_rejected (s : EvalState) (cells : List Nat)
    (h : needAcceptsCardinality w.ps cells.length = false) :
    (EvalBody.bindUserHead evalUnbounded w.ps cells).runState s =
      (.error (.arityMismatch w.minimum cells.length),s) := by
  rw [w.user_head]
  exact call_binder_rejects_unaccepted_supply_before_any_effect _ _ _ h _

theorem bind_accepted (s : EvalState) (cells : List Nat)
    (h : needAcceptsCardinality w.ps cells.length = true) :
    ∃ b t, (EvalBody.bindUserHead evalUnbounded w.ps cells).runState s = (.ok (some b),t) ∧
      Silent s t ∧ Represents s t w.ns (needLevelSources w.ps cells) b := by
  obtain ⟨_,present⟩ := need_level_sources_conserve_the_supply w.ps cells w.valid h
  have len : (needLevelSources w.ps cells).length = w.ns.length := by
    rw [need_level_sources_length]
    simp [ps,ns,patterns,names]
  obtain ⟨out,t,run,silent,_,bound⟩ := plain s w.ns _ {} w.unique len present
  refine ⟨out.bound,t,?_,silent,bound⟩
  rw [w.user_head,BinderCore.bindNeedPatterns_eq,BinderCore.bindNeedLevel_eq,
    BinderCore.needCardinalityGate_eq,w.once,
    plain_patterns_bind_without_any_channel _ _ _ w.plain_names [] (by simp)]
  simp only [h, Bool.not_true, Bool.false_eq_true,↓reduceIte,bind_value run]
  rfl

end Invocation

end Execution
end RustM2
