import Proofs.M4.Availability
import Proofs.M4.Patterns

namespace RustM4.Roles

open Aeneas.Std katlang_kernel Ownership RustM2

variable {g : graph.Graph} {s : scope.Scopes} {id : graph.Instance} {spell : Spell}
variable {levels : List KatLang.OwnerLevel} {c : walk.PatternWalk} {ps : List graph.Pattern}
variable {m : budget.Meter}

private def clear (spell : Spell) (levels : List KatLang.OwnerLevel) (ps : List graph.Pattern) :=
  ∀ n ∈ ps.filterMap Patterns.capture, absent spell levels n ≠ true

private theorem next (p : graph.Pattern) (n : graph.Name) (read : Patterns.capture p = some n) :
    clear spell levels (p :: ps) ↔ absent spell levels n ≠ true ∧ clear spell levels ps := by
  simp [clear,read]

private theorem plus {t u : budget.Meter} {k : Nat}
    (exactly : u = {m with reads := u.reads}) (count : u.reads.val = m.reads.val + 1)
    (space : m.reads.val < m.max_reads.val) (paid : Bill u t k) : Bill m t (k + 1) := by
  have cap : u.max_reads = m.max_reads := by rw [exactly]
  refine ⟨?_,?_,?_⟩
  · rw [paid.fixed,exactly]
  · rw [paid.count,cap,count]
    omega
  rw [paid.stop,cap,count]
  congr 1
  apply propext
  omega

private theorem visit_binder (clean : m.failure = none) (room : m.reads.val < m.max_reads.val) :
    ∃ u, budget.Meter.read m 1#usize = .ok (true,u) ∧ u.failure = none ∧
      u = {m with reads := u.reads} ∧ u.reads.val = m.reads.val + 1 := by
  have cap : m.max_reads.val ≤ Usize.max := by
    simp only [Usize.max,Usize.numBits]
    exact Nat.le_sub_one_of_lt m.max_reads.hBounds
  have one : (1#usize).val = 1 := rfl
  have enough : m.max_reads.val - m.reads.val ≠ 0 := by omega
  refine ⟨{m with reads := core.num.Usize.saturating_add m.reads 1#usize},?_,clean,rfl,
    RustM3.add_val _ _ (by omega)⟩
  simp [budget.Meter.read,lift,RustM3.sub_val,enough,core.option.Option.is_none,clean]

private theorem missing_loop (t : Tables s) (inj : Function.Injective spell)
    (parents : Parents s spell .Lexical (some id) levels)
    (walk : Patterns.Ready g c ps) (clean : m.failure = none) :
    ∃ b u, scope.Scopes.supplies_loop g s id m c = .ok (b,u) ∧
      Bill m u (inspections spell levels ps) ∧ (b = true ↔ u.failure = none ∧ clear spell levels ps) := by
  induction ps generalizing c m with
  | nil =>
    obtain ⟨_,get,_⟩ := Patterns.advance walk
    exact ⟨true,m,by rw [scope.Scopes.supplies_loop,get];simp,
      ⟨rfl,by simp [inspections],by simp [inspections,clean]⟩,by simp [clean,clear]⟩
  | cons p ps ih =>
    obtain ⟨d,get,tail⟩ := Patterns.advance walk
    have later : Patterns.Ready g d ps := tail
    rw [scope.Scopes.supplies_loop,get,bind_ok,uncurry_apply_pair]
    cases kind : p.kind with
    | Bind b =>
      have atName : Patterns.capture p = some b.name := by simp [Patterns.capture,kind]
      by_cases room : m.reads.val < m.max_reads.val
      · obtain ⟨u,read,live,eq,cost⟩ := visit_binder clean room
        obtain ⟨choice,selected,decided⟩ := lexical t inj parents b.name
        rw [next p b.name atName]
        have stopped (missing : absent spell levels b.name = true) :
            Bill m u (inspections spell levels (p :: ps)) := by
          simp only [inspections,atName,missing,↓reduceIte]
          exact ⟨by rw [eq],by omega,by rw [live,ite_eq_right (by omega)]⟩
        cases choice with
        | none =>
          have miss : absent spell levels b.name = true := decided.symm
          exact ⟨false,u,by simp [kind,read,selected],stopped miss,by simp [miss]⟩
        | some a =>
          cases a with
          | Property _ _ =>
            have miss : absent spell levels b.name = true := decided.symm
            exact ⟨false,u,by simp [kind,read,selected],stopped miss,by simp [miss]⟩
          | Parameter _ _ =>
            have found : absent spell levels b.name = false := decided.symm
            obtain ⟨bit,v,run,paid,ok⟩ := ih later live
            exact ⟨bit,v,by simp [kind,read,selected,run],
              by simpa [inspections,atName,found] using plus eq cost room paid,
              by simpa [found] using ok⟩
      · let u := {m with failure := some (.Reads m.max_reads)}
        have limit : m.max_reads.val - m.reads.val = 0 := by omega
        have refused : budget.Meter.read m 1#usize = .ok (false,u) := by
          simp [budget.Meter.read,lift,RustM3.sub_val,limit,budget.Meter.stop,
            core.option.Option.is_none,clean,u]
        have pos : 0 < inspections spell levels (p :: ps) := by
          cases h : absent spell levels b.name <;> simp [inspections,atName,h]
        exact ⟨false,u,by simp [kind,refused],⟨rfl,by simp [limit,u],by simp [limit,pos,u]⟩,by simp [u]⟩
    | Sequence _ | List _ | Unpack _ | Number _ | Text _ | Boolean _ =>
      simpa [inspections,clear,Patterns.capture,kind] using ih later clean

theorem missing {head : graph.Patterns}
    (t : Tables s) (inj : Function.Injective spell)
    (parents : Parents s spell .Lexical (some id) levels)
    (group : Group g head ps) (clean : m.failure = none) :
    ∃ b u, scope.Scopes.supplies s g id head m = .ok (b,u) ∧ Bill m u (inspections spell levels ps) ∧
      b = (u.failure.isNone && (lacking spell levels ps).isEmpty) := by
  obtain ⟨v,read,tree⟩ := group.located
  obtain ⟨c,start,walk⟩ := Patterns.start read tree
  obtain ⟨b,u,run,paid,ok⟩ := missing_loop t inj parents walk clean
  refine ⟨b,u,by rw [scope.Scopes.supplies,start,bind_ok,run],paid,Bool.eq_iff_iff.mpr ?_⟩
  simp [ok,clear,lacking,Patterns.binders,List.filter_eq_nil_iff,List.mem_eraseDups]

end RustM4.Roles
