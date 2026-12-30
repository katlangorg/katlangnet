import Proofs.M4.DottedAdmissionDepth
import Proofs.M4.DottedAdmissionScreen
import Proofs.M4.DottedAdmissionChase

/-! The one region key and the bound on the number of enclosing scopes
used by the algorithm check. -/


namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)


open Structural Ownership ParentGraph

structure Ready (z : Size) (block : Bool) (s : host.Submission) (d : Network) (root : Part)
    (st : admission.order.Order) (keep : graph.Instance → Bool) (R : Regions.Store)
    (w : Nat) : Prop where
  chart : familyChart z block s
  wd : World s.arena d root st keep R w
  screen : Screen s.arena R
  start : normal root ∧ need z root ≤ 300

variable {z : Size} {block : Bool} {s : host.Submission} {d : Network} {root q : Part}
  {st : admission.order.Order} {keep : graph.Instance → Bool} {R : Regions.Store} {w : Nat}
  {v : Validation} {k : Usize}

theorem reachable (a : Ready z block s d root st keep R w) {f : Frame}
    (seen : Seen s.arena keep root f) : normal f.part ∧ need z f.part + f.path.length ≤ 300 := by
  induction seen with
  | root => exact a.start
  | @under f cs u prior down mem ih =>
    have reachedAt := (prior.reached a.wd.table a.wd.here).2
    obtain ⟨e,edge,eq⟩ := below_edge a.wd.table reachedAt down _ mem
    obtain ⟨diagram,layout,all⟩ := a.wd.table.below
    obtain ⟨there,_,perm⟩ := all _ reachedAt
    obtain ⟨ok,lt,_⟩ := (priced a.chart layout there ih.1).1.2 e (perm.mem_iff.mp edge)
    rw [eq] at ok lt
    have grow : u.path.length ≤ f.path.length + 1 := by
      cases down with
      | body =>
        obtain ⟨_,_,_,rfl⟩ := mem_below.mp mem
        simp only [inside,outside]
        split_ifs <;> simp
      | waiting get wait =>
        rw [a.wd.table.direct _ (List.mem_of_getElem? get)] at wait
        contradiction
      | level get => simp [a.chart.levels] at get
      | expr | rows =>
        obtain ⟨_,_,_,rfl⟩ := mem_below.mp mem
        exact Nat.le_succ _
      | patterns | head => cases mem
    exact ⟨ok,by omega⟩

/-- Only one catalog key is possible per part. Single-use parts in an
empty region table can bypass the catalog altogether. -/
def tracked (d : Network) (root : Part) (R : Regions.Store) (q : Part) :=
  Multiple d root q ∨ 1 < R.lists.val.length

theorem remember (a : Ready z block s d root st keep R w) (live : Live s.arena keep R v)
    (reachedAt : Reached d root q) (k : Usize) (space : Fuel v.clock 0 3) :
    ∃ b c m, admission.validation.Validation.first v st q k = .ok (b,{v with visited := c,clock := m}) ∧
      Costs v.clock m 0 3 ∧ Live s.arena keep R {v with visited := c,clock := m} ∧
      Remembers (tracked d root R q) v.visited q 0#usize b c := by
  have sv := a.wd.survey
  obtain ⟨_,shared⟩ := sv.shared
  obtain ⟨o,look,hit⟩ := indexed shared.valid (address q).1 (address q).2
  rw [admission.validation.Validation.first,key,bind_ok,uncurry_apply_pair,look,bind_ok]
  have flag : o.isSome = true ↔ Multiple d root q := by
    cases o with
    | none => exact iff_of_false (by simp) (fun multi =>
        nomatch (hit ()).mpr ((sv.multiple q).mpr multi))
    | some marker => exact iff_of_true rfl ((sv.multiple q).mp ((hit ()).mp (by cases marker; rfl)))
  have free : Costs v.clock v.clock 0 3 := (Costs.same _).more le_rfl (by decide)
  by_cases present : tracked d root R q
  · have active : o.isSome = true ∨ 1 < v.regions.lists.val.length := by
      rw [flag,live.regions]
      exact present
    have go (empty : o = none) : 1 < v.regions.lists.val.length := by simpa [empty] using active
    have reg : Regions.Storage s.arena d root v.regions st.after.val := live.regions.symm ▸ a.wd.storage
    have screen : Screen s.arena v.regions := live.regions.symm ▸ a.screen
    have key_result : ∃ ignored : Bool,
        admission.regions.Regions.independent v.regions q = .ok ignored ∧
        (if ignored then Result.ok (v.clock,0#usize) else do
          let names ← admission.regions.Regions.names v.regions q
          let (j,t) ← admission.aliases.Chains.region v.chains st names k v.clock
          Result.ok (t,j)) = .ok (v.clock,0#usize) := by
      have mem := (sv.reached q).mpr reachedAt
      rcases independent a.chart reg screen mem with skip|⟨ns,read,empty⟩
      · exact ⟨true,skip,rfl⟩
      obtain ⟨idx,_,row,_⟩ := reg.source _ mem
      have flag' : admission.regions.Regions.independent v.regions q =
          .ok (v.regions.absent.val[idx.val]?.getD false) := by
        cases bit : v.regions.absent.val[idx.val]? with
        | none => simp [admission.regions.Regions.independent,row.place reg.ok,fetch,bit]
        | some b => cases b <;> simp [admission.regions.Regions.independent,row.place reg.ok,fetch,bit]
      refine ⟨_,flag',?_⟩
      split
      · rfl
      simp [read,admission.aliases.Chains.region,core.slice.Slice.is_empty,Slice.length,empty]
    obtain ⟨ignored,indep,keyAt⟩ := key_result
    obtain ⟨x,y,out,pair,pushed,probeAt,law⟩ := probe live.memo q 0#usize
    simp only [admission.regions.Regions.has_dependencies,indep,bind_ok,keyAt,
      pair,pushed,probeAt,uncurry_apply_pair]
    cases out with
    | some j =>
      exact ⟨false,v.visited,v.clock,by simp [core.option.Option.is_some]; exact go,free,live,
        .reuse present (law.mp rfl)⟩
    | none =>
      obtain ⟨b,t,alloc,paid,clean,size⟩ := allocated v.clock budget.ENTRY
      have cost : Costs v.clock t 0 3 := by simpa [budget.ENTRY] using retain alloc
      have yes := clean.mpr (cost.paid space)
      subst b
      obtain ⟨key',v',i,b,c,pack,push,add,ok,noted⟩ := note live.memo (entry_room (size rfl)) q 0#usize
      cases Result.ok_injective (pack.symm.trans pair)
      cases Result.ok_injective (push.symm.trans pushed)
      exact ⟨b,c,t,by
        simp [core.option.Option.is_some,alloc,add]
        intro empty short
        exact (Nat.not_lt.mpr short (go empty)).elim,
        cost,live.advance paid (clean.mp rfl) ok,.active present noted⟩
  have absent := not_or.mp (show ¬(Multiple d root q ∨ 1 < R.lists.val.length) from present)
  have off : o = none := by
    cases o with
    | none => rfl
    | some _ => exact (absent.1 (flag.mp rfl)).elim
  have small : ¬1 < v.regions.lists.val.length := by rw [live.regions]; exact absent.2
  refine ⟨true,v.visited,v.clock,?_,free,live,.skip present ..⟩
  simp [off,admission.regions.Regions.has_dependencies,core.option.Option.is_some,UScalar.lt_equiv,small]

end RustM4.HostRules.DottedAdmission
