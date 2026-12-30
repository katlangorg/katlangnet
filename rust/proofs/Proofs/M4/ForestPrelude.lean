import Proofs.M4.ForestNative

/-! Registration of the builtins, Math functions and supplied
operation table preserves every separation fact for source lists. -/

namespace RustM4.Configured.Absent.Forest

open Aeneas.Std katlang_kernel RustM2 Lowering
open Wiring (Vector)

variable {g h v : graph.Graph}

variable {owner root : graph.Instance}

private abbrev Advances (g : graph.Graph) (r : Result graph.Graph) :=
  Access.Root.Returns (fun h => Step g h) r

private theorem next {word contract a b c} {f : graph.Member × graph.Graph → Result graph.Graph}
    (tail : ∀ i h, Advances h (f (i,h))) :
    Advances g (Aeneas.Std.bind (prelude.register g owner word contract a b c) f) := by
  intro t get
  obtain ⟨⟨m,u⟩,call,run⟩ := returned get
  exact (Step.register call).trans (tail m u _ run)

set_option maxHeartbeats 3400000 in
theorem Step.builtins (g : graph.Graph) (owner : graph.Instance) :
    Advances g (prelude.builtins g owner) := by
  simp only [prelude.builtins,lift,bind_ok]
  repeat
    refine next ?_
    intro _ _
  intro t get
  cases Result.ok_injective get
  exact .refl _

private theorem next_pair {word short a b} {f : graph.Graph → Result graph.Graph}
    (tail : ∀ h, Advances h (f h)) :
    Advances g (Aeneas.Std.bind (prelude.math g owner root word short a b) f) := by
  intro t get
  obtain ⟨u,call,run⟩ := returned get
  exact (Step.paired call).trans (tail u _ run)

set_option maxHeartbeats 3400000 in
theorem Step.functions (g : graph.Graph) (owner root : graph.Instance) :
    Advances g (prelude.mathematics g owner root) := by
  simp only [prelude.mathematics,lift,bind_ok]
  repeat
    refine next_pair ?_
    intro _
  exact fun _ call => Step.paired call

private theorem flat_arguments {it : Iter (alloc.vec.Vec U16)} {xs names inList outNames outList}
    (rest : Rest it xs)
    (run : prelude.operation_loop it names inList = .ok (outNames,outList))
    (ok : Vector 0 inList) : Vector 0 outList := by
  induction xs generalizing it names inList with
  | nil =>
    rw [prelude.operation_loop,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact ok
  | cons head tail ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [prelude.operation_loop,get,bind_ok] at run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,make,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    exact ih more run (ok.parameter make push)

theorem Step.operation {op} (call : prelude.operation g owner op = .ok h) : Step g h := by
  simp only [prelude.operation,core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨names,_⟩,loop,call⟩ := returned call
  have flat := flat_arguments (rest_start _) loop (.empty 0)
  obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
  obtain ⟨⟨params,_⟩,list,call⟩ := returned call
  obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
  obtain ⟨⟨_,_⟩,add,call⟩ := returned call
  cases Result.ok_injective call
  have base := (Step.names g names).trans (Step.slot fresh)
  apply Step.under
  intro safe
  obtain ⟨saved,valid⟩ := Step.signature list flat (base.keeps safe)
  have update := Step.revise edit {old with parameters := params} fun ok => ⟨valid,ok.arms⟩
  exact ((base.trans saved).trans update).trans (Step.member add)

theorem Step.operations {it : Iter prelude.Operation} {ops}
    (rest : Rest it ops) (call : prelude.install_loop it g owner = .ok h) :
    Step g h := by
  induction ops generalizing it g with
  | nil =>
    rw [prelude.install_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons op ops ih =>
    obtain ⟨j,read,left⟩ := RustM2.more rest
    rw [prelude.install_loop,read,bind_ok] at call
    obtain ⟨_,put,call⟩ := returned call
    exact (Step.operation put).trans (ih left call)

theorem Step.install {ops p} (call : prelude.install h ops = .ok (p,v)) :
    Step h v := by
  simp only [prelude.install,lift,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at call
  obtain ⟨⟨owner,base⟩,first,call⟩ := returned call
  obtain ⟨_,std,call⟩ := returned call
  obtain ⟨⟨_,_⟩,load,call⟩ := returned call
  obtain ⟨⟨math,space⟩,ns,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,top⟩,key,call⟩ := returned call
  obtain ⟨_,pairs,call⟩ := returned call
  obtain ⟨extra,extensions,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,last⟩,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have start := Step.slot first
  have built := (start.trans (Step.builtins base owner _ std)).trans (Step.register load)
  have made := Step.slot ns
  have before := ((built.trans made).trans (.names space names)).trans (Step.member key)
  have all := (before.trans (Step.functions top owner math _ pairs)).trans
    (Step.operations (ops := ops.val) (rest_start _) extensions)
  exact all.trans (.names extra last)

end RustM4.Configured.Absent.Forest
