import Proofs.M4.WiringNative

/-! Whole prelude installation preserves the indices of every
earlier member and arm. The Math namespace receives its slot
before the property naming it is installed. -/

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

variable {owner root : graph.Instance}

private abbrev Advances (g : graph.Graph) (r : Result graph.Graph) :=
  Access.Root.Returns (fun h => EagerStep g h) r

private theorem next {word contract a b c} {f : graph.Member × graph.Graph → Result graph.Graph}
    (tail : ∀ i h, Advances h (f (i,h))) :
    Advances g (Aeneas.Std.bind (prelude.register g owner word contract a b c) f) := by
  intro t get
  obtain ⟨⟨m,u⟩,call,run⟩ := returned get
  exact (EagerStep.register call).trans (tail m u _ run)

set_option maxHeartbeats 3400000 in
theorem EagerStep.builtins (g : graph.Graph) (owner : graph.Instance) :
    Advances g (prelude.builtins g owner) := by
  simp only [prelude.builtins,lift,bind_ok]
  repeat
    refine next ?_
    intro _ _
  intro t get
  cases Result.ok_injective get
  exact .refl _

private theorem pair {word short a b} {f : graph.Graph → Result graph.Graph}
    (tail : ∀ h, Advances h (f h)) :
    Advances g (Aeneas.Std.bind (prelude.math g owner root word short a b) f) := by
  intro t get
  obtain ⟨u,call,run⟩ := returned get
  exact (EagerStep.paired call).trans (tail u _ run)

set_option maxHeartbeats 3400000 in
theorem EagerStep.functions (g : graph.Graph) (owner root : graph.Instance) :
    Advances g (prelude.mathematics g owner root) := by
  simp only [prelude.mathematics,lift,bind_ok]
  repeat
    refine pair ?_
    intro _
  exact fun _ call => EagerStep.paired call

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

theorem EagerStep.operation {op} (call : prelude.operation g owner op = .ok h) : EagerStep g h := by
  simp only [prelude.operation,core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨names,_⟩,loop,call⟩ := returned call
  have flat := flat_arguments (rest_start _) loop (.empty 0)
  obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
  obtain ⟨⟨params,_⟩,list,call⟩ := returned call
  obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
  obtain ⟨⟨_,_⟩,add,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨put,inside⟩ := EagerStep.slot fresh (by intro _ _ _;exact nofun)
  obtain ⟨saved,valid⟩ := EagerStep.signature list (flat.later (Nat.zero_le _))
  have update := EagerStep.revise edit {old with parameters := params} (fun h => h) rfl fun ok =>
    ⟨ok.parent,ok.head,valid,ok.arms⟩
  have after := saved.trans update
  have body := ((EagerStep.names g names).trans put).trans after
  exact body.trans (EagerStep.member add (inside.trans_le after.bodies))

theorem EagerStep.operations {it : Iter prelude.Operation} {ops}
    (rest : Rest it ops) (call : prelude.install_loop it g owner = .ok h) :
    EagerStep g h := by
  induction ops generalizing it g with
  | nil =>
    rw [prelude.install_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons op ops ih =>
    obtain ⟨j,read,left⟩ := RustM2.more rest
    rw [prelude.install_loop,read,bind_ok] at call
    obtain ⟨_,put,call⟩ := returned call
    exact (EagerStep.operation put).trans (ih left call)

theorem EagerStep.install {ops p} (call : prelude.install h ops = .ok (p,v)) :
    EagerStep h v := by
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
  have start := (EagerStep.slot first (by intro _ _ _;exact nofun)).1
  have built := (start.trans (EagerStep.builtins base owner _ std)).trans (EagerStep.register load)
  obtain ⟨made,inside⟩ := EagerStep.slot ns (by intro _ _ _;exact nofun)
  have before := ((built.trans made).trans (.names space names)).trans (EagerStep.member key inside)
  have all := (before.trans (EagerStep.functions top owner math _ pairs)).trans
    (EagerStep.operations (ops := ops.val) (rest_start _) extensions)
  exact all.trans (.names extra last)

private abbrev Grows (g : graph.Graph) (r : Result graph.Graph) :=
  Access.Root.Returns (fun h => Full g h) r

theorem Full.builtins (g : graph.Graph) (owner : graph.Instance) :
    Grows g (prelude.builtins g owner) :=
  fun h read => (EagerStep.builtins g owner h read).toFull

theorem Full.functions (g : graph.Graph) (owner root : graph.Instance) :
    Grows g (prelude.mathematics g owner root) :=
  fun h read => (EagerStep.functions g owner root h read).toFull

theorem Full.operation {op} (call : prelude.operation g owner op = .ok h) : Full g h :=
  (EagerStep.operation call).toFull

theorem Full.operations {it : Iter prelude.Operation} {ops}
    (rest : Rest it ops) (call : prelude.install_loop it g owner = .ok h) :
    Full g h :=
  (EagerStep.operations rest call).toFull

theorem Full.install {ops p} (call : prelude.install h ops = .ok (p,v)) :
    Full h v :=
  (EagerStep.install call).toFull

private abbrev Adds (g : graph.Graph) (r : Result graph.Graph) :=
  Access.Root.Returns (fun h => Step g h) r

theorem builtins (g : graph.Graph) (owner : graph.Instance) :
    Adds g (prelude.builtins g owner) :=
  fun h read => (Full.builtins g owner h read).toStep

theorem functions (g : graph.Graph) (owner root : graph.Instance) :
    Adds g (prelude.mathematics g owner root) :=
  fun h read => (Full.functions g owner root h read).toStep

theorem operation {op} (call : prelude.operation g owner op = .ok h) : Step g h :=
  (Full.operation call).toStep

theorem operations {it : Iter prelude.Operation} {ops}
    (rest : Rest it ops) (call : prelude.install_loop it g owner = .ok h) :
    Step g h :=
  (Full.operations rest call).toStep

theorem install {ops p} (call : prelude.install h ops = .ok (p,v)) :
    Step h v :=
  (Full.install call).toStep

end RustM4.Configured.Absent.Wiring
