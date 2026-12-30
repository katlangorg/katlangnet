import Proofs.M4.BillNative

/-! Registration never gives a real output to a member body.
Carry the property through the builtin table, Math and the
caller-supplied operations. -/

namespace RustM4.Configured.Absent.Bill

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph}

variable {owner root : graph.Instance}

private abbrev Advances (g : graph.Graph) (r : Result graph.Graph) :=
  Access.Root.Returns (fun h => Post g h) r

private theorem next {word contract a b c} {f : graph.Member × graph.Graph → Result graph.Graph}
    (tail : ∀ i h, Advances h (f (i,h))) :
    Advances g (Aeneas.Std.bind (prelude.register g owner word contract a b c) f) := by
  intro t get
  obtain ⟨⟨m,u⟩,call,run⟩ := returned get
  exact (Post.register call).trans (tail m u _ run)

set_option maxHeartbeats 3400000 in
theorem Post.builtins (g : graph.Graph) (owner : graph.Instance) :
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
  exact (Post.paired call).trans (tail u _ run)

set_option maxHeartbeats 3400000 in
theorem Post.functions (g : graph.Graph) (owner root : graph.Instance) :
    Advances g (prelude.mathematics g owner root) := by
  simp only [prelude.mathematics,lift,bind_ok]
  repeat
    refine next_pair ?_
    intro _
  exact fun _ call => Post.paired call

theorem Post.operation {op} (call : prelude.operation g owner op = .ok h) : Post g h := by
  simp only [prelude.operation,core.slice.Slice.iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨names,_⟩,loop,call⟩ := returned call
  obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
  obtain ⟨⟨params,_⟩,list,call⟩ := returned call
  obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
  obtain ⟨⟨_,_⟩,add,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨make,quiet⟩ := Post.slot fresh
  have base := (Post.names g names).trans make
  have after := (Post.signature list).trans
    (Post.keep edit {old with parameters := params} rfl rfl rfl)
  exact (base.trans after).trans
    (Post.member add fun live => quiet (after.prior live))

theorem Post.operations {it : Iter prelude.Operation} {ops}
    (rest : Rest it ops) (call : prelude.install_loop it g owner = .ok h) :
    Post g h := by
  induction ops generalizing it g with
  | nil =>
    rw [prelude.install_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons op ops ih =>
    obtain ⟨j,read,left⟩ := RustM2.more rest
    rw [prelude.install_loop,read,bind_ok] at call
    obtain ⟨_,put,call⟩ := returned call
    exact (Post.operation put).trans (ih left call)

theorem Post.install {ops p} (call : prelude.install h ops = .ok (p,v)) :
    Post h v := by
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
  have start := (Post.slot first).1
  have built := (start.trans (Post.builtins base owner _ std)).trans (Post.register load)
  obtain ⟨made,quiet⟩ := Post.slot ns
  have before := ((built.trans made).trans (.names space names)).trans (Post.member key quiet)
  have all := (before.trans (Post.functions top owner math _ pairs)).trans
    (Post.operations (ops := ops.val) (rest_start _) extensions)
  exact all.trans (.names extra last)

end RustM4.Configured.Absent.Bill
