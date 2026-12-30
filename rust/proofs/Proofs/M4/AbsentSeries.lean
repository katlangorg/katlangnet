import Proofs.M4.AbsentSignature

/-! The visitor can reserve three slots for every installed body.
There is one body per Math pair and one per supplied operation,
including when public names repeat. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

variable {h : graph.Graph} {k p : Nat} {owner root : graph.Instance}

private abbrev Adds (g : graph.Graph) (k : Nat) (r : Result graph.Graph) :=
  Access.Root.Returns (fun h => Frame g h k) r

private abbrev Grows (g : graph.Graph) (k p : Nat) (r : Result graph.Graph) :=
  Access.Root.Returns (fun h => Routed g h k p) r

private theorem next {word contract a b c} {f : graph.Member × graph.Graph → Result graph.Graph}
    (tail : ∀ i h, Grows h k p (f (i,h))) :
    Grows g (k+3) (p+4) (Aeneas.Std.bind (prelude.register g owner word contract a b c) f) := by
  intro t get
  obtain ⟨⟨m,u⟩,call,run⟩ := returned get
  exact ((Growth.register call).trans (tail m u _ run)).raise (by omega) (by omega)

set_option maxHeartbeats 3400000 in
theorem Growth.builtins (g : graph.Graph) (owner : graph.Instance) :
    Grows g 66 88 (prelude.builtins g owner) := by
  simp only [prelude.builtins,lift,bind_ok]
  repeat
    refine next ?_
    intro _ _
  intro t get
  cases Result.ok_injective get
  exact .refl _

private theorem pair {word short a b} {f : graph.Graph → Result graph.Graph}
    (tail : ∀ h, Grows h k p (f h)) :
    Grows g (k+3) (p+5) (Aeneas.Std.bind (prelude.math g owner root word short a b) f) := by
  intro t get
  obtain ⟨u,call,run⟩ := returned get
  exact ((Growth.paired call).trans (tail u _ run)).raise (by omega) (by omega)

set_option maxHeartbeats 3400000 in
theorem Growth.functions (g : graph.Graph) (owner root : graph.Instance) :
    Grows g 63 105 (prelude.mathematics g owner root) := by
  simp only [prelude.mathematics,lift,bind_ok]
  repeat
    refine pair ?_
    intro _
  exact fun _ call => Growth.paired call

theorem Growth.operation {op} (call : prelude.operation g owner op = .ok h) : Routed g h 3 4 := by
  rw [prelude.operation] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨names,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
  obtain ⟨⟨params,_⟩,list,call⟩ := returned call
  obtain ⟨⟨old,_⟩,edit,call⟩ := returned call
  obtain ⟨⟨_,_⟩,add,call⟩ := returned call
  cases Result.ok_injective call
  have body := ((Routed.names g names).trans (Growth.fresh slot)).trans (Growth.signature list)
  exact (body.trans (Growth.fields (k := 0) edit
    {old with parameters := params} rfl rfl le_rfl)).trans (Growth.member add)

theorem Growth.operations {it : Iter prelude.Operation} {ops}
    (rest : Rest it ops) (call : prelude.install_loop it g owner = .ok h) :
    Routed g h (3 * ops.length) (4 * ops.length) := by
  induction ops generalizing it g with
  | nil =>
    rw [prelude.install_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons op ops ih =>
    obtain ⟨j,read,left⟩ := RustM2.more rest
    rw [prelude.install_loop,read,bind_ok] at call
    obtain ⟨_,put,call⟩ := returned call
    exact ((Growth.operation put).trans (ih left call)).raise (by simp;omega) (by simp;omega)

theorem builtins (g : graph.Graph) (owner : graph.Instance) :
    Adds g 66 (prelude.builtins g owner) :=
  fun h get => (Growth.builtins g owner h get).toFrame

theorem functions (g : graph.Graph) (owner root : graph.Instance) :
    Adds g 63 (prelude.mathematics g owner root) :=
  fun h get => (Growth.functions g owner root h get).toFrame

theorem operation {op} (call : prelude.operation g owner op = .ok h) : Frame g h 3 :=
  (Growth.operation call).toFrame

theorem operations {it : Iter prelude.Operation} {ops}
    (rest : Rest it ops) (call : prelude.install_loop it g owner = .ok h) :
    Frame g h (3 * ops.length) :=
  (Growth.operations rest call).toFrame

end RustM4.Configured.Absent
