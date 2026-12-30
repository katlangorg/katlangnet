import Proofs.M4.AbsentEdit

/-! A source body has no host parent and no alias target at this
stage. Its head and arms must name registered pattern lists, even
for an arm that the structural walk never follows. -/

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

def Direct (k : graph.Definition) := ∀ n ref live, k ≠ .Alias n ref live

structure Body (b p : Nat) (a : graph.Algorithm) : Prop where
  parent : a.parent = none
  head : Direct a.kind
  signature : a.parameters.val < p
  arms : ∀ x ∈ a.arms.val, x.body.val < b ∧ x.patterns.val < p

structure Sound (g : graph.Graph) : Prop where
  blank : 0 < g.patterns.val.length
  bodies : ∀ a ∈ g.bodies.val, Body g.bodies.val.length g.patterns.val.length a
  members : ∀ m ∈ g.members.val, m.body.val < g.bodies.val.length

structure Step (g h : graph.Graph) : Prop where
  bodies : g.bodies.val.length ≤ h.bodies.val.length
  lists : g.patterns.val.length ≤ h.patterns.val.length
  keeps : Sound g → Sound h

theorem Body.later {b p j k : Nat} (ok : Body b p a) (one : b ≤ j) (two : p ≤ k) :
    Body j k a where
  parent := ok.parent
  head := ok.head
  signature := ok.signature.trans_le two
  arms := fun x hit => ⟨(ok.arms x hit).1.trans_le one,(ok.arms x hit).2.trans_le two⟩

theorem Step.trans (one : Step g h) (two : Step h v) : Step g v :=
  ⟨one.bodies.trans two.bodies,one.lists.trans two.lists,fun ok => two.keeps (one.keeps ok)⟩

theorem Step.same (bs : h.bodies = g.bodies) (ps : h.patterns = g.patterns)
    (ms : h.members = g.members) : Step g h := by
  refine ⟨by simp [bs],by simp [ps],?_⟩
  intro old
  constructor
  · rw [ps];exact old.blank
  · rw [bs,ps];exact old.bodies
  rw [ms,bs]
  exact old.members

theorem Step.refl (g : graph.Graph) : Step g g := .same rfl rfl rfl

theorem Step.names (g : graph.Graph) (w : graph.Names) : Step g {g with names := w} :=
  .same rfl rfl rfl

theorem slot {k} (call : graph.Graph.slot g k = .ok (i,h)) (head : Direct k) :
    Step g h ∧ i.val < h.bodies.val.length := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have size : g.bodies.val.length < v.val.length := by simp [Host.pushedAny push]
  refine ⟨⟨size.le,le_rfl,?_⟩,size⟩
  intro ok
  refine ⟨ok.blank,?_,fun m hit => (ok.members _ hit).trans size⟩
  intro a hit
  change a ∈ v.val at hit
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
  rcases hit with seen|rfl
  · exact (ok.bodies _ seen).later size.le le_rfl
  exact ⟨rfl,head,ok.blank,by intro x mem;cases mem⟩

theorem signature {ps k} (call : graph.Graph.signature g ps = .ok (k,h)) :
    Step g h ∧ k.val < h.patterns.val.length := by
  rw [graph.Graph.signature] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have size : g.patterns.val.length < v.val.length := by simp [Host.pushedAny push]
  refine ⟨⟨le_rfl,size.le,?_⟩,size⟩
  exact fun ok => ⟨(Nat.zero_le _).trans_lt size,
    fun _ hit => (ok.bodies _ hit).later le_rfl size.le,ok.members⟩

end RustM4.Configured.Absent.Wiring
