import Proofs.M4.ForestSource

/-! A list used as a signature can be shared by several declarations.
An address stored in a child edge must instead be used just once.
Keep the unused addresses available when lowering later owners. -/

namespace RustM4.Configured.Absent.Forest

open Aeneas.Std katlang_kernel

variable {g h v : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph}

def Clear (g : graph.Graph) (id : Nat) := id < g.patterns.val.length ∧ id ∉ edges g

def Ready (g : graph.Graph) (a : graph.Algorithm) :=
  Clear g a.parameters.val ∧ ∀ b ∈ a.arms.val, Clear g b.patterns.val

theorem Ready.head (ok : Ready g a) : Clear g a.parameters.val := ok.1

theorem Ready.arms (ok : Ready g a) : ∀ b ∈ a.arms.val, Clear g b.patterns.val := ok.2

structure Safe (g : graph.Graph) : Prop where
  blank : Clear g 0
  unique : (edges g).Nodup
  bounded : ∀ i ∈ edges g, i < g.patterns.val.length
  stored : ∀ a ∈ g.bodies.val, Ready g a

theorem Safe.separate (ok : Safe g) : Ownership.HeadLists.Separate g := by
  constructor
  · rw [all_edges]; exact ok.unique
  intro i seen
  rw [all_edges]
  obtain ⟨a,hit,rfl|⟨b,arm,rfl⟩⟩ := seen
  · exact (ok.stored _ hit).head.2
  exact ((ok.stored _ hit).arms _ arm).2

structure Step (g h : graph.Graph) : Prop where
  carry : Safe g → ∀ {i}, Clear g i → Clear h i
  keeps : Safe g → Safe h

theorem Step.trans (one : Step g h) (two : Step h v) : Step g v :=
  ⟨fun safe _ ok => two.carry (one.keeps safe) (one.carry safe ok),two.keeps ∘ one.keeps⟩

theorem Step.under (change : Safe g → Step g h) : Step g h :=
  ⟨fun safe => (change safe).carry safe,fun safe => (change safe).keeps safe⟩

theorem Step.same (bs : h.bodies = g.bodies) (ps : h.patterns = g.patterns) : Step g h := by
  refine ⟨?_,fun ok => ⟨?_,?_,?_,?_⟩⟩
  · intro _ i
    simp [Clear,edges,ps]
  · simpa only [Clear,edges,ps] using ok.blank
  · simpa only [edges,ps] using ok.unique
  · simpa only [edges,ps] using ok.bounded
  intro a hit
  rw [bs] at hit
  have prior := ok.stored _ hit
  constructor
  · simpa only [Clear,edges,ps] using prior.head
  intro b mem
  simpa only [Clear,edges,ps] using prior.arms _ mem

theorem Step.refl (g) : Step g g := .same rfl rfl

theorem Step.names (g : graph.Graph) (w : graph.Names) : Step g {g with names := w} :=
  .same rfl rfl

theorem Step.slot {k} (call : graph.Graph.slot g k = .ok (i,h)) : Step g h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨fun _ _ x => x,fun ok => ⟨ok.blank,ok.unique,ok.bounded,?_⟩⟩
  intro b hit
  change b ∈ v.val at hit
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at hit
  rcases hit with seen|rfl
  · exact ok.stored _ seen
  exact ⟨ok.blank,by simp [alloc.vec.Vec.new]⟩

theorem Step.revise (call : graph.Graph.edit g i = .ok (a,back)) (x : graph.Algorithm)
    (keep : Ready g a → Ready g x) : Step g (back x) := by
  cases get : g.bodies.val[i.val]? with
  | none =>
    have atKey : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
        .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,atKey,get] at call
  | some old =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans (Lowering.edit get)))
    refine ⟨fun _ _ v => v,fun ok => ⟨ok.blank,ok.unique,ok.bounded,?_⟩⟩
    exact ParserRoom.slot_update (P := Ready g) (v := g.bodies) (x := x) (i := i)
      ok.stored (keep (ok.stored _ (List.mem_of_getElem? get)))

theorem Step.declared {p m} (call : graph.Graph.declare g p = .ok (m,h)) : Step g h := by
  unfold graph.Graph.declare at call
  obtain ⟨u,_,call⟩ := returned call
  obtain ⟨⟨x,_⟩,edit,call⟩ := returned call
  obtain ⟨v,_,call⟩ := returned call
  cases Result.ok_injective call
  exact (Step.same (g := g) (h := {g with members := u}) rfl rfl).trans
    (Step.revise edit {x with properties := v} fun old => ⟨old.head,old.arms⟩)

theorem Step.expression {t site n} (call : graph.Graph.expression g t site = .ok (n,h)) :
    Step g h := by
  unfold graph.Graph.expression at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact .same rfl rfl

theorem Step.single {n rows} (call : graph.Graph.single g n = .ok (rows,h)) : Step g h := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact .same rfl rfl

end RustM4.Configured.Absent.Forest
