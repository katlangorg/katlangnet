import Proofs.M4.SourceAnsweringTurn

/-! One step of the solver keeps the invariant. The two layers of preparation
change only the guard, and they leave no answer behind. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {g : graph.Graph} {s t : scope.Scopes} {W : World} {f x : Facts} {c d : Changes}
  {i : graph.Instance}

/-- The invariant together with the premises about the present scopes. -/
structure Stage (g : graph.Graph) (s : scope.Scopes) (W : World) (f : Facts) : Prop where
  sound : Sound g s W f
  inferred : Aligned s.inferred
  rooted : Rooted g s

theorem Stage.step {l l' : Layers} (h : Stage g s W f) (mem : i ∈ s.order.val)
    (seat : Seat s i) (log : c.answers.val = []) (run : Layers.step l g s f i c = .ok (l',t,x,d)) :
    Stage g t W x ∧ Shifted s t := by
  unfold Layers.step at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,c1⟩,r1,run⟩ := returned run
  obtain ⟨⟨_,c2⟩,r2,run⟩ := returned run
  obtain ⟨⟨_,c3⟩,r3,run⟩ := returned run
  obtain ⟨⟨_,c4⟩,r4,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,c5⟩,r5,run⟩ := returned run
  obtain ⟨⟨_,c6⟩,r6,run⟩ := returned run
  obtain ⟨⟨_,c7⟩,r7,run⟩ := returned run
  obtain ⟨⟨_,c8⟩,r8,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨gate,_,run⟩ := returned run
  obtain ⟨⟨a,back⟩,edit,run⟩ := returned run
  obtain ⟨⟨f2,c9⟩,project,run⟩ := returned run
  obtain ⟨⟨f3,c10⟩,provide,run⟩ := returned run
  obtain ⟨⟨f4,s1,c11⟩,detect,run⟩ := returned run
  obtain ⟨⟨f5,c12⟩,carry,run⟩ := returned run
  obtain ⟨⟨f6,c13⟩,direct,run⟩ := returned run
  cases Result.ok_injective run
  have e1 : c1.answers.val = [] := projected log _ r1
  have e2 : c2.answers = c1.answers := listed rfl _ r2
  have e3 : c3.answers = c2.answers := transported rfl _ r3
  have e4 : c4.answers = c3.answers := directed rfl _ r4
  have e5 : c5.answers.val = [] := projected (by rw [e4,e3,e2]; exact e1) _ r5
  have e6 : c6.answers = c5.answers := listed rfl _ r6
  have e7 : c7.answers = c6.answers := transported rfl _ r7
  have e8 : c8.answers = c7.answers := directed rfl _ r8
  have start := h.sound.calm ((Calm.refl f).edit edit {a with guard := gate} rfl)
  obtain ⟨y,stores,still,calm,fresh,_⟩ :=
    projection start.ready start.stocked start.same (by rw [e8,e7,e6]; exact e5) project
  have second := (start.stores stores still).calm calm
  have third : Sound g s W f3 ∧ Fresh g s W f3 i := by
    rcases provided second.ready.properties second.ready.indexed second.ready.offered second.same
      h.rooted mem fresh second.opened second.provided provide with rfl | list
    · exact ⟨second,fresh⟩
    · refine ⟨second.listed list,?_⟩
      obtain ⟨rs,P,a,ps,b,_,_,eq,_,_,_,same,_⟩ := list.shape
      exact fresh.same (by rw [eq]) (by rw [eq]; exact same)
  obtain ⟨shift,same,inputs⟩ := detected h.inferred third.2 third.1.same detect
  have turn := turning third.1 inputs (calm_transport carry)
    (by rw [shift.properties]; exact third.1.ready.properties) same direct
  have last := third.1.turned turn (.inl seat)
  refine ⟨⟨last.moved shift.properties shift.order
    (fun b ⟨k,at_⟩ => ⟨k,(shift.place b).symm.trans at_⟩) ?_,shift.inferred,
    shift.rooted h.rooted⟩,shift⟩
  rw [← same,world,world,turn.prelude,turn.offered]

end RustM4.Configured.SourceAnswering
