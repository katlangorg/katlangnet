import Proofs.M4.AssignmentRepair
import Proofs.M4.AssignmentPublish
import Proofs.M4.AssignmentNested

/-! A named property schedules an expression. A written head creates
a new vector whose pattern callbacks cannot refer to an older target. -/

namespace RustM4.ParserRoom.Targets.Pass

open Aeneas.Std katlang_kernel RustM3 parser Access.Root

open declarations

theorem output_marker (p : Parser) (pos clause) :
    Stays p.tree p.stack (declarations.Parser.output_marker p pos clause) := by
  unfold declarations.Parser.output_marker
  repeat' frame_step

theorem signature (p : Parser) (text root pos) :
    Stays p.tree p.stack (signatures.Parser.signature p text root pos) := by
  rintro ⟨_,q⟩ call
  have stable : Repair.Stable (Keeps p.tree) := fun h step => h.trans (rebind step)
  obtain ⟨kept,same⟩ := Repair.signature stable (Keeps.refl _) call
  exact ⟨kept,show Passive p.stack q.stack by rw [same];exact .refl _⟩

theorem find_family (p : Parser) (start) :
    Stays p.tree p.stack (groups.Parser.find_family p start) := by
  intro q run
  rw [groups.Parser.find_family] at run
  obtain ⟨⟨entry,_⟩,_,run⟩ := returned run
  simp only [Aeneas.Std.uncurry] at run
  cases h : entry.group <;> rw [h] at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨Keeps.same rfl rfl,.refl _⟩
  cases Result.ok_injective run
  exact Flow.refl _ _

set_option maxHeartbeats 960000 in
theorem finish_head (p : Parser) (text start) :
    Stays p.tree p.stack (groups.Parser.finish_head p text start) := by
  unfold groups.Parser.finish_head
  repeat' first | apply signature | apply output_marker | apply find_family | frame_step

theorem begin_head {p q : Parser} {table pos first close pub} (h : Protected p)
    (run : groups.Parser.begin_head p table pos first close pub = .ok q) : Protected q := by
  rw [groups.Parser.begin_head] at run
  obtain ⟨⟨i,t⟩,fresh,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨u,add,run⟩ := returned run
  obtain ⟨frame,addr,names⟩ := parameters fresh
  obtain ⟨xs,prior,ok⟩ := h
  have active : Active u.tree u.stack i := by
    rw [Parser.body] at add
    obtain ⟨_,push,add⟩ := returned add
    cases Result.ok_injective add
    have later := ok.fresh _ addr.ge
    have next : Writable t xs i.val := ⟨names.bound,by simpa only [reserved,frame.written] using later⟩
    exact ⟨_,pushed prior push,(Guarded.idle rfl rfl).mpr (ok.keep frame),next⟩
  obtain ⟨right,_,run⟩ := returned run
  cases right
  · exact (pattern_item _ _ _ run active).done
  cases Result.ok_injective run;exact active.done

theorem named {p q : Parser} {text scope pub close} (h : Protected p)
    (run : declarations.Parser.named p text scope pub close = .ok q) : Protected q := by
  rw [declarations.Parser.named.eq_def] at run
  obtain ⟨p1,visibility,run⟩ := returned run
  have mid : Protected p1 := by
    cases pub
    · cases Result.ok_injective visibility;exact h
    obtain ⟨⟨_,_⟩,_,visibility⟩ := returned visibility
    cases Result.ok_injective visibility
    exact h
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  cases close
  case some =>
    have start := begin_head (run := run)
    exact start mid
  obtain ⟨⟨_,p2⟩,marker,run⟩ := returned run
  have state : Protected p2 := Flow.carry (p := p1) (output_marker _ _ _ _ marker) mid
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,alloc,run⟩ := returned run
  obtain ⟨u,schedule,run⟩ := returned run
  have before := plan _ _ (by rfl) u schedule
  have after := expr _ _ q run
  exact Flow.carry (p := p2) (Flow.trans ⟨bundle alloc,.refl _⟩ (Flow.trans before after)) state

end RustM4.ParserRoom.Targets.Pass
