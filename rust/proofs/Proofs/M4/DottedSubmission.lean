import Proofs.M4.DottedBatch
import Proofs.M4.DottedUnique
import Proofs.M4.HostDecisions

/-! No request in either family needs a successful construction
hypothesis. There remains a semantic verdict to prove on its actual
submission, and the resource proof on non-data entries. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (matchesWrite entry)

def Family (count depth uses : Nat) : Prop :=
  0 < count ∧ ((count ≤ 120 ∧ 0 < depth ∧ depth ≤ 290 ∧ uses = 1) ∨
    (count ≤ 7000 ∧ depth = 0 ∧ uses = count))

theorem submitted {count depth uses : Nat} (block : Bool) (domain : Family count depth uses) :
    ∃ qs e ids s g a v,
      List.Forall₂ matchesWrite (Dotted.requests count depth uses block) qs ∧
      entry count depth block e ∧ Room qs ∧ FitsKeys qs ∧
      Calls qs ids s ∧ Record qs ids s ∧
      Host.Registration.Packed s.arena s.access s.parents.val g a ∧
      host.submit s e = .ok ⟨g,a,e,v⟩ := by
  unfold Family at domain
  obtain ⟨qs,pairs,room,keys⟩ :=
    Dotted.inputs (count := count) (depth := depth) (uses := uses) block (by omega) (by omega) (by omega)
  obtain ⟨e,start⟩ := Dotted.start (count := count) (depth := depth) block (by omega) (by omega)
  obtain ⟨ids,s,g,a,v,calls,record,packed,run,_⟩ := requests qs e room keys
  exact ⟨qs,e,ids,s,g,a,v,pairs,start,room,keys,calls,record,packed,run⟩

def FamilyAnswers : Prop :=
  ∀ count depth uses block, Family count depth uses →
    ∀ qs e ids s g a v,
      List.Forall₂ matchesWrite (Dotted.requests count depth uses block) qs →
      entry count depth block e → Calls qs ids s →
      host.submit s e = .ok ⟨g,a,e,v⟩ → v = .Admitted

def MeteredAnswers : Prop :=
  ∀ (qs : List Request) (e : host.Entry), Room qs → FitsKeys qs →
    ∀ ids s g a stop, Calls qs ids s → Record qs ids s →
      Host.Registration.Packed s.arena s.access s.parents.val g a →
      Within g e → Unpaid s g e a stop → host.submit s e ≠ .ok ⟨g,a,e,.Limit stop⟩

theorem decisions : Completion.HostDecisionBound ↔ FamilyAnswers ∧ MeteredAnswers := by
  constructor
  · rintro ⟨family,bound,minimum,enough⟩
    constructor
    · intro count depth uses block domain qs e ids s g a v pairs root calls run
      obtain ⟨rs,f,js,t,h,b,words,start,_,_,invoked,_,answer⟩ :=
        family count depth uses block domain.1 domain.2
      cases Dotted.unique pairs words
      cases Dotted.entry_unique root start
      cases (calls.unique invoked).2
      cases Result.ok_injective (run.symm.trans answer)
      rfl
    intro qs e room keys ids s g a stop calls _ _ small _ run
    obtain ⟨js,t,h,b,v,invoked,_,_,answer,contexts,short⟩ := enough qs e room keys
    cases (calls.unique invoked).2
    cases Result.ok_injective (run.symm.trans answer)
    rcases small with fits|size
    · exact contexts fits stop rfl
    exact short (Nat.le_trans size minimum) stop rfl
  rintro ⟨family,enough⟩
  constructor
  · intro count depth uses block positive shape
    have domain : Family count depth uses := ⟨positive,shape⟩
    obtain ⟨qs,e,ids,s,g,a,v,pairs,start,room,keys,calls,record,_,run⟩ :=
      submitted block domain
    have ok := family count depth uses block domain qs e ids s g a v pairs start calls run
    subst v
    exact ⟨qs,e,ids,s,g,a,pairs,start,room,keys,calls,record,run⟩
  refine ⟨8,le_rfl,?_⟩
  intro qs e room keys
  obtain ⟨ids,s,g,a,v,calls,record,packed,run,remaining⟩ := requests qs e room keys
  have safe (fits : Within g e) (stop : budget.Stop) (limited : v = .Limit stop) : False := by
    have active := remaining fits stop limited
    subst v
    exact enough qs e room keys ids s g a stop calls record packed fits active run
  exact ⟨ids,s,g,a,v,calls,record,packed,run,fun c => safe (.inl c),fun h => safe (.inr h)⟩

end RustM4.HostRules
