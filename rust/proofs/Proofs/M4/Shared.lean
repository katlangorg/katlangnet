import Proofs.M4.Priority
import Proofs.M4.Cache
import Proofs.M4.Builder

/-! Composition at the shared boundary. The input agreement is split
into component facts: provenance, the first ranked written difference,
the first duplicate, and the remaining validation pass. Only the fields
of checks that are actually reached need a specification. -/

namespace RustM4.Admit

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {acc : Slice host.Access} {entry : host.Entry}
  {ps : Slice graph.Parent} {r : admission.Verdict}

structure Components (n : Labels) (stage : Stage) (g : graph.Graph) (acc : Slice host.Access)
    (entry : host.Entry) (ps : Slice graph.Parent) : Prop where
  provenance : ∀ {v}, admission.provenance.verify g ps = .ok v →
    (v.bind (means n g) = KatLang.hostTokenViolation? (submitted stage)) ∧
    ∀ x, v = some x → (means n g x).isSome
  declaration : ∀ {s c}, admission.order.declarations g (start entry) = .ok s →
    admission.declarations.conflict g acc s = .ok c →
    ((c.bind fun x => means n g (.Declaration x)) = KatLang.declarationViolation? (submitted stage)) ∧
    ∀ x, c = some x → (means n g (.Declaration x)).isSome
  duplicate : ∀ {s}, admission.order.declarations g (start entry) = .ok s →
    (s.duplicate.bind fun i => means n g (.Duplicate i)) =
      KatLang.duplicateNameViolation? (submitted stage)
  validation : ∀ {s v}, admission.order.declarations g (start entry) = .ok s →
    admission.validation.check g s (start entry) = .ok v → Follows n g v (bodyTest stage)

/-- This composition lemma is conditional on the component judgments. It
does not by itself establish the input correspondence for those phases. -/
theorem together {n stage} (facts : Components n stage g acc entry ps)
    (h : admission.identified g acc entry ps = .ok r) :
    Follows n g r (tested stage) := by
  rw [priority,judged]
  cases traced h with
  | @provenance v check =>
    obtain ⟨eq,some⟩ := facts.provenance check
    obtain ⟨w,read⟩ := Option.isSome_iff_exists.mp (some _ rfl)
    rw [←eq]
    simp [Follows,read]
  | @declaration s c loc verified scan bad _ =>
    obtain ⟨eq,some⟩ := facts.declaration scan bad
    obtain ⟨w,read⟩ := Option.isSome_iff_exists.mp (some _ rfl)
    simp [←(facts.provenance verified).1,←eq,read,Follows]
  | duplicate verified scan clean repeated property =>
    simp [←(facts.provenance verified).1,←(facts.declaration scan clean).1,
      ←facts.duplicate scan,repeated,means,property,Follows]
  | validation verified scan clean unique handle =>
    simpa [←(facts.provenance verified).1,←(facts.declaration scan clean).1,
      ←facts.duplicate scan,unique] using facts.validation scan handle

theorem accepts {n stage} (facts : Components n stage g acc entry ps)
    (h : admission.identified g acc entry ps = .ok r) :
    r = .Admitted ↔ tested stage = .ok () := by
  have obligation := together facts h
  cases r <;> cases test : tested stage <;> simp [Follows,test] at *

end RustM4.Admit

namespace RustM4.Host

open Aeneas.Std katlang_kernel RustM2

private theorem quiet {g : graph.Graph} {xs it b} (encoding : Encoding g.levels.val)
    (tail : Rest it xs)
    (run : admission.provenance.incoming_loop it g false = .ok b) :
    b = false := by
  induction xs generalizing it with
  | nil =>
    rw [admission.provenance.incoming_loop,exhausted tail,bind_ok] at run
    exact (Result.ok_injective run).symm
  | cons p ps ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [admission.provenance.incoming_loop,get,bind_ok] at run
    obtain ⟨l,read,run⟩ := returned run
    obtain ⟨token,active⟩ := uniqueToken encoding read
    apply ih rest
    simpa [core.option.Option.is_some,token,active] using run

theorem quietPublic {g : graph.Graph} {ps b} (encoding : Encoding g.levels.val)
    (run : admission.provenance.incoming g ps = .ok b) : b = false := by
  apply quiet encoding (rest_start ps)
  simpa [admission.provenance.incoming,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] using run

/-- After handle assignment the graph is the argument to all passes.
A valid activation cannot be forged even by submitting an invalid handle.
A failed structural check does not establish a parent walk. -/
inductive Routed (g : graph.Graph) (acc : Slice host.Access) (e : host.Entry) :
    admission.Verdict → Prop where
  | early {f} :
    preflight.check g (Admit.start e) preflight.MAX_DEPTH .Evaluation = .ok (.Err f) →
    Routed g acc e (.Structure f)
  | checked {d ps v} :
    preflight.check g (Admit.start e) preflight.MAX_DEPTH .Evaluation = .ok (.Ok d) →
    admission.order.parents g (Admit.start e) = .ok ps →
    admission.provenance.incoming g (alloc.vec.Vec.deref ps) = .ok false →
    admission.provenance.identify g (alloc.vec.Vec.deref ps) = .ok g →
    (∀ bad, admission.provenance.verify g (alloc.vec.Vec.deref ps) = .ok (some bad) →
      bad = .HostMisplaced) →
    Admit.Checked g acc e (alloc.vec.Vec.deref ps) v → Routed g acc e v

theorem routed {g : graph.Graph} {acc e r g'} (encoding : Encoding g.levels.val) :
    admission.check_program g acc e = .ok (r,g') ↔ g = g' ∧ Routed g acc e r := by
  constructor
  · intro run
    cases after_check encoding run
    refine ⟨rfl,?_⟩
    rw [admission.check_program,Admit.part,bind_ok] at run
    obtain ⟨walk,guarded,run⟩ := returned run
    cases walk with
    | Err f =>
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective run)
      exact .early guarded
    | Ok k =>
      obtain ⟨ps,ordered,run⟩ := returned run
      obtain ⟨b,read,run⟩ := returned run
      cases quietPublic encoding read
      have id := identified encoding (alloc.vec.Vec.deref ps)
      simp only [Bool.false_eq_true,↓reduceIte,id,bind_ok] at run
      obtain ⟨v,visited,run⟩ := returned run
      obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective run)
      refine .checked guarded ordered read id ?_ (Admit.traced visited)
      intro bad verify
      simpa using verify_consistent encoding verify
  · rintro ⟨rfl,trace⟩
    cases trace with
    | early stop => simp [admission.check_program,Admit.part,stop]
    | checked guard scan incoming identity _ checks =>
      simp [admission.check_program,Admit.part,guard,scan,incoming,identity,checks.run]

def Handles (s : host.Submission) (e : host.Entry) (out : host.Decision) : Prop :=
  host.submit_loop ⟨alloc.vec.Vec.deref s.parents,0⟩ s.arena s.access =
    .ok (out.program,out.access) ∧ out.entry = e ∧ Maps s out.program ∧
  let check := host.bounds.valid out.program (alloc.vec.Vec.deref out.access)
    (alloc.vec.Vec.len s.arena.bodies) e
  (s.invalid = true ∧ out.result = .Malformed) ∨
    (s.invalid = false ∧ check = .ok false ∧ out.result = .Malformed) ∨
    (s.invalid = false ∧ check = .ok true ∧
      Routed out.program (alloc.vec.Vec.deref out.access) e out.result)

theorem submit_iff {s levels} (built : Built s levels) (e : host.Entry) (out : host.Decision) :
    host.submit s e = .ok out ↔ Handles s e out := by
  constructor
  · intro run
    obtain ⟨maps,entry⟩ := submitted built.valid.1 run
    simp only [host.submit,core.slice.Slice.iter,bind_ok] at run
    obtain ⟨⟨g,a⟩,create,run⟩ := returned run
    have encoding := (mapping built.valid.1 create).2
    cases invalid : s.invalid <;> simp only [invalid,Bool.false_eq_true,↓reduceIte] at run
    · obtain ⟨b,valid,run⟩ := returned run
      cases b with
      | false =>
        cases Result.ok_injective run
        exact ⟨create,entry,maps,.inr (.inl ⟨invalid,valid,rfl⟩)⟩
      | true =>
        obtain ⟨⟨r,g'⟩,checked,run⟩ := returned run
        obtain ⟨rfl,trace⟩ := (routed encoding).mp checked
        cases Result.ok_injective run
        exact ⟨create,entry,maps,.inr (.inr ⟨invalid,valid,trace⟩)⟩
    cases Result.ok_injective run
    exact ⟨create,entry,maps,.inl ⟨invalid,rfl⟩⟩
  · rcases out with ⟨g,a,k,r⟩
    rintro ⟨create,rfl,maps,cases⟩
    dsimp only at create cases maps
    simp only [host.submit,core.slice.Slice.iter,bind_ok,create]
    rcases cases with ⟨flag,rfl⟩|⟨flag,stop,rfl⟩|⟨flag,ok,trace⟩
    · simp [flag]
    · simp [flag,stop]
    have checked := (routed maps.2).mpr ⟨rfl,trace⟩
    simp [flag,ok,checked]

end RustM4.Host
