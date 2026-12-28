import Relations.M4.ClauseRequest
import Proofs.M4.Iteration
import Proofs.Unicode

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2

private theorem next_request (s : modules.source.Modules) (body : graph.Instance)
    (family : graph.Instance) (index : Usize)
    {it : Iter modules.source.PendingBody} {xs : List modules.source.PendingBody}
    (tail : Rest it xs) :
    materialization.requested_loop it s.enabled s.syntax_blocked s.missing s.cancelled s.requests
      s.sources s.splices s.deferred s.aggregate s.published body family index =
        .ok (find s body ⟨family,index⟩ xs) := by
  induction xs generalizing it with
  | nil => rw [materialization.requested_loop,exhausted tail,bind_ok]; rfl
  | cons x xs ih =>
    obtain ⟨j,step,next⟩ := more tail
    rw [materialization.requested_loop,step,bind_ok]
    by_cases hit : x.body = body
    · by_cases localUnit : x.owner = 0#usize
      · simp [hit,find,site,modules.source.Modules.source,localUnit]
      cases source : s.sources.val[x.owner.val - 1]? <;>
        simp [hit,find,site,modules.source.Modules.source,localUnit,lift,fetch,RustM3.sub_val,source]
    simpa [find,hit] using ih next

/-- Request eligibility and blame are total, even on an invalid handle.
No well-formedness of the analysis is required. -/
theorem requests (a : Analysis) (body : graph.Instance) :
    materialization.requested a body = .ok (request a body) := by
  cases accepted : a.deferred.admitted with
  | false => simp [materialization.requested,request,accepted]
  | true =>
    cases found : a.scopes.levels.val[body.val]? with
    | none => simp [materialization.requested,request,accepted,scope.Scopes.entered,fetch,found]
    | some l =>
      by_cases zero : l.serial = 0#usize
      · simp [materialization.requested,request,accepted,scope.Scopes.entered,fetch,found,zero]
      simp only [materialization.requested,request,accepted,↓reduceIte,scope.Scopes.entered,
        scope.Scopes.level,fetch,deref_val,found,bind_ok,bne_iff_ne,ne_eq,zero,not_false_eq_true]
      cases l.ingress with
      | none => rfl
      | some k =>
        cases k <;> try rfl
        rename_i family index
        simp only [core.slice.Slice.iter,bind_ok]
        simpa using next_request a.modules body family index
          (rest_start (alloc.vec.Vec.deref a.modules.deferred))

/-- The clause entry consults the production request decision. No selection
is possible through this entry after that decision fails. -/
theorem plain (a : Analysis) (body : graph.Instance) (table : modules.source.Inputs) :
    materialization.select_clause a body table =
      (match request a body with
      | none => .ok none
      | some r => do
        let b ← materialization.select a r table
        .ok (some b)) := by
  simp only [materialization.select_clause,materialization.select_for,requests,bind_ok]
  cases request a body with
  | none => simp only [bind_ok]
  | some r => simp only [Aeneas.Std.bind_assoc,bind_ok,uncurry_apply_pair]

theorem refused_host (a : Analysis) (body : graph.Instance) (table : modules.source.Inputs)
    (host : admission.joining.Submitted) (refused : host.result ≠ .Admitted) :
    materialization.select_for a body table (some host) = .ok none := by
  rw [materialization.select_for]
  cases h : host.result <;> simp_all

/-- An admitted host compares its copied declarations with the same
body on the same analysis. The source selection precedes the comparison. -/
theorem paired (a : Analysis) (body : graph.Instance) (table : modules.source.Inputs)
    (host : admission.joining.Submitted) (admitted : host.result = .Admitted) :
    materialization.select_for a body table (some host) =
      (match request a body with
      | none => .ok none
      | some r => do
        let b ← materialization.select a r table
        let h ← admission.joining.Submitted.join host b body r.«import»
        .ok (some (b,some h))) := by
  have same : {host with result := admission.Verdict.Admitted} = host := by rw [←admitted]
  simp only [materialization.select_for,admitted,bind_ok,uncurry_apply_pair,↓reduceIte,requests,same]
  cases request a body <;> rfl

/-- No host-side join or selected analysis on an invalid handle. -/
theorem invalid (a : Analysis) (body : graph.Instance) (table : modules.source.Inputs)
    (missing : request a body = none) (submitted : Option admission.joining.Submitted) :
    materialization.select_clause a body table = .ok none ∧
    materialization.select_for a body table submitted = .ok none := by
  constructor
  · rw [plain,missing]
  cases submitted with
  | none => simp [materialization.select_for,requests,missing]
  | some host =>
    by_cases ok : host.result = .Admitted
    · rw [paired a body table host ok,missing]
    exact refused_host a body table host ok

private theorem skipped (host : admission.joining.Submitted) (admitted : host.result = .Admitted)
    (b : Analysis) (stop : b.admission ≠ some .Admitted)
    (body : graph.Instance) (origin : Option graph.Site) :
    admission.joining.Submitted.join host b body origin = .ok host := by
  have same : {host with result := admission.Verdict.Admitted} = host := by rw [←admitted]
  simp only [admission.joining.Submitted.join,admitted,bind_ok,uncurry_apply_pair,↓reduceIte,same]
  split
  · rfl
  cases v : b.admission with
  | none => rfl
  | some result =>
    cases result <;> try rfl
    exact (stop v).elim

/-- Failed selection cannot update an admitted host's declarations.
The source observation fixes the complete returned analysis. -/
theorem unchanged {a b : Analysis} {body : graph.Instance} {table : modules.source.Inputs}
    (selected : materialization.select_clause a body table = .ok (some b))
    (stop : b.admission ≠ some .Admitted)
    (host : admission.joining.Submitted) (admitted : host.result = .Admitted) :
    materialization.select_for a body table (some host) = .ok (some (b,some host)) := by
  rw [plain] at selected
  rw [paired a body table host admitted]
  cases r : request a body with
  | none => simp [r] at selected
  | some req =>
    rw [r] at selected
    obtain ⟨x,call,last⟩ := returned selected
    cases Option.some.inj (Result.ok_injective last)
    simp only [call,bind_ok,skipped host admitted _ stop]

end RustM4.Clauses
