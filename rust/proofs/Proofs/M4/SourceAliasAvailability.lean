import Proofs.M4.SourceAliasAvailabilityBody
import Proofs.M4.Transport
import Proofs.M4.HeadFamily
import Relations.M4.SourceAdmission

/-! Availability of alias definitions in the returned production rewrite.
A pending clause can occur in the order. The structural summary is still
the original one even after earlier edits to this or another body.
The claims concern successful returns in the pinned Aeneas translation. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Access.Root

variable {g h : graph.Graph} {s : scope.Scopes} {f : «structure».Facts}
    {sel : signature.Selection} {m u : overlay.Map} {t v : budget.Meter}
    {w z : rewrite.Rewrites}

namespace SourceAliasAvailability

private def Invariant (f : «structure».Facts) (g : graph.Graph) : Prop :=
  ∀ (j : graph.Instance) b, g.bodies.val[j.val]? = some b → b.pending = true →
    b.kind = .Branch ∧ ∀ y, f.summary j = .ok y → y.row = none ∧ y.link = .Calculation

private theorem afterBody {i} (prior : Invariant f g)
    (run : rewrite.Rewrites.body w g m s sel i t = .ok (z,h,u,v)) : Invariant f h := by
  intro j b read pending
  obtain ⟨a,old,flag,kind⟩ := body run j b read
  obtain ⟨branch,summary⟩ := prior j a old (flag.trans pending)
  exact ⟨kind.symm.trans branch,summary⟩

/-- An empty row rules out both recovered markers and runtime rows.
Hoisting also returns a calculation, regardless of the current graph. -/
private theorem calculation {i link ep}
    (summary : ∀ y, f.summary i = .ok y → y.row = none ∧ y.link = .Calculation)
    (formed : «structure».queries.Facts.formation f g i = .ok (link,ep)) :
    link = .Calculation := by
  rw [«structure».queries.Facts.formation] at formed
  obtain ⟨y,read,formed⟩ := returned formed
  obtain ⟨row,kind⟩ := summary y read
  cases hoisted : y.hoisted <;> simp [hoisted,row,kind] at formed <;> exact formed.1.symm

private theorem afterAlias {i} (prior : Invariant f g)
    (run : rewrite.alias g m f sel i = .ok h) : Invariant f h := by
  have stored : ∃ a, g.bodies.val[i.val]? = some a := by
    rw [rewrite.alias] at run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨a,lookup,_⟩ := returned run
    exact ⟨a,(Admit.body_iff ..).mp lookup⟩
  obtain ⟨a,read⟩ := stored
  rcases Transport.publish read run with rfl | ⟨n,r,live,transport,change⟩
  · exact prior
  intro j b hit pending
  by_cases same : j = i
  · subst j
    rw [Option.some.inj (hit.symm.trans change.here)] at pending
    obtain ⟨link,ep,_,formed,allowed,_⟩ := transport.answers
    have eq := calculation (prior i a read pending).2 formed
    subst link
    exact False.elim allowed
  rw [change.others j same] at hit
  exact prior j b hit pending

private abbrev Prepared (f : «structure».Facts)
    (call : Result (graph.Graph × overlay.Map × budget.Meter × rewrite.Rewrites)) :=
  Returns (fun p => Invariant f p.1) call

set_option maxHeartbeats 850000 in
/-- Every exit keeps the invariant, including a failed spend before a
body and a stop after its partially rewritten rows and alias decision. -/
private theorem preparedLoop {s f b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o} :
    ∀ it g m meter result, Invariant f g →
      Prepared f (rewrite.prepared_loop it g m s f b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2
        v8 v9 v10 v11 i3 i4 o meter result) := by
  apply rewrite.prepared_loop.fixpoint_induct s f b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2
    v8 v9 v10 v11 i3 i4 o
    (motive := fun loop => ∀ it g m meter result, Invariant f g →
      Prepared f (loop it g m meter result))
  · frame_admissible
  intro loop ih it g m meter result prior
  dsimp only
  intro out run
  obtain ⟨⟨_,next⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · cases Result.ok_injective run
    exact prior
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · exact ih next g m meter result prior out run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact prior
  obtain ⟨⟨w,h,u,v⟩,rewriteBody,run⟩ := returned run
  obtain ⟨k,convert,run⟩ := returned run
  have kept := afterAlias (afterBody prior rewriteBody) convert
  split at run
  · cases Result.ok_injective run
    exact kept
  exact ih next k u v w kept out run

private theorem conclude (inv : Invariant f g) :
    (∀ (j : graph.Instance) b, g.bodies.val[j.val]? = some b → b.pending = true → b.kind = .Branch) ∧
    ∀ j target, HostRules.target g j = some target → Completion.available g (.Body j) = true := by
  refine ⟨fun j b read wait => (inv j b read wait).1,?_⟩
  intro j target found
  obtain ⟨b,_,_,read,kind⟩ := HostRules.target_alias found
  unfold HostRules.body at read
  simp only [Completion.available,read]
  cases wait : b.pending with
  | false => rfl
  | true =>
    have branch := (inv j b read wait).1
    rw [kind] at branch
    contradiction

end SourceAliasAvailability

open SourceAliasAvailability

variable (branches : ∀ (j : graph.Instance) b, g.bodies.val[j.val]? = some b →
    b.pending = true → b.kind = .Branch)
    (summaries : ∀ (j : graph.Instance) b, g.bodies.val[j.val]? = some b →
      b.pending = true → ∀ y, f.summary j = .ok y → y.row = none ∧ y.link = .Calculation)

include branches summaries

private theorem initial : Invariant f g :=
  fun j b read pending => ⟨branches j b read pending,summaries j b read pending⟩

/-- Even a diagnostic prefix leaves every alias definition available. -/
theorem source_alias_prepared (run : rewrite.prepared g m s f sel t w = .ok (h,u,v,z)) :
    (∀ (j : graph.Instance) b, h.bodies.val[j.val]? = some b → b.pending = true → b.kind = .Branch) ∧
    ∀ j target, HostRules.target h j = some target → Completion.available h (.Body j) = true := by
  rw [rewrite.prepared] at run
  obtain ⟨it,_,run⟩ := returned run
  exact conclude (preparedLoop it g m t w (initial branches summaries) _ run)

/-- The full entry point can also skip rewriting entirely. -/
theorem source_alias_applied (run : rewrite.apply g m s f sel t = .ok (z,h,u,v)) :
    (∀ (j : graph.Instance) b, h.bodies.val[j.val]? = some b → b.pending = true → b.kind = .Branch) ∧
    ∀ j target, HostRules.target h j = some target → Completion.available h (.Body j) = true := by
  rw [rewrite.apply] at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run
      exact conclude (initial branches summaries)
    obtain ⟨⟨_,_,_,_⟩,step,run⟩ := returned run
    cases Result.ok_injective run
    exact source_alias_prepared branches summaries step
  cases Result.ok_injective run
  exact conclude (initial branches summaries)

end RustM4.SourceAdmission
