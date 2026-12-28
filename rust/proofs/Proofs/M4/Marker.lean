import Relations.M4.Marker
import Proofs.M4.Generate

namespace RustM4.Spread

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {m : overlay.Map} {n : graph.Node} {s : scope.Scopes}

theorem located {e} (run : graph.Graph.expr g n = .ok e) :
    g.nodes.val[n.val]? = some e := by
  cases h : g.nodes.val[n.val]? with
  | none => simp [graph.Graph.expr,fetch,h] at run
  | some a => rw [Result.ok_injective ((expression h).symm.trans run)]

theorem found {p} (run : overlay.Map.at m n = .ok p) :
    m.places.val[n.val]? = some p := by
  cases h : m.places.val[n.val]? with
  | none => simp [overlay.Map.at,fetch,h] at run
  | some a => rw [Result.ok_injective ((entry h).symm.trans run)]

theorem marked {flag} (run : rewrite.Rewrites.marked_call g m n = .ok flag) :
    invokedAt g m n = flag := by
  rw [rewrite.Rewrites.marked_call] at run
  obtain ⟨e,get,run⟩ := returned run
  have item := located get
  simp [invokedAt,item]
  cases h : e.term with
  | Dot v w x args y =>
    cases args with
    | some => simp [h] at run; exact run.symm
    | none =>
      simp [h] at run
      obtain ⟨p,read,run⟩ := returned run
      simp [found read,invoked]
      cases e : p.route with
      | Extension miss => cases miss <;> simp [e] at run <;> exact run.symm
      | _ => simp [e] at run; exact run.symm
  | _ => simp [h] at run; exact run.symm

theorem writtenAt {o} (run : overlay.Map.source m n = .ok o) : raw m n = o := by
  rw [overlay.Map.source] at run
  obtain ⟨p,read,run⟩ := returned run
  simp [raw,found read,written]
  cases e : p.origin <;> simp [e] at run <;> exact run

theorem site (s : scope.Scopes) (n : graph.Node) :
    scope.Scopes.site s n = .ok (position s n) := by
  simp [scope.Scopes.site,position,fetch]
  cases s.sites.val[n.val]? <;> rfl

/-- A result of the production search is the slot of the rules. The search
follows parents, so its end is not assumed here. -/
theorem placed {o : Option walk.Position} (run : scope.Scopes.position s n = .ok o) :
    Placed s n o := by
  have all : ∀ n, WP.dspec (scope.Scopes.position_loop n s) (Placed s n) := by
    dspec_induction scope.Scopes.position_loop
    intro loop ih n
    simp only [site,bind_ok]
    cases here : position s n with
    | none => simpa using Placed.absent here
    | some p =>
      cases up : p.parent with
      | none => simpa [up] using Placed.stays here fun _ => up
      | some q =>
        cases kind : p.position with
        | Grace =>
          simp only [up,kind,bind_ok]
          exact WP.dspec_mono (ih q) fun r done => .marker here kind up done
        | _ => simpa [up,kind] using Placed.stays here (by simp [kind])
  have done := all n
  rw [show scope.Scopes.position_loop n s = .ok o from run] at done
  simpa using done

theorem Placed.same {a b : Option walk.Position} (l : Placed s n a) (r : Placed s n b) :
    a = b := by
  induction l generalizing b with
  | absent no =>
    cases r with
    | absent _ => rfl
    | stays here _ => rw [no] at here; cases here
    | marker here _ _ _ => rw [no] at here; cases here
  | stays here last =>
    cases r with
    | absent no => rw [here] at no; cases no
    | stays there _ => rw [here] at there; cases there; rfl
    | marker there kind up _ =>
      rw [here] at there
      cases there
      rw [last kind] at up
      cases up
  | marker here kind up _ ih =>
    cases r with
    | absent no => rw [here] at no; cases no
    | stays there last =>
      rw [here] at there
      cases there
      rw [last kind] at up
      cases up
    | marker there _ up' rest =>
      rw [here] at there
      cases there
      rw [up] at up'
      cases up'
      exact ih rest

/-- The rules choose at most one marker for an occurrence. -/
theorem Chosen.same {out : graph.Node} {marker a b : Option graph.Member}
    (l : Chosen s m g n out marker a) (r : Chosen s m g n out marker b) : a = b := by
  cases l with
  | plain no => cases r <;> simp [no]
  | read no =>
    cases r with
    | slot yes _ _ => rw [no] at yes; cases yes
    | _ => rfl
  | made no =>
    cases r with
    | slot _ yes _ => rw [no] at yes; cases yes
    | _ => rfl
  | slot yes here at' =>
    cases r with
    | plain no => simp [no]
    | read no => rw [no] at yes; cases yes
    | made no => rw [no] at here; cases here
    | slot _ there at'' =>
      rw [here] at there
      cases there
      rw [at'.same at'']

end RustM4.Spread
