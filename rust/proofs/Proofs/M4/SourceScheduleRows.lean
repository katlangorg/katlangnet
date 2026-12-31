import Proofs.M4.SourceScheduleMembers
import Proofs.M4.SourceScheduleSaves

/-! The selection stores original node handles by owner. An empty
slot ends the query. Both extracted traversals stop asking for roles
once the first waiting operand is found. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel RustM2 materialization.undecided

private def scan (it : Iter graph.Node) (g : graph.Graph) (r : signature.roles.References)
    (u : signature.System) (b : Bool) (out : Bool) : Prop :=
  waits_loop0 it g r.scopes r.facts r.map u.units u.equations u.earlier u.uses
    u.signatures u.conflicts u.order u.rows b = .ok out ∧
  waits_loop1 it g r.scopes r.facts r.map u.units u.equations u.earlier u.uses
    u.signatures u.conflicts u.order u.rows b = .ok out

variable {g : graph.Graph} {r : signature.roles.References} {u : signature.System}
  {c : signature.Selection} {i : graph.Instance}

def Operands (g : graph.Graph) (r : signature.roles.References) (u : signature.System)
    (xs : List graph.Node) : Prop :=
  ∀ n ∈ xs, n.val < u.uses.val.length ∧ Consults g r n

private theorem queried {it : Iter graph.Node} {xs : List graph.Node}
    (tail : Rest it xs) (table : Recoveries g r.facts) (safe : Operands g r u xs) (b : Bool) :
    ∃ out, scan it g r u b out := by
  induction xs generalizing it b with
  | nil =>
    refine ⟨b,?_⟩
    rw [scan,waits_loop0,waits_loop1,exhausted tail]
    simp only [bind_ok,uncurry_apply_pair,and_self]
  | cons n xs ih =>
    obtain ⟨next,step,rest⟩ := more tail
    have later : Operands g r u xs := fun j h => safe j (List.mem_cons_of_mem n h)
    cases b with
    | true =>
      obtain ⟨y,h⟩ := ih rest later true
      refine ⟨y,?_⟩
      unfold scan at h ⊢
      rw [waits_loop0,waits_loop1]
      simp only [step,bind_ok,uncurry_apply_pair,ite_true]
      exact h
    | false =>
      obtain ⟨small,valid⟩ := safe n List.mem_cons_self
      let v := u.uses.val[n.val]'small
      have read : signature.System.usage u n = .ok v := by
        simp [signature.System.usage,fetch,List.getElem?_eq_getElem small,v]
      obtain ⟨y,wait⟩ := role_read table valid v.role
      obtain ⟨out,h⟩ := ih rest later y
      refine ⟨out,?_⟩
      unfold scan at h ⊢
      rw [waits_loop0,waits_loop1]
      simp only [step,bind_ok,uncurry_apply_pair,Bool.false_eq_true,↓reduceIte]
      simp only [read,bind_ok,wait]
      cases y <;> exact h

def ListedOperands (g : graph.Graph) (r : signature.roles.References)
    (u : signature.System) (i : graph.Instance) : Prop :=
  ∀ xs, u.rows.val[i.val]? = some xs → Operands g r u xs.val

private theorem two_paths (table : Recoveries g r.facts)
    (safe : ListedOperands g r u i) {xs : Vec graph.Node}
    (read : u.rows.val[i.val]? = some xs) :
    ∃ b, scan ⟨alloc.vec.Vec.deref xs,0⟩ g r u false b :=
  queried (xs := xs.val) (by simp [Rest]) table (safe xs read) false

/-- Only the lone-row route calls formation. Once either the link
or the endpoint is pending there is no further query. -/
theorem waits_read (table : Recoveries g r.facts)
    (safe : ListedOperands g r c.system i) {v : «structure».Summary}
    (stored : r.facts.summaries.val[i.val]? = some v)
    (lone : v.row ≠ none → ∃ link ep,
      «structure».queries.Facts.formation r.facts g i = .ok (link,ep)) :
    ∃ b, waits g r c i = .ok b := by
  rw [waits,«structure».queries.Facts.lone,Lookup.summary stored,bind_ok,bind_ok]
  cases row : v.row with
  | none =>
    simp only [core.option.Option.is_some,Option.isSome,Bool.false_eq_true,↓reduceIte,
      fetch,deref_val,bind_ok]
    cases hit : c.system.rows.val[i.val]? with
    | none => exact ⟨_,rfl⟩
    | some xs =>
      obtain ⟨b,_,run⟩ := two_paths table safe hit
      exact ⟨b,by simp only [core.slice.Slice.iter,bind_ok,run]⟩
  | some n =>
    obtain ⟨link,ep,call⟩ := lone (by simp [row])
    simp only [core.option.Option.is_some,Option.isSome,ite_true,call,bind_ok,uncurry_apply_pair]
    cases hit : c.system.rows.val[i.val]? with
    | none =>
      cases link <;> cases ep <;>
        simp only [bind_ok,Bool.false_eq_true,↓reduceIte,fetch,deref_val,hit] <;> exact ⟨_,rfl⟩
    | some xs =>
      obtain ⟨b,run,_⟩ := two_paths table safe hit
      cases link <;> cases ep <;>
        simp only [bind_ok,Bool.false_eq_true,↓reduceIte,fetch,deref_val,hit,
          core.slice.Slice.iter] <;> first | exact ⟨_,rfl⟩ | exact ⟨_,run⟩

end RustM4.Configured.Schedule
