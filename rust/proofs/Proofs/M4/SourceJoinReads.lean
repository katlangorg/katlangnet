import Proofs.M4.Builder
import Proofs.M4.Priority
import Proofs.M4.RootReturns

/-! A join reads back the declarations that a returned scan has logged.
The scan has already read each of these bodies and, for an alias, the
expression at its target. Both facts follow from the return alone, so
they hold for every graph and root. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel

namespace SourceJoinReads

open Access.Root

variable {g : graph.Graph} {s z : admission.order.Order} {i : graph.Instance}

private def Reads (g : graph.Graph) (i : graph.Instance) : Prop :=
  ∃ a, g.bodies.val[i.val]? = some a ∧
    ∀ n ref runtime, a.kind = .Alias n ref runtime → ∃ e, g.nodes.val[n.val]? = some e

private def Logged (g : graph.Graph) (s : admission.order.Order) : Prop :=
  ∀ i ∈ s.before.val, Reads g i

/-- The search for an alias head reads the body and then the initial
target. It follows any receivers only after that. -/
private theorem target_read {o} (run : admission.order.alias_head g i = .ok o) : Reads g i := by
  rw [admission.order.alias_head] at run
  obtain ⟨a,body,run⟩ := returned run
  refine ⟨a,(Admit.body_iff ..).mp body,fun n ref runtime kind => ?_⟩
  rw [kind] at run
  obtain ⟨_,walk,_⟩ := returned run
  rw [admission.order.alias_head_loop] at walk
  obtain ⟨e,read,_⟩ := returned walk
  exact ⟨e,(Admit.expr_iff ..).mp read⟩

private theorem members (g : graph.Graph) (i : graph.Instance) :
    ∀ it s, Returns (fun z => z.before = s.before)
      (admission.order.Order.record_loop it s g i) := by
  apply admission.order.Order.record_loop.fixpoint_induct g i
    (motive := fun loop => ∀ it s, Returns (fun z => z.before = s.before) (loop it s))
  · frame_admissible
  intro loop ih it s z run
  dsimp only at run
  obtain ⟨⟨o,rest⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    rfl
  | some m =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,t⟩,_,run⟩ := returned run
    simp only [uncurry_apply_pair] at run
    split at run
    · exact ih rest {s with members := t} z run
    split at run
    · exact ih rest {s with duplicate := some m, members := t} z run
    exact ih rest {s with members := t} z run

/-- Every recorded body goes through the head search, and no other
handle can be new in the log. A native body and a host level add none. -/
private theorem record {owner : Bool} (log : Logged g s)
    (run : admission.order.Order.record s g i owner = .ok z) : Logged g z := by
  rw [admission.order.Order.record] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨u,_⟩,stamp,run⟩ := returned run
  obtain ⟨o,head,run⟩ := returned run
  obtain ⟨v,write,run⟩ := returned run
  obtain ⟨it,_,run⟩ := returned run
  have kept : v.before = u.before := by
    cases o with
    | none =>
      cases Result.ok_injective write
      rfl
    | some =>
      obtain ⟨⟨_,_⟩,_,write⟩ := returned write
      cases Result.ok_injective write
      rfl
  intro j mem
  rw [members g i it v z run,kept] at mem
  split at stamp
  · obtain ⟨⟨_,_⟩,_,stamp⟩ := returned stamp
    obtain ⟨⟨_,_⟩,put,stamp⟩ := returned stamp
    cases Result.ok_injective stamp
    split at put
    · cases Result.ok_injective put
      exact log j mem
    obtain ⟨⟨_,_⟩,_,put⟩ := returned put
    obtain ⟨_,_,put⟩ := returned put
    obtain ⟨xs,push,put⟩ := returned put
    cases Result.ok_injective put
    change j ∈ xs.val at mem
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
    rcases mem with old|rfl
    · exact log j old
    exact target_read head
  cases Result.ok_injective stamp
  exact log j mem

/-- A skipped pending body leaves the log alone, whether or not it has
a parent to visit instead. -/
private theorem enter {p : preflight.Part} {w v : walk.Pending admission.order.Task} {all : Bool}
    (log : Logged g s) (run : admission.order.enter g s p w all = .ok (z,v)) : Logged g z := by
  cases p with
  | Body =>
    rw [admission.order.enter] at run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · split at run
      · obtain ⟨_,put,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        cases Result.ok_injective run
        exact record log put
      split at run
      · cases Result.ok_injective run
        exact log
      obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact log
    obtain ⟨_,put,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact record log put
  | Level =>
    rw [admission.order.enter] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,put,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact record log put
  | Expr | Rows | Head | Patterns =>
    rw [admission.order.enter] at run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact log

/-- The walk can start from any log of readable handles. Only a first
visit can extend it. -/
private theorem traversal (g : graph.Graph) (all : Bool) :
    ∀ w s marks, Logged g s →
      Returns (Logged g) (admission.order.traverse_loop w g all s marks) := by
  apply admission.order.traverse_loop.fixpoint_induct g all
    (motive := fun loop => ∀ w s marks, Logged g s → Returns (Logged g) (loop w s marks))
  · frame_admissible
  intro loop ih w s marks log z run
  dsimp only at run
  obtain ⟨⟨o,u⟩,_,run⟩ := returned run
  cases o with
  | none =>
    cases Result.ok_injective run
    exact log
  | some task =>
    cases task with
    | Enter =>
      obtain ⟨⟨fresh,next⟩,_,run⟩ := returned run
      cases fresh with
      | true =>
        obtain ⟨⟨t,v⟩,visit,run⟩ := returned run
        exact ih v t next (enter log visit) z run
      | false =>
        obtain ⟨⟨_,shared⟩,_,run⟩ := returned run
        exact ih u {s with shared := shared} next log z run
    | More =>
      obtain ⟨edge,_,run⟩ := returned run
      cases edge with
      | none =>
        obtain ⟨after,_,run⟩ := returned run
        exact ih u {s with after := after} marks log z run
      | some =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨v,_,run⟩ := returned run
        exact ih v s marks log z run

end SourceJoinReads

open SourceJoinReads in
/-- Every handle in the `before` log of a returned declaration scan
reads a body. If that body is an alias, its initial target reads an
expression. Nothing is claimed for a handle outside the log. -/
theorem source_join_reads {g : graph.Graph} {root : preflight.Part}
    {s : admission.order.Order} (scan : admission.order.declarations g root = .ok s) :
    ∀ i ∈ s.before.val, ∃ a, g.bodies.val[i.val]? = some a ∧
      ∀ n ref runtime, a.kind = .Alias n ref runtime →
        ∃ e, g.nodes.val[n.val]? = some e := by
  rw [admission.order.declarations,admission.order.traverse] at scan
  obtain ⟨_,make,scan⟩ := returned scan
  obtain ⟨marks,_,scan⟩ := returned scan
  obtain ⟨_,_,scan⟩ := returned scan
  obtain ⟨w,_,scan⟩ := returned scan
  obtain ⟨z,walk,scan⟩ := returned scan
  obtain ⟨_,_,scan⟩ := returned scan
  cases Result.ok_injective scan
  rw [admission.order.Order.new] at make
  obtain ⟨_,_,make⟩ := returned make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  exact traversal g false w _ marks (by simp [Logged]) z walk

end RustM4.Clauses
