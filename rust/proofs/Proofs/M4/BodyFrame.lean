import Proofs.M4.RootReturns
import Proofs.M4.Iteration

/-! State the common control structure once. The generated body pass
calls a copy of the same two loops on each ingress. Any postcondition
preserved by these two loops and by the four leaf calls survives the
body dispatch. Reading the body supplies the index bound. -/

namespace RustM4.Access.Root

open Aeneas.Std katlang_kernel exposure.collect.Flow

/- Extraction distributes the same two loops over the ingress and
definition cases. Check that the generated definitions actually agree. -/
private theorem loop1 : body_loop1 = body_loop0 := by rfl'
private theorem loop2 : body_loop2 = body_loop0 := by rfl'
private theorem loop4 : body_loop4 = body_loop0 := by rfl'
private theorem loop5 : body_loop5 = body_loop0 := by rfl'
private theorem loop6 : body_loop6 = body_loop0 := by rfl'
private theorem loop7 : body_loop7 = body_loop0 := by rfl'
private theorem loop8 : body_loop8 = body_loop3 := by rfl'
private theorem loop9 : body_loop9 = body_loop0 := by rfl'
private theorem loop10 : body_loop10 = body_loop0 := by rfl'
private theorem loop11 : body_loop11 = body_loop0 := by rfl'
private theorem loop12 : body_loop12 = body_loop0 := by rfl'
private theorem loop13 : body_loop13 = body_loop3 := by rfl'
private theorem loop14 : body_loop14 = body_loop0 := by rfl'
private theorem loop15 : body_loop15 = body_loop0 := by rfl'
private theorem loop16 : body_loop16 = body_loop0 := by rfl'
private theorem loop17 : body_loop17 = body_loop0 := by rfl'
private theorem loop18 : body_loop18 = body_loop3 := by rfl'
private theorem loop19 : body_loop19 = body_loop0 := by rfl'
private theorem loop20 : body_loop20 = body_loop0 := by rfl'
private theorem loop21 : body_loop21 = body_loop0 := by rfl'
private theorem loop22 : body_loop22 = body_loop0 := by rfl'
private theorem loop23 : body_loop23 = body_loop3 := by rfl'
private theorem loop24 : body_loop24 = body_loop0 := by rfl'
private theorem loop25 : body_loop25 = body_loop0 := by rfl'
private theorem loop26 : body_loop26 = body_loop0 := by rfl'
private theorem loop27 : body_loop27 = body_loop0 := by rfl'
private theorem loop28 : body_loop28 = body_loop3 := by rfl'
private theorem loop29 : body_loop29 = body_loop0 := by rfl'
private theorem loop30 : body_loop30 = body_loop0 := by rfl'
private theorem loop31 : body_loop31 = body_loop0 := by rfl'
private theorem loop32 : body_loop32 = body_loop0 := by rfl'
private theorem loop33 : body_loop33 = body_loop3 := by rfl'
private theorem loop34 : body_loop34 = body_loop0 := by rfl'
private theorem loop35 : body_loop35 = body_loop0 := by rfl'
private theorem loop36 : body_loop36 = body_loop0 := by rfl'
private theorem loop37 : body_loop37 = body_loop0 := by rfl'
private theorem loop38 : body_loop38 = body_loop3 := by rfl'
private theorem loop39 : body_loop39 = body_loop0 := by rfl'

set_option maxHeartbeats 5500000 in
theorem body_frame {P : exposure.Flow → Result exposure.Flow → Prop}
    {g : graph.Graph} {s : scope.Scopes} {facts : «structure».Facts}
    {map : overlay.Map} {id : graph.Instance} {root : Option graph.Instance}
    (pass : ∀ {α : Type} {x : exposure.Flow} {m : Result α} {k : α → Result exposure.Flow},
      (∀ a, m = .ok a → P x (k a)) → P x (Aeneas.Std.bind m k))
    (chain : ∀ {x : exposure.Flow} {m : Result exposure.Flow} {k : exposure.Flow → Result exposure.Flow},
      P x m → (∀ a, P a (k a)) → P x (Aeneas.Std.bind m k))
    (done : ∀ x, P x (.ok x))
    (reading : ∀ x m, P x (exposure.Flow.read x g m id))
    (opens : ∀ x, id.val < g.bodies.val.length → P x (exposure.paths.Flow.opens x g s facts map id))
    (rows : ∀ x it, id.val < g.bodies.val.length → P x (body_loop0 it x g s facts map id root id))
    (arms : ∀ x it, P x (body_loop3 it x id))
    (node : ∀ x n, id.val < g.bodies.val.length →
      P x (exposure.collect.Flow.expression x g s facts map (id,id) n))
    (referred : ∀ x n, P x (exposure.paths.Flow.reference x g s facts map id n)) (x : exposure.Flow) :
    P x (exposure.collect.Flow.body x g s facts map id root) := by
  simp only [exposure.collect.Flow.body,
    loop1,loop2,loop4,loop5,loop6,loop7,loop8,loop9,
    loop10,loop11,loop12,loop13,loop14,loop15,loop16,loop17,
    loop18,loop19,loop20,loop21,loop22,loop23,loop24,loop25,
    loop26,loop27,loop28,loop29,loop30,loop31,loop32,loop33,
    loop34,loop35,loop36,loop37,loop38,loop39]
  refine pass ?_
  intro b get
  have valid : id.val < g.bodies.val.length := by
    by_contra bad
    simp [graph.Graph.body,fetch,List.getElem?_eq_none (Nat.le_of_not_gt bad)] at get
  refine pass ?_
  intro l _
  rcases l.ingress with _|(_|_|_|m|_|_|_)
  all_goals dsimp only
  case' Member =>
    refine pass (m := «structure».Facts.recovered_member facts g m) ?_
    intro recovered _
    split
    · refine chain (reading x recovered) ?_
      intro y
      cases b.kind with
      | Alias target ref _ =>
        cases ref
        · exact done y
        · exact referred y target
      | _ => exact done y
  all_goals
    refine chain (opens x valid) ?_
    intro y
    cases b.kind
    all_goals
      first
      | (refine pass ?_; intro _ _; refine pass ?_; intro it _; exact rows y it valid)
      | (refine pass ?_; intro it _; exact arms y it)
      | (refine chain (node y _ valid) ?_
         intro z
         split
         · exact referred z _
         · exact done z)

end RustM4.Access.Root
