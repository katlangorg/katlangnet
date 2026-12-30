import Proofs.M4.WiringProjection
import Proofs.M4.WiringFamily
import Proofs.M4.ShellRecords
import Proofs.M4.AbsentMembers

/-! Address bounds for published properties, assignment holders and
clause groups. The proof follows the group's address in the parsed
table, independently of other properties with the same spelling. -/

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

open ParserRoom

variable {text : Slice U16} {owner : graph.Instance} {tree : raw.Tree} {scope : raw.Scope}

def Heads (tree : raw.Tree) := ∀ cs ∈ tree.groups.val, ∀ c ∈ cs.branches.val,
  c.parameters.val < tree.patterns.val.length

structure Placed (r : lower.Region) (tree : raw.Tree) (g : graph.Graph) : Prop where
  free : Shells.Links tree
  heads : Heads tree
  bodies : r.bodies.val + tree.bodies.val.length ≤ g.bodies.val.length
  lists : r.patterns.val + tree.patterns.val.length ≤ g.patterns.val.length

theorem Placed.later (ok : Placed r tree g) (step : Step g h) : Placed r tree h :=
  ⟨ok.free,ok.heads,ok.bodies.trans step.bodies,ok.lists.trans step.lists⟩

theorem Placed.body {id : raw.Body} (ok : Placed r tree g)
    (low : id.val < tree.bodies.val.length) (call : lower.Region.body r id = .ok i) :
    i.val < g.bodies.val.length :=
  Wiring.body ((Nat.add_lt_add_left low _).trans_le ok.bodies) call

theorem Placed.clause {cs c} (ok : Placed r tree g) (occurs : cs ∈ tree.groups.val)
    (seen : c ∈ cs.branches.val) : Clause r g c :=
  ⟨(Nat.add_lt_add_left (ok.free.arms _ occurs _ seen).1 _).trans_le ok.bodies,
    (Nat.add_lt_add_left (ok.heads _ occurs _ seen) _).trans_le ok.lists⟩

private theorem members {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h)
    (atScope : scope ∈ tree.bodies.val) (subset : ds ⊆ scope.declarations.val)
    (ok : Placed r tree g) : EagerStep g h := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons d ds ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    have mem := subset (List.mem_cons_self ..)
    have tail : ds ⊆ scope.declarations.val := fun _ hit => subset (List.mem_cons_of_mem _ hit)
    cases d with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,loc,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      have inside := ok.body (ok.free.props _ atScope _ mem _ _ _ _ rfl).1 loc
      have step := (EagerStep.names g names).trans (EagerStep.declared store inside)
      exact step.trans (ih more call tail (ok.later step.toStep))
    | Assignment serial row id b =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,loc,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have inside := ok.body (ok.free.assign atScope mem).2 loc
      have hold := EagerStep.revise edit {a with assignment := some (.Holder row)} (fun h => h) rfl
        fun old => ⟨old.parent,old.head,old.signature,old.arms⟩
      have start := (EagerStep.names g names).trans hold
      have first := start.trans (EagerStep.declared store (inside.trans_le start.bodies))
      have step := first.trans (EagerStep.assignment enter)
      exact step.trans (ih more call tail (ok.later step.toStep))
    | Clauses id =>
      obtain ⟨o,read,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,start,call⟩ := returned call
        have selected : tree.groups.val[id.val]? = some cs := by
          simpa only [fetch,deref_val,Result.ok.injEq] using read
        have step := EagerStep.family start fun c seen => ok.clause (List.mem_of_getElem? selected) seen
        exact step.trans (ih more call tail (ok.later step.toStep))

theorem EagerStep.owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h)
    (subset : ss ⊆ tree.bodies.val) (ok : Placed r tree g) : EagerStep g h := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact .refl _
  | cons a ss ih =>
    obtain ⟨j,read,tail,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound
    have mem : a ∈ tree.bodies.val := subset (List.mem_cons_self ..)
    have placed := members (rest_start _) step mem (by simp [deref_val]) ok
    apply placed.trans
    exact ih (it := j) tail (by omega) call (fun _ m => subset (List.mem_cons_of_mem _ m))
      (ok.later placed.toStep)

theorem Full.owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h)
    (subset : ss ⊆ tree.bodies.val) (ok : Placed r tree g) : Full g h :=
  (EagerStep.owners rest bound call subset ok).toFull

theorem owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r text tree it g = .ok h)
    (subset : ss ⊆ tree.bodies.val) (ok : Placed r tree g) : Step g h :=
  (Full.owners rest bound call subset ok).toStep

end RustM4.Configured.Absent.Wiring
