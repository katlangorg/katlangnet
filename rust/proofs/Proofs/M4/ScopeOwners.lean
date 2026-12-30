import Proofs.M4.ScopeAddresses
import Proofs.M4.Census

/-! Entering a body marks it once. Recording a lexical site cannot
remove an earlier owner or redirect the recorded source of an
inline open. Both facts also hold for a shared suffix of work. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel Host.Storage Structural

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {l o : scope.Level} {e : scope.Entry} {a : graph.Algorithm}
  {n : graph.Node} {q : graph.Expression}
  {r : scope.Occurrence} {ts jobs : Jobs}

structure Retains (s t : scope.Scopes) : Prop where
  levels : ∀ i, hasParent s i → hasParent t i
  sites : ∀ (k : graph.Node) x, s.sites.val[k.val]? = some (some x) →
    t.sites.val[k.val]? = some (some x)

private theorem remembers {xs : Vertices} {i j : graph.Instance} {old next : scope.Level}
    (hit : xs[i.val]? = some old) (kept : old.ingress ≠ none → next.ingress ≠ none)
    (present : marker xs j ≠ none) : marker (xs.set i.val next) j ≠ none := by
  by_cases eq : i.val = j.val
  · have bound := (List.getElem?_eq_some_iff.mp hit).choose
    simp [marker,←eq,hit] at present
    simpa [marker,←eq,bound] using kept present
  simpa [marker,eq] using present

theorem Attached.retains (empty : s.sites.val[n.val]? = some none)
    (here : s.levels.val[r.owner.val]? = some l) (record : Attached s n r l t) :
    Retains s t := by
  obtain ⟨_,_,set⟩ := record.levels
  constructor
  · intro j known
    rw [seen,set]
    exact remembers here (fun h => h) (seen.mp known)
  intro k x occupied
  have ne : n.val ≠ k.val := by
    intro eq
    rw [←eq,empty] at occupied
    cases occupied
  rwa [record.sites,List.getElem?_set_ne ne]

theorem Enrolled.retains (slot : Fresh g s e a l o ts)
    (placed : Enrolled g p s e a l o t jobs) :
    Retains s t ∧ hasParent t e.body := by
  obtain ⟨rows,k,cs,_,_,set,_⟩ := placed.placed
  let first := layer l e a p rows k s.earlier o t.order
  have separate : e.body.val ≠ (container s e).val := fun h =>
    slot.separate (UScalar.eq_of_val_eq h)
  have here : (s.levels.val.set e.body.val first)[(container s e).val]? = some o := by
    simp [separate,slot.ancestor]
  refine ⟨⟨?_,fun _ _ h => by rwa [placed.sites]⟩,?_⟩
  · intro j known
    rw [seen,set]
    refine remembers here (fun h => h) ?_
    exact remembers slot.level (by simp [layer]) (seen.mp known)
  rw [seen,set]
  refine remembers here (fun h => h) ?_
  have bound := (List.getElem?_eq_some_iff.mp slot.level).choose
  simp [marker,layer,bound]

def Ancestors (s : scope.Scopes) (e : scope.Entry) : Prop :=
  match e.ingress with
  | .Arm family _ => hasParent s family
  | .Inline k => ∃ x, s.sites.val[k.val]? = some (some x) ∧ hasParent s x.owner
  | _ => True

def Anchored (g : graph.Graph) (s : scope.Scopes) : scope.Task → Prop
  | .Enter e => e.body.val < g.bodies.val.length ∧ e.signature.val < g.patterns.val.length ∧
      hasParent s e.parent ∧ Ancestors s e
  | .Children n r _ | .Visit n r => n.val < g.nodes.val.length ∧ hasParent s r.owner

theorem Retains.move (keep : Retains s t) {task} (valid : Anchored g s task) :
    Anchored g t task := by
  cases task with
  | Visit | Children => exact ⟨valid.1,keep.levels _ valid.2⟩
  | Enter e =>
    obtain ⟨body,list,up,extra⟩ := valid
    refine ⟨body,list,keep.levels _ up,?_⟩
    unfold Ancestors at extra ⊢
    cases kind : e.ingress <;> rw [kind] at extra
    case Arm => exact keep.levels _ extra
    case Inline =>
      obtain ⟨x,hit,owner⟩ := extra
      exact ⟨x,keep.sites _ _ hit,keep.levels _ owner⟩
    all_goals exact trivial

end RustM4.Ownership
