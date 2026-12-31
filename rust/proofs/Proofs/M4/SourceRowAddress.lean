import Proofs.M4.SourceCopyBatch

/-! A declaration scan does not enumerate every allocated row slot.
Each reachable use comes from a field of an algorithm or expression.
These fields are counted by the admission meter, even when a list is
empty or the same list is used with both row flags. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Host.Storage HostRules Structural RustM2

namespace RowAddress

def expression (t : graph.Term) : Option Part :=
  match t with
  | .Capture r | .Call _ r | .Dot _ _ _ (some r) _ => some (.Rows r false)
  | .List r | .Select _ r => some (.Rows r true)
  | _ => none

def slots (g : graph.Graph) : List Part :=
  (addresses g.bodies).map preflight.Part.Body ++
  (addresses g.nodes).map preflight.Part.Expr ++
  (addresses g.patterns).map preflight.Part.Head ++
  (addresses g.patterns).map preflight.Part.Patterns ++
  g.bodies.val.map (fun a => preflight.Part.Rows a.opens false) ++
  g.bodies.val.map (fun a => preflight.Part.Rows a.output false) ++
  g.nodes.val.filterMap (fun e => expression e.term)

theorem size (g : graph.Graph) : (slots g).length ≤ 3 * nodeUnits g := by
  have count := List.length_filterMap_le (f := fun e : graph.Expression => expression e.term)
    (l := g.nodes.val)
  simp only [slots,List.length_append,List.length_map,addresses,List.length_ofFn,nodeUnits]
  omega

variable {g : graph.Graph} {e : Arc} {r : graph.Rows} {flag : Bool} {k : Usize}

private theorem fromTerm {i : graph.Node} (part : e.part = .Rows r flag)
    (call : preflight.edges.expression g i k = .ok (some e)) :
    ∃ a ∈ g.nodes.val, expression a.term = some (.Rows r flag) := by
  rw [preflight.edges.expression] at call
  obtain ⟨a,read,call⟩ := returned call
  refine ⟨a,List.mem_of_getElem? ((Admit.expr_iff ..).mp read),?_⟩
  generalize a.term = t at call ⊢
  cases t <;> simp only at call
  case Dot =>
    split at call
    · simp [preflight.edges.one] at call; subst e; cases part
    · simp [preflight.edges.one] at call; subst e; cases part
    · split at call <;> simp [preflight.edges.one] at call
      subst e
      exact congrArg some part
    · simp at call
  case Call | Select =>
    split at call <;> simp [preflight.edges.one] at call <;> subst e
    · cases part
    exact congrArg some part
  case Capture | List =>
    split at call <;> simp [preflight.edges.one] at call
    subst e
    exact congrArg some part
  case Block =>
    split at call
    · simp [preflight.edges.one] at call; subst e; cases part
    obtain ⟨o,_,call⟩ := returned call
    rcases o with _|⟨_,_⟩ <;> simp [preflight.edges.one] at call
    subst e
    cases part
  all_goals
    obtain ⟨o,_,call⟩ := returned call
    rcases o with _|⟨_,_⟩ <;> simp [preflight.edges.one] at call
    subst e
    cases part

private theorem fromBody {i : graph.Instance} (part : e.part = .Rows r flag)
    (call : preflight.edges.child g (.Body i) k true = .ok (some e)) :
    ∃ a ∈ g.bodies.val, preflight.Part.Rows r flag = .Rows a.opens false ∨
      preflight.Part.Rows r flag = .Rows a.output false := by
  change preflight.edges.body g i k true = _ at call
  rw [preflight.edges.body] at call
  obtain ⟨a,found,call⟩ := returned call
  have read := (Admit.body_iff ..).mp found
  refine ⟨a,List.mem_of_getElem? read,?_⟩
  have fields : preflight.edges.members g i k = .ok (some e) := by
    cases h : a.parent <;> rw [h] at call
    · exact call
    simp only [ite_true] at call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    simp only [lift,bind_ok] at call
    split at call
    · simp [preflight.edges.one] at call; subst e; cases part
    exact call
  rw [preflight.edges.members,found,bind_ok] at fields
  split at fields
  · simp [preflight.edges.one] at fields
    subst e
    exact .inl part.symm
  simp only [lift,bind_ok] at fields
  obtain ⟨o,_,fields⟩ := returned fields
  cases o with
  | some =>
    obtain ⟨_,_,fields⟩ := returned fields
    obtain ⟨_,_,fields⟩ := returned fields
    split at fields <;> cases Result.ok_injective fields <;> cases part
  | none =>
    simp only [payload_edges read,Result.ok.injEq] at fields
    have mem := List.mem_of_getElem? fields
    cases h : a.kind with
    | Family =>
      simp only [payload,h,arms,List.mem_flatMap] at mem
      obtain ⟨_,_,one⟩ := mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at one
      rcases one with rfl|rfl <;> cases part
    | Alias =>
      simp [payload,h] at mem
      subst e
      cases part
    | _ =>
      simp [payload,h] at mem
      rcases mem with rfl|rfl
      · exact .inr part.symm
      cases part

def Direct (g : graph.Graph) (xs : List Part) :=
  ∀ r flag, preflight.Part.Rows r flag ∈ xs → ∃ p k e,
    preflight.edges.child g p k true = .ok (some e) ∧ e.part = .Rows r flag

private theorem fromChild {p : Part} (empty : g.levels.val = [])
    (call : preflight.edges.child g p k true = .ok (some e))
    (part : e.part = .Rows r flag) : preflight.Part.Rows r flag ∈ slots g := by
  cases p with
  | Body =>
    obtain ⟨a,hit,kind⟩ := fromBody part call
    unfold slots
    apply List.mem_append_left
    rcases kind with h|h <;> rw [h]
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hit))
    exact List.mem_append_right _ (List.mem_map_of_mem hit)
  | Level => simp [preflight.edges.child,graph.Graph.level,fetch,empty] at call
  | Expr =>
    exact List.mem_append_right _ (List.mem_filterMap.mpr (fromTerm part call))
  | Rows =>
    rw [preflight.edges.child,preflight.edges.row] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨o,_,call⟩ := returned call
    cases o <;> simp [preflight.edges.one] at call
    subst e
    cases part
  | Head =>
    rw [preflight.edges.child] at call
    split at call <;> simp [preflight.edges.one] at call
    subst e
    cases part
  | Patterns =>
    rw [preflight.edges.child,preflight.edges.nested] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨o,_,call⟩ := returned call
    cases o with
    | none => simp at call
    | some a =>
      cases h : a.kind <;> simp [h,preflight.edges.one] at call <;>
        subst e <;> cases part

theorem capacity {xs : List Part} (empty : g.levels.val = [])
    (each : ∀ q ∈ xs, Finished g xs q) (incoming : Direct g xs)
    (once : xs.Nodup) : xs.length ≤ 3 * nodeUnits g := by
  apply le_trans _ (size g)
  apply once.length_le_of_subset
  intro p hp
  have inside := (each p hp).inside each
  cases p
  case Level => simp [InRange,empty] at inside
  case Rows r flag =>
    obtain ⟨_,_,_,child,part⟩ := incoming r flag hp
    exact fromChild empty child part
  all_goals simp [slots,covered,InRange] at inside ⊢; simp [inside]

end RowAddress

end RustM4.Clauses
