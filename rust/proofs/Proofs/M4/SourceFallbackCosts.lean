import Proofs.M4.SourceCopyEdges

/-! Every fallback in the graph being copied points to a read or
to one Grace around a read. Only a dot contributes a fallback edge.
In particular no argument position can be mistaken for one. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceAdmission.SourceBranches.Expansion

def ReadFallbacks (g : graph.Graph) : Prop :=
  ∀ e ∈ g.nodes.val, ∀ n k s a f, e.term = .Dot n k s a f →
    ∃ v, g.nodes.val[f.val]? = some v ∧
      ((∃ nameId, v.term = .Read nameId) ∨
       ∃ j left right w nameId, v.term = .Grace j left right ∧
         g.nodes.val[j.val]? = some w ∧ w.term = .Read nameId)

namespace CopyWalk.Pool

open Ownership

variable {g : graph.Graph}

private theorem position {es : List Address} {term : graph.Term} {k : graph.Node}
    (ordered : children g term = some es) (hit : (k,.inr .Fallback) ∈ es) :
    ∃ n nameId site args, term = .Dot n nameId site args k := by
  cases term
  case Dot a b c args f =>
    cases args
    · simp [children] at ordered
      subst es
      simp [tagged] at hit
      subst k
      exact ⟨_,_,_,_,rfl⟩
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ordered
    simp [tagged,arguments] at hit
    subst k
    exact ⟨_,_,_,_,rfl⟩
  case Capture | List | Call | Select | Comparison =>
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ordered
    simp [tagged,arguments] at hit
  all_goals
    simp [children] at ordered
    subst es
    simp [tagged] at hit

private theorem stored (valid : ReadFallbacks g) {i k : graph.Node}
    (hit : (k,.inr .Fallback) ∈ edges g i) :
    ∃ v, g.nodes.val[k.val]? = some v ∧
      ((∃ nameId, v.term = .Read nameId) ∨
       ∃ j left right w nameId, v.term = .Grace j left right ∧
         g.nodes.val[j.val]? = some w ∧ w.term = .Read nameId) := by
  unfold edges at hit
  cases get : g.nodes.val[i.val]? with
  | none => simp [get] at hit
  | some e =>
    cases order : children g e.term with
    | none => simp [get,order] at hit
    | some es =>
      simp [get,order] at hit
      obtain ⟨n,key,site,args,form⟩ := position order hit
      exact valid e (List.mem_of_getElem? get) n key site args k form

theorem short_edges (valid : ReadFallbacks g) (i : graph.Node) : Short g (edges g i) := by
  intro k hit
  obtain ⟨v,read,body⟩ := stored valid hit
  rcases body with ⟨key,bare⟩ | ⟨j,l,r,w,key,wrap,inner,bare⟩
  · simp [down,edges,read,bare,children]
  have one : down g k = [j] := by simp [down,edges,read,wrap,children,tagged]
  rw [one]
  simp [down,edges,inner,bare,children]

theorem extra_term (valid : ReadFallbacks g) {x : Job} {n : graph.Node}
    (mem : n ∈ extra g x) :
    ∃ e, g.nodes.val[n.val]? = some e ∧
      ((∃ key, e.term = .Read key) ∨ ∃ j l r, e.term = .Grace j l r) := by
  cases x with
  | body | rest => simp [extra] at mem
  | row i =>
    obtain ⟨⟨k,role⟩,hit,paid⟩ := List.mem_flatMap.mp mem
    rcases role with arg | pos
    · simp [spare] at paid
    cases pos <;> simp [spare] at paid
    obtain ⟨v,read,body⟩ := stored valid hit
    rcases body with bare | ⟨j,l,r,w,key,wrap,inner,bare⟩
    · obtain ⟨key,form⟩ := bare
      have same : n = k := by simpa [down,edges,read,form,children] using paid
      subst n
      exact ⟨v,read,.inl ⟨key,form⟩⟩
    have choices : n = k ∨ n = j := by
      simpa [down,edges,read,wrap,children,tagged] using paid
    rcases choices with rfl | rfl
    · exact ⟨v,read,.inr ⟨_,_,_,wrap⟩⟩
    exact ⟨w,inner,.inl ⟨_,bare⟩⟩

theorem paid_supply {rs : List Record} {xs : List Job} (bal : Balance rs xs)
    (source : ∀ r ∈ rs, Written g r) (valid : ReadFallbacks g) :
    let heads := rs.map Record.head
    let es := heads.flatMap fun j => nodes j ++ extra g j
    ((heads.flatMap bodies).flatMap (roots g) ++ es.flatMap (down g)).Subperm es :=
  supply bal fun r mem => written_pays (source r mem) (fun n _ => short_edges valid n)

end CopyWalk.Pool

end RustM4.Clauses
