import Proofs.M4.SourceClauseArrivalLocal

/-! The second copy uses the recorded kinds and signatures and retains
the relationships of the original body. Its nested targets all belong
to the new region, including the self arms of ordinary bodies. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Clauses Clauses.CopyWalk SourceEntering
open SourceImage SourceImage.Discovery materialization.copy

structure LocalBody (a g : graph.Graph) (x : graph.Algorithm) : Prop where
  family : x.kind = .Family → ∀ v, g.rows.val[x.output.val]? = some v → v.val = []
  direct : ∀ m k l, x.kind ≠ .Alias m k l
  members : ∀ m ∈ x.properties.val, ∃ p, g.members.val[m.val]? = some p ∧
    a.bodies.val.length ≤ p.body.val
  arms : ∀ b ∈ x.arms.val, a.bodies.val.length ≤ b.body.val

variable {g a h : graph.Graph} {root : graph.Instance}
  {text : Slice materialization.Original} {b : Budget a text}
  {c : Copies} {limit : Nat} {left : List graph.Instance}

theorem fresh_copy (done : Copying b h c [] limit left)
    (lists : BodyLists g a) (tables : Tables g a) (saved : Headers g text)
    (tree : Grove g root) (safe : Absent.Readable g)
    (zero : Ownership.containsRows g 0#usize [])
    (direct : ∀ x ∈ g.bodies.val, SourceScheduledTables.Direct x)
    (paid : ∀ i j, Housed c i j → Needed g root (.body i) ∧ NestedLocal g root i)
    (k : Nat) (y : graph.Algorithm) (low : a.bodies.val.length ≤ k)
    (get : h.bodies.val[k]? = some y) :
    LocalBody a h y ∧
    (∀ id, y.parameters = id ∨ (∃ z ∈ y.arms.val, z.patterns = id) →
      Ownership.DeclaredHead g id) := by
  obtain ⟨i,j,rfl,head⟩ := done.onto k low (List.getElem?_eq_some_iff.mp get).choose
  obtain ⟨live,below⟩ := paid i j head
  rcases done.homes i j head with ⟨wait,_⟩ | ⟨_,z,o,v,full⟩
  · simp [waiting] at wait
  cases Option.some.inj (get.symm.trans full.place)
  obtain ⟨x,read⟩ : ∃ x, g.bodies.val[i.val]? = some x :=
    ⟨_,List.getElem?_eq_getElem ((tree.stored safe).1 i live)⟩
  cases Option.some.inj (full.saved.symm.trans (saved i x read))
  have fields : Access.Placement.retained z = Access.Placement.retained x := by
    have same := congrArg (·[i.val]?) lists.fields
    simp only [List.getElem?_map,read,full.source,Option.map_some] at same
    exact Option.some.inj same
  have props : z.properties = x.properties := (congrArg (·.properties) fields :)
  have arms : z.arms = x.arms := (congrArg (·.arms) fields :)
  have mem := List.mem_of_getElem? read
  have target : ∀ p q, p ∈ nested_bodies g x → Settles a c p q → a.bodies.val.length ≤ q.val :=
    fun p q nested pair => (done.state.dest.mapped p q
      (resolved lists tree safe (below x read p nested) pair)).1
  have kind : y.kind = x.kind := full.kind
  have each := full.arms
  rw [arms] at each
  refine ⟨⟨?_,by rw [kind]; exact (direct x mem).2,?_,?_⟩,?_⟩
  · intro fam v row
    obtain ⟨u,w,src,dst,same⟩ := full.output
    cases Option.some.inj (row.symm.trans dst)
    have org : a.rows.val[x.output.val]? = some u := src
    rw [(direct x mem).1 (kind.symm.trans fam)] at org
    obtain ⟨_,hit,empty⟩ := zero
    cases Option.some.inj (org.symm.trans (at_old tables.rows hit))
    exact List.eq_nil_of_length_eq_zero (by rw [← same.length_eq,empty]; rfl)
  · intro m hit
    have pairs := full.properties
    rw [props] at pairs
    obtain ⟨n,at_,p,q,src,dst,_,settle⟩ :=
      (prior% SourceEnteringResult Configured.SourceEntering.right_member) pairs m hit
    rw [lists.members] at src
    refine ⟨q,dst,target p.body q.body (List.mem_append_left _ ?_) settle⟩
    exact List.mem_filterMap.mpr ⟨n,at_,by simp [src]⟩
  · intro arm hit
    obtain ⟨u,at_,_,settle⟩ :=
      (prior% SourceEnteringResult Configured.SourceEntering.right_member) each arm hit
    exact target u.body arm.body (List.mem_append_right _ (List.mem_map_of_mem at_)) settle
  intro id sel
  refine ⟨x,mem,?_⟩
  rcases sel with same | ⟨arm,hit,same⟩
  · exact .inl ((show y.parameters = x.parameters from full.parameters).symm.trans same)
  obtain ⟨u,at_,eq,_⟩ :=
    (prior% SourceEnteringResult Configured.SourceEntering.right_member) each arm hit
  exact .inr ⟨u,at_,eq.symm.trans same⟩

end RustM4.Configured.SourceClauseArrival
