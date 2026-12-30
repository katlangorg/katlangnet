import Proofs.M4.DiscoverResponse

/-! The two writes in Loader.splice preserve the lengths of the Aeneas
vectors. Every retained expression uses the same rows and comparison
links. The installed block has no expression children. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Host.Storage

namespace SourceSpliceAccess

variable {g h : graph.Graph} {id : graph.Instance}
    {nodes : alloc.vec.Vec graph.Expression} {members : alloc.vec.Vec graph.Property}

private theorem tables {node holder} (edges : Ownership.Edges g)
    (inside : id.val < g.bodies.val.length)
    (edit : SourceImage.Replacement g h node holder id) :
    ∃ nodes members, h = {g with nodes, members} ∧
      nodes.val.length = g.nodes.val.length ∧ members.val.length = g.members.val.length ∧
      (∀ e ∈ nodes.val, e ∈ g.nodes.val ∨ e.term = .Block id) ∧
      ∀ p ∈ members.val, p.body.val < g.bodies.val.length := by
  cases holder with
  | none =>
    obtain ⟨_,nodes,_,rfl,store⟩ := edit
    refine ⟨nodes,g.members,rfl,?_,rfl,?_,edges.members⟩
    · rw [store,List.length_set]
    intro e mem
    rw [store] at mem
    rcases List.mem_or_eq_of_mem_set mem with old|rfl
    · exact .inl old
    exact .inr rfl
  | some _ =>
    obtain ⟨_,members,_,rfl,store⟩ := edit
    refine ⟨g.nodes,members,rfl,rfl,?_,fun _ mem => .inl mem,?_⟩
    · rw [store,List.length_set]
    intro p mem
    rw [store] at mem
    rcases List.mem_or_eq_of_mem_set mem with old|rfl
    · exact edges.members p old
    exact inside

private theorem address {t : graph.Term} (len : nodes.val.length = g.nodes.val.length)
    (valid : TermAddress g g.bodies.val.length t) :
    TermAddress {g with nodes, members} g.bodies.val.length t := by
  cases valid with
  | hole => exact .hole
  | grace bound => exact .grace (by simpa only [len] using bound)
  | ordinary bound =>
    apply TermAddress.ordinary
    cases t <;> simp only [Host.Bounds.Term,len] at bound ⊢ <;> exact bound

private theorem children_eq (t : graph.Term) :
    Ownership.children {g with nodes, members} t = Ownership.children g t := by
  cases t
  case Dot _ _ _ args _ => cases args <;> rfl
  all_goals rfl

private theorem readable (safe : Configured.Absent.Readable g)
    (len : nodes.val.length = g.nodes.val.length) (e : graph.Expression)
    (term : e ∈ g.nodes.val ∨ e.term = .Block id) :
    Configured.Absent.Term {g with nodes, members} e := by
  unfold Configured.Absent.Term
  rcases term with old|block
  · rw [children_eq]
    exact ⟨safe.terms e old,by simpa only [len] using safe.callees e old⟩
  rw [block]
  exact ⟨⟨[],rfl,Nat.zero_le _⟩,fun _ _ eq => by cases eq⟩

end SourceSpliceAccess

open SourceSpliceAccess

/-- After either form of splice, every structural address and every
child list needed for a fresh discovery scan is still well bounded. -/
theorem source_splice_access {g h : graph.Graph} {node : graph.Node} {holder : Option graph.Member}
    {id : graph.Instance}
    (edges : Ownership.Edges g) (safe : Configured.Absent.Readable g)
    (inside : id.val < g.bodies.val.length)
    (edit : SourceImage.Replacement g h node holder id) :
    Ownership.Edges h ∧ Configured.Absent.Readable h := by
  obtain ⟨nodes,members,rfl,len,width,terms,targets⟩ := tables edges inside edit
  have properties : ∀ a ∈ g.bodies.val, ∀ m ∈ a.properties.val, m.val < members.val.length := by
    rw [width]
    exact edges.properties
  have reads := fun e mem => readable (members := members) safe len e (terms e mem)
  refine ⟨⟨edges.groups,properties,edges.levels,⟨?_,edges.room.arms,edges.room.parents,
    edges.room.links⟩,edges.bodies,?_,targets,?_,?_,?_,edges.patternsAt⟩,
    ⟨safe.opens,safe.outputs,properties,fun e mem => (reads e mem).1,
      fun e mem => (reads e mem).2⟩⟩
  · simpa only [cells,len] using edges.room.slots
  · intro a hit
    obtain ⟨opens,output,params,parent,form,arms⟩ := edges.entries a hit
    refine ⟨opens,output,params,parent,?_,arms⟩
    cases kind : a.kind <;> simp only [kind,len] at form ⊢
    exact form
  · intro e mem
    rcases terms e mem with old|block
    · rcases edges.termsAt e old with valid|leaf
      · exact .inl (address len valid)
      exact .inr leaf
    rw [block]
    exact .inl (.ordinary inside)
  · simpa only [len] using edges.rows
  simpa only [len] using edges.chains

end RustM4.SourceAdmission
