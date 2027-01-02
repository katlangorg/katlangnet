import Proofs.M4.SourceClauseArrivalCounts

/-! Restrict the catalog to the actual pending clause. The discovery
walk omits fallback reads, which contribute no body edges. Thus every
body paid for by a traversal of this smaller catalog is local. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Clauses Clauses.CopyWalk SourceEntering
open SourceImage.Discovery
open SourceSettling (Sole)

variable {g : graph.Graph} {root : graph.Instance} {text : Slice materialization.Original}
  {B : graph.Instance → Prop} {N S : graph.Node → Prop}
  {up : graph.Node → Option Job} {write : graph.Instance → Option graph.Member}

private def Here (g : graph.Graph) (root : graph.Instance) (B : graph.Instance → Prop)
    (i : graph.Instance) := Needed g root (.body i) ∧ B i

private def LocalRow (g : graph.Graph) (root : graph.Instance) (N S : graph.Node → Prop)
    (n : graph.Node) := (Needed g root (.row n) ∧ N n) ∨ S n

private theorem local_body (sole : Sole g B N S up write) (own : OwnArms g)
    (zero : Ownership.containsRows g 0#usize [])
    (direct : ∀ a ∈ g.bodies.val, SourceScheduledTables.Direct a)
    {i a u v} (live : Here g root B i) (get : g.bodies.val[i.val]? = some a)
    (left : g.rows.val[a.opens.val]? = some u) (right : g.rows.val[a.output.val]? = some v) :
    (∀ j ∈ nested_bodies g a, Here g root B j) ∧
      (∀ n ∈ u.val ++ v.val, LocalRow g root N S n) ∧
      (a.kind = .Family → a.properties.val = []) := by
  obtain ⟨_,read,part⟩ := sole.body i live.2
  cases Option.some.inj (get.symm.trans read)
  obtain ⟨_,one,opens⟩ := part.opens
  obtain ⟨_,two,_,outs⟩ := part.output
  cases Option.some.inj (left.symm.trans one)
  cases Option.some.inj (right.symm.trans two)
  have child : ∀ y ∈ contents g a, Needed g root y :=
    fun _ hit => .next (.body get) live.1 hit
  rw [contents] at child
  refine ⟨?_,?_,part.family⟩
  · intro j hit
    rcases List.mem_append.mp hit with prop | arm
    · obtain ⟨m,mem,found⟩ := List.mem_filterMap.mp prop
      obtain ⟨x,table,rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨_,same,inB,_⟩ := part.members m mem
      cases Option.some.inj (table.symm.trans same)
      refine ⟨child _ (List.mem_append_right _ ?_),inB⟩
      have at_ : Job.body x.body ∈ a.properties.val.map (propJob g) :=
        List.mem_map.mpr ⟨m,mem,by simp [propJob,table]⟩
      cases kind : a.kind
      case Family => rw [part.family kind] at mem; cases mem
      all_goals exact List.mem_append_left _ at_
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp arm
    by_cases kind : a.kind = .Family
    · rw [kind] at child
      exact ⟨child _ (List.mem_append_right _ (List.mem_map_of_mem mem)),part.arms kind _ mem⟩
    rwa [own _ _ get kind x mem]
  intro n mem
  left
  rcases List.mem_append.mp mem with open_ | out
  · exact ⟨child _ (List.mem_append_left _ (by simp [rowJobs,left,open_])),opens n open_⟩
  refine ⟨child _ (List.mem_append_right _ ?_),(outs n out).1⟩
  cases kind : a.kind
  case Family =>
    obtain ⟨_,stored,empty⟩ := zero
    rw [(direct a (List.mem_of_getElem? get)).1 kind] at right
    cases Option.some.inj (right.symm.trans stored)
    rw [empty] at out
    cases out
  all_goals exact List.mem_append_right _ (by simp [rowJobs,right,out])

private theorem local_node (sole : Sole g B N S up write) {n e es}
    (live : LocalRow g root N S n) (get : g.nodes.val[n.val]? = some e)
    (order : Ownership.children g e.term = some es) :
    (∀ i, e.term = .Block i → Here g root B i) ∧
      ∀ m ∈ es.map Prod.fst, LocalRow g root N S m := by
  rcases live with ⟨live,seen⟩ | extra
  · obtain ⟨_,_,read,shape,_,each,blocks⟩ := sole.node n seen
    cases Option.some.inj (get.symm.trans read)
    cases Option.some.inj (order.symm.trans shape)
    have src := Written.row get order
    constructor
    · intro i block
      have live' : Needed g root (expression n es e.term).head := by rwa [block]
      exact ⟨.next src live' (by simp [expression,block]),blocks i block⟩
    intro m hit
    obtain ⟨⟨j,role⟩,at_,rfl⟩ := List.mem_map.mp hit
    by_cases fall : role = .inr .Fallback
    · exact .inr ((each _ at_).1 fall)
    refine .inl ⟨?_,((each _ at_).2 fall).1⟩
    have slot : Job.row j ∈ es.flatMap target := by
      refine List.mem_flatMap.mpr ⟨(j,role),at_,?_⟩
      rcases role with k|p
      · exact List.mem_cons_self
      cases p <;> first | exact List.mem_cons_self | exact (fall rfl).elim
    cases kind : e.term <;> rw [kind] at src order
    case Block => simp [Ownership.children] at order; simp [order] at slot
    all_goals exact .next src live slot
  obtain ⟨_,read,kind⟩ := sole.side n extra
  cases Option.some.inj (get.symm.trans read)
  rcases kind with ⟨k,read⟩ | ⟨j,x,y,read,side⟩
  · rw [read] at order ⊢
    cases Option.some.inj order
    exact ⟨(fun _ h => nomatch h),by simp⟩
  rw [read] at order ⊢
  cases Option.some.inj order
  refine ⟨(fun _ h => nomatch h),?_⟩
  intro m mem
  cases List.mem_singleton.mp mem
  exact .inr side

private theorem filter_supply {α β} {xs : List α} {ys : List β} {first : α → List β}
    {next : β → List β} (pay : (xs.flatMap first ++ ys.flatMap next).Subperm ys)
    {p : α → Bool} {q : β → Bool}
    (start : ∀ i ∈ xs, p i → ∀ n ∈ first i, q n)
    (later : ∀ n ∈ ys, q n → ∀ m ∈ next n, q m) :
    ((xs.filter p).flatMap first ++ (ys.filter q).flatMap next).Subperm (ys.filter q) := by
  let used := (xs.filter p).flatMap first ++ (ys.filter q).flatMap next
  have part : used.Sublist (xs.flatMap first ++ ys.flatMap next) :=
    ((List.filter_sublist (p := p)).flatMap first).append ((List.filter_sublist (p := q)).flatMap next)
  have live : used.filter q = used := by
    refine List.filter_eq_self.mpr ?_
    intro x hit
    rcases List.mem_append.mp hit with left | right
    · obtain ⟨i,at_,mem⟩ := List.mem_flatMap.mp left
      obtain ⟨one,two⟩ := List.mem_filter.mp at_
      exact start i one two x mem
    obtain ⟨n,at_,mem⟩ := List.mem_flatMap.mp right
    obtain ⟨one,two⟩ := List.mem_filter.mp at_
    exact later n one two x mem
  obtain ⟨z,perm,sub⟩ := part.subperm.trans pay
  exact ⟨z.filter q,by simpa only [live] using perm.filter q,sub.filter q⟩

def NestedLocal (g : graph.Graph) (root i : graph.Instance) :=
  ∀ a, g.bodies.val[i.val]? = some a → ∀ j ∈ nested_bodies g a, Needed g root (.body j)

/-- The subcatalog has no external body edge. -/
theorem local_catalog (c : Catalog g text) (saved : Headers g text) (sole : Sole g B N S up write)
    (own : OwnArms g) (zero : Ownership.containsRows g 0#usize [])
    (direct : ∀ a ∈ g.bodies.val, SourceScheduledTables.Direct a)
    (atRoot : root ∈ c.domain) (inside : B root) :
    ∃ d : Catalog g text, root ∈ d.domain ∧ d.space ≤ c.space ∧
      ∀ i ∈ d.domain, Needed g root (.body i) ∧ NestedLocal g root i := by
  classical
  let p := fun i => decide (Here g root B i)
  let q := fun n => decide (LocalRow g root N S n)
  have region : ∀ i ∈ c.domain, p i →
      (∀ a, g.bodies.val[i.val]? = some a → ∀ j ∈ nested_bodies g a, Here g root B j) ∧
      ∀ n ∈ c.roots i, q n := by
    intro i mem h
    obtain ⟨a,o,u,v,get,at_,left,right,_,_,eq,_⟩ := c.bodies i mem
    cases Option.some.inj (at_.symm.trans (saved i a get))
    obtain ⟨bodies,nodes,_⟩ := local_body sole own zero direct (of_decide_eq_true h) get left right
    rw [eq]
    refine ⟨?_,fun n hit => decide_eq_true (nodes n hit)⟩
    intro x read
    cases Option.some.inj (get.symm.trans read)
    exact bodies
  have supply := filter_supply (p := p) (q := q) c.supply
    (fun i hit active => (region i hit active).2) (by
      intro n mem live
      obtain ⟨e,es,get,order,_,eq⟩ := c.nodes n mem
      rw [eq]
      exact fun m hit => decide_eq_true
        ((local_node sole (of_decide_eq_true live) get order).2 m hit))
  have setup : ∃ d : Catalog g text, d.domain = c.domain.filter p ∧
      d.expressions = c.expressions.filter q ∧ d.properties = c.properties ∧ d.arms = c.arms := by
    refine ⟨⟨_,_,_,_,c.properties,c.arms,?_,?_,supply⟩,rfl,rfl,rfl,rfl⟩
    · intro i hit
      obtain ⟨mem,h⟩ := List.mem_filter.mp hit
      obtain ⟨a,o,u,v,get,at_,left,right,listed,sub,eq,rest⟩ := c.bodies i mem
      exact ⟨a,o,u,v,get,at_,left,right,listed,fun j seen =>
        List.mem_filter.mpr ⟨sub seen,decide_eq_true ((region i mem h).1 a get j seen)⟩,eq,rest⟩
    intro n hit
    obtain ⟨mem,h⟩ := List.mem_filter.mp hit
    obtain ⟨e,es,get,order,blocks,eq⟩ := c.nodes n mem
    exact ⟨e,es,get,order,fun i block => List.mem_filter.mpr ⟨blocks i block,
      decide_eq_true ((local_node sole (of_decide_eq_true h) get order).1 i block)⟩,eq⟩
  obtain ⟨d,dom,exprs,props,arms⟩ := setup
  refine ⟨d,by rw [dom]; exact List.mem_filter.mpr ⟨atRoot,decide_eq_true ⟨.start,inside⟩⟩,?_,?_⟩
  · have sub : d.domain.Sublist c.domain := dom ▸ List.filter_sublist
    have le : d.expressions.length ≤ c.expressions.length := by rw [exprs]; exact List.length_filter_le _ _
    have bound := sub.length_le
    have one := (sub.map c.properties).sum_le_sum fun _ _ => Nat.zero_le _
    have two := (sub.map c.arms).sum_le_sum fun _ _ => Nat.zero_le _
    unfold Catalog.space
    rw [props,arms]
    omega
  rw [dom]
  intro i hit
  obtain ⟨mem,active⟩ := List.mem_filter.mp hit
  exact ⟨(of_decide_eq_true active : Here g root B i).1,fun a get j seen =>
    ((region i mem active).1 a get j seen).1⟩

end RustM4.Configured.SourceClauseArrival
