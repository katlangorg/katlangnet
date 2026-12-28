import Proofs.M4.MemberOrder

/-! Factor the two possible classifications at the point where both
branches of Region.family publish a member. No assertion about a member
name or about the returned owner graph is assumed. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

def named (r : lower.Region) (owner : graph.Instance) (group : raw.Clauses)
    (head : raw.Clause) (n : graph.Name) (id : graph.Instance) : graph.Property :=
  ⟨owner,n,some ⟨r.unit,head.name⟩,id,group.public,Heads.At r group.marker⟩

def extra : raw.Grouping → Nat
  | .Ordinary => 0
  | .Conditional => 1

structure Staged (r : lower.Region) (t : Slice U16) (g v : graph.Graph)
    (owner : graph.Instance) (group : raw.Clauses) (head : raw.Clause)
    (id : graph.Instance) : Prop where
  retains : Retains g v
  steady : Unchanged g v (targets r group.branches.val)
  size : v.bodies.val.length = g.bodies.val.length + extra group.grouping
  fresh : v.next_identity.val = g.next_identity.val + extra group.grouping
  members : v.members = g.members
  names : v.names = g.names
  tables : v.nodes = g.nodes ∧ v.rows = g.rows ∧ v.patterns = g.patterns
  counted : Counted v
  same : Appends g v owner []
  classified : ∃ a, v.bodies.val[id.val]? = some a ∧ Arms r group id a
  marked : Marked r v group
  continueAt : ∀ n y m u, lower.Region.part r head.name t v.names = .ok (n,y) →
    graph.Graph.declare {v with names := y} (named r owner group head n id) = .ok (m,u) →
    lower.Region.family r owner group t g = .ok u

variable {r : lower.Region} {g : graph.Graph} {group : raw.Clauses}
  {t : Slice U16} {owner : graph.Instance} {head : raw.Clause}

theorem firstClause {cs} (get : group.branches.val = head::cs) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice raw.Clause)
      (alloc.vec.Vec.deref group.branches) 0#usize = .ok (some head) := by
  simp [fetch,get]

private theorem ordinaryUpdate {i : graph.Instance} {a b : graph.Algorithm}
    (read : g.bodies.val[i.val]? = some a) (fields : Retained a b)
    (same : b.properties = a.properties) (count : Counted g) :
    Retains g (put g i b) ∧ Unchanged g (put g i b) [i.val] ∧ Counted (put g i b) := by
  refine ⟨⟨Words.Embeds.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,
    (put_length _ _ _).ge,?_⟩,?_,?_⟩
  · intro j x found
    by_cases ne : j = i
    · subst j
      cases Option.some.inj (read.symm.trans found)
      exact ⟨b,put_self read b,fields⟩
    exact ⟨x,(put_other g ne b).trans found,Retained.refl _⟩
  · intro j x found away
    have ne : j ≠ i := by rintro rfl; simp at away
    exact ⟨x,(put_other g ne b).trans found,SameHead.refl _⟩
  · intro j x found
    by_cases ne : j = i
    · subst j
      cases Option.some.inj (found.symm.trans (put_self read b))
      rw [same]
      exact count _ _ read
    rw [put_other _ ne] at found
    exact count _ _ found

theorem single (tag : group.grouping = .Ordinary)
    (sole : group.branches.val = [head]) (count : Counted g)
    (fits : Addresses r g.bodies.val.length group.branches.val)
    (empty : ∀ a, g.bodies.val[r.bodies.val + head.body.val]? = some a → a.arms.val = []) :
    ∃ id v, Staged r t g v owner group head id := by
  obtain ⟨lt,room⟩ := fits head (by simp [sole])
  have space : RustM4.Fits r head := ⟨(lt.trans_le g.bodies.property).le,room⟩
  obtain ⟨arm,save,old⟩ := arm_total r head space
  obtain ⟨i,get,edge⟩ := body_at r head.body space.1
  obtain ⟨p,read,pos⟩ := Heads.signature_at r head.parameters space.2
  unfold Edge at edge
  have key := UScalar.eq_of_val_eq (old.1.trans edge.symm)
  have params := UScalar.eq_of_val_eq (old.2.1.trans pos.symm)
  let a := g.bodies.val[r.bodies.val + head.body.val]'lt
  have atBody : g.bodies.val[i.val]? = some a := by rw [edge];exact List.getElem?_eq_getElem lt
  have free := empty a (List.getElem?_eq_getElem lt)
  obtain ⟨v,push,eq⟩ := RustM2.push a.arms arm (by rw [free];simp;have := RustM2.room;omega)
  let b := {a with kind := graph.Definition.Written, parameters := p, arms := v}
  have fields : Retained a b := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ m => m⟩
  obtain ⟨grow,steady,ok⟩ := ordinaryUpdate atBody fields (show b.properties = a.properties from rfl) count
  have shape : v.val = [arm] := by simp [eq,free]
  refine ⟨i,put g i b,grow,?_,?_,?_,rfl,rfl,⟨rfl,rfl,rfl⟩,ok,?_,⟨b,put_self atBody b,?_⟩,?_,?_⟩
  · simpa only [targets,sole,List.map_singleton,edge] using steady
  · simp [tag,extra,put_length]
  · simp [tag,extra,put]
  · intro j x seen
    by_cases ne : j = i
    · subst j
      cases Option.some.inj (atBody.symm.trans seen)
      exact ⟨b,put_self atBody b,by simp [b]⟩
    exact ⟨x,(put_other g ne b).trans seen,by simp⟩
  · unfold Arms
    rw [tag,sole]
    exact ⟨by change List.Forall₂ _ _ v.val;rw [shape];exact .cons old .nil,rfl,arm,shape,key,params⟩
  · simp [Marked,tag]
  · intro n y m u spelled declared
    rw [lower.Region.family,firstClause sole,bind_ok]
    simp [tag,get,edit atBody,read,save,push,lower.Region.locate,Heads.atSite]
    rw [spelled,bind_ok]
    simp
    unfold named at declared
    rw [declared,bind_ok]
    rfl

end RustM4.Lowering
