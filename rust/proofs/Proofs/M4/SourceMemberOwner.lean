import Proofs.M4.Bodies
import Proofs.M4.ListedMembers
import Relations.M4.Reservation

/-! Recover the declaring scope from a member appended by lowering.
Raw scopes can be retagged as written bodies or branches. A family gets
a separate slot, so it never replaces the scope that lists a member. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Lowering RustM2

namespace SourceMemberOwner

private def Origin (r : lower.Region) (tree : raw.Tree) (owner : graph.Instance) : Prop :=
  ∃ (i : raw.Body) (s : raw.Scope), tree.bodies.val[i.val]? = some s ∧ Edge r.bodies i owner

private def Tracks (r : lower.Region) (tree : raw.Tree) (cut : Nat) (g : graph.Graph) : Prop :=
  (∀ i, Origin r tree i → ∃ a, g.bodies.val[i.val]? = some a ∧ a.kind ≠ .Family) ∧
  ∀ (m : graph.Member) p, cut ≤ m.val → g.members.val[m.val]? = some p →
    Origin r tree p.owner ∧ ∃ a, g.bodies.val[p.owner.val]? = some a ∧ m ∈ a.properties.val

variable {r : lower.Region} {tree : raw.Tree} {cut : Nat} {g h : graph.Graph}
  {i owner : graph.Instance} {text : Slice U16}

private theorem Tracks.names (ok : Tracks r tree cut g) (names : graph.Names) :
    Tracks r tree cut {g with names} := ok

private theorem Tracks.keep (ok : Tracks r tree cut g) (same : h.members = g.members)
    (step : ∀ (j : graph.Instance) a, g.bodies.val[j.val]? = some a →
      ∃ b, h.bodies.val[j.val]? = some b ∧ (a.kind ≠ .Family → b.kind ≠ .Family) ∧
        a.properties.val ⊆ b.properties.val) : Tracks r tree cut h := by
  constructor
  · intro j src
    obtain ⟨a,hit,kind⟩ := ok.1 j src
    obtain ⟨b,read,valid,_⟩ := step j a hit
    exact ⟨b,read,valid kind⟩
  intro m p fresh get
  rw [same] at get
  obtain ⟨src,a,hit,listed⟩ := ok.2 m p fresh get
  obtain ⟨b,read,_,more⟩ := step p.owner a hit
  exact ⟨src,b,read,more listed⟩

private theorem Tracks.slot {k} (ok : Tracks r tree cut g)
    (call : graph.Graph.slot g k = .ok (i,h)) : Tracks r tree cut h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨table,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine ok.keep ?_ ?_
  · rfl
  intro j a hit
  refine ⟨a,?_,id,List.Subset.refl _⟩
  change table.val[j.val]? = some a
  rwa [Host.pushedAny push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]

private theorem Tracks.write {a} (ok : Tracks r tree cut g)
    (get : g.bodies.val[i.val]? = some a) (b : graph.Algorithm)
    (kind : a.kind ≠ .Family → b.kind ≠ .Family)
    (props : a.properties.val ⊆ b.properties.val) : Tracks r tree cut (put g i b) := by
  refine ok.keep ?_ ?_
  · rfl
  intro j x hit
  by_cases same : j = i
  · subst j
    cases Option.some.inj (hit.symm.trans get)
    exact ⟨b,put_self get b,kind,props⟩
  exact ⟨x,(put_other g same b).trans hit,id,List.Subset.refl _⟩

private theorem Tracks.edit {a back} (ok : Tracks r tree cut g)
    (call : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm)
    (kind : a.kind ≠ .Family → b.kind ≠ .Family) (props : b.properties = a.properties) :
    Tracks r tree cut (back b) := by
  obtain ⟨hit,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  exact ok.write hit b kind (by rw [props])

-- Both pushes use the old member count. Retain the prior handles even
-- when the new declaration extends their own property list.
private theorem Tracks.declare {p m} (ok : Tracks r tree cut g)
    (call : graph.Graph.declare g p = .ok (m,h)) (src : Origin r tree p.owner) :
    Tracks r tree cut h := by
  unfold graph.Graph.declare at call
  obtain ⟨table,add,call⟩ := returned call
  obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
  obtain ⟨props,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  let b := {a with properties := props}
  have before : g.bodies.val[p.owner.val]? = some a := read
  have kept := ok.write before b id (by
    change a.properties.val ⊆ props.val
    rw [Host.pushedAny push]
    exact List.subset_append_left _ _)
  refine ⟨kept.1,?_⟩
  intro j q fresh lookup
  change table.val[j.val]? = some q at lookup
  rw [Host.pushedAny add] at lookup
  by_cases old : j.val < g.members.val.length
  · rw [List.getElem?_append_left old] at lookup
    exact kept.2 j q fresh lookup
  have bound := (List.getElem?_eq_some_iff.mp lookup).choose
  rw [List.length_append,List.length_singleton] at bound
  have key : j.val = g.members.val.length := by omega
  rw [key] at lookup
  have eq : p = q := by simpa using lookup
  subst q
  refine ⟨src,b,put_self read b,?_⟩
  change j ∈ props.val
  rw [Host.pushedAny push]
  exact List.mem_append_right _ (List.mem_singleton.mpr (UScalar.eq_of_val_eq key))

private theorem Tracks.expression {term site n} (ok : Tracks r tree cut g)
    (call : graph.Graph.expression g term site = .ok (n,h)) : Tracks r tree cut h := by
  unfold graph.Graph.expression at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok

private theorem Tracks.single {n rows} (ok : Tracks r tree cut g)
    (call : graph.Graph.single g n = .ok (rows,h)) : Tracks r tree cut h := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok

private theorem Tracks.signature {xs id} (ok : Tracks r tree cut g)
    (call : graph.Graph.signature g xs = .ok (id,h)) : Tracks r tree cut h := by
  unfold graph.Graph.signature at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok

private theorem Tracks.captures {it : Iter raw.Pattern} {xs ps out} (ok : Tracks r tree cut g)
    (rest : Rest it xs) (call : lower.Region.unpack_loop it r text g ps = .ok (h,out)) :
    Tracks r tree cut h := by
  induction xs generalizing it g ps with
  | nil =>
    rw [lower.Region.unpack_loop,exhausted rest,bind_ok] at call
    obtain ⟨rfl,_⟩ := Prod.mk.inj (Result.ok_injective call)
    exact ok
  | cons p tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.unpack_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact ih (ok.names names) more call

private theorem Tracks.unpack {sigId ps} (ok : Tracks r tree cut g)
    (call : lower.Region.unpack r ps text g = .ok (sigId,h)) : Tracks r tree cut h := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,collect,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact ((ok.captures (rest_start _) collect).signature first).signature call

private theorem Tracks.projections {source sigId} {it : Cursor raw.Pattern} {xs}
    (ok : Tracks r tree cut g) (src : Origin r tree owner)
    (rest : Rest it.iter xs) (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner source text g sigId = .ok h) :
    Tracks r tree cut h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.assignment_loop,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons p tail ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [lower.Region.assignment_loop,get,bind_ok] at call
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,helper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,value,call⟩ := returned call
    obtain ⟨⟨output,_⟩,bundle,call⟩ := returned call
    obtain ⟨⟨binding,_⟩,bindAt,call⟩ := returned call
    obtain ⟨⟨_,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨_,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,arg,call⟩ := returned call
    obtain ⟨⟨_,_⟩,args,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨rows,_⟩,single,call⟩ := returned call
    obtain ⟨⟨wrapper,_⟩,wrapAt,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
    have read := (((ok.names names).slot helper).expression value).single bundle
    have marked := read.edit bindAt {binding with
      parameters := sigId,output,assignment := some (.Helper sigId it.count)} id rfl
    have ready := (((marked.slot projection).expression callee).expression arg).single args
    have sent := (ready.expression invoke).single single
    have placed := sent.edit wrapAt {wrapper with
      output := rows,assignment := some (.Projection source.body it.count)} id rfl
    rw [List.length_cons] at bound
    exact ih (it := j) (placed.declare publish src) more (by omega) call

private theorem Tracks.assignment {source} {ps : Slice raw.Pattern} (ok : Tracks r tree cut g)
    (src : Origin r tree owner)
    (call : lower.Region.assignment r owner source ps text g = .ok h) : Tracks r tree cut h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,unpack,call⟩ := returned call
  exact (ok.unpack unpack).projections (it := ⟨⟨ps,0⟩,0#usize⟩) (xs := ps.val)
    src (rest_start _) (by simp) call

private theorem Tracks.arms {it : Iter raw.Clause} {xs family} (ok : Tracks r tree cut g)
    (rest : Rest it xs) (call : lower.Region.family_loop it r g family = .ok h) :
    Tracks r tree cut h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons c tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨a,_⟩,branch,call⟩ := returned call
    obtain ⟨⟨b,_⟩,group,call⟩ := returned call
    obtain ⟨arms,_,call⟩ := returned call
    have first := ok.edit branch {a with kind := .Branch} (fun _ => nofun) rfl
    exact ih (first.edit group {b with arms} id rfl) more call

private theorem Tracks.family {cs} (ok : Tracks r tree cut g) (src : Origin r tree owner)
    (call : lower.Region.family r owner cs text g = .ok h) : Tracks r tree cut h := by
  unfold lower.Region.family at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨parameters,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨arms,_,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
      cases Result.ok_injective call
      have step := ok.edit edit {a with kind := .Written,parameters,arms} (fun _ => nofun) rfl
      exact (step.names names).declare publish src
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,branches,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
    cases Result.ok_injective call
    have step := (ok.slot slot).arms (rest_start _) branches
    exact (step.names names).declare publish src

private theorem Tracks.members {it : Iter raw.Declaration} {ds} (ok : Tracks r tree cut g)
    (src : Origin r tree owner) (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h) : Tracks r tree cut h := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons d ds ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    cases d with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      exact ih ((ok.names names).declare store src) more call
    | Assignment serial row targets body =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have hold := (ok.names names).edit edit {a with assignment := some (.Holder row)} id rfl
      exact ih ((hold.declare store src).assignment src enter) more call
    | Clauses =>
      obtain ⟨o,_,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,group,call⟩ := returned call
        exact ih (ok.family src group) more call

-- The enumeration index stays within the raw table. In particular,
-- rebasing the owner cannot saturate or reach a later family slot.
private theorem Tracks.owners {it : Cursor raw.Scope} {ss} (ok : Tracks r tree cut g)
    (room : r.bodies.val + tree.bodies.val.length ≤ Usize.max)
    (rest : Rest it.iter ss) (bound : it.count.val + ss.length ≤ tree.bodies.val.length)
    (call : declareAt r text tree it g = .ok h) : Tracks r tree cut h := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons s ss ih =>
    obtain ⟨j,read,tail,inc⟩ := RustM4.advance (it := it) rest (bound.trans tree.bodies.property)
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨owner,body,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound
    have low : it.count.val < tree.bodies.val.length := by omega
    obtain ⟨id,again,edge⟩ := body_at r it.count (by unfold Room; omega)
    have eq : id = owner := Result.ok_injective (again.symm.trans body)
    subst id
    have src : Origin r tree owner := ⟨it.count,_,List.getElem?_eq_getElem low,edge⟩
    exact ih (it := j) (ok.members src (iterates s.declarations) step) tail (by omega) call

end SourceMemberOwner

private theorem tracked_scopes {unit : graph.Unit} {t : Slice U16} {d : raw.Document} {g h : graph.Graph}
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    SourceMemberOwner.Tracks (baseOf unit g) d.tree g.members.val.length h := by
  obtain ⟨u,_,_,_,_,_,_,_,same,_,empty,_,_,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,loop,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have init : SourceMemberOwner.Tracks (baseOf unit g) d.tree g.members.val.length u := by
    constructor
    · rintro owner ⟨i,s,get,edge⟩
      obtain ⟨a,hit,blank⟩ := empty _ _ get
      refine ⟨a,?_,by rw [blank.1]; exact nofun⟩
      rw [edge]
      exact hit
    intro m p fresh get
    rw [same,List.getElem?_eq_none fresh] at get
    contradiction
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  exact init.owners fit.slots.addresses rest (by simp [enumerated]) loop

/-- Only new family shells can have family kind. A raw body retains
its own opens, properties and outputs as discovery successors. -/
theorem source_scope_kind {unit : graph.Unit} {t : Slice U16} {d : raw.Document} {g h : graph.Graph}
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    ∀ (i : raw.Body) s, d.tree.bodies.val[i.val]? = some s →
      ∀ j, Edge (baseOf unit g).bodies i j →
        ∃ a, h.bodies.val[j.val]? = some a ∧ a.kind ≠ .Family := by
  intro i s read j edge
  exact (tracked_scopes index fit call).1 _ ⟨i,s,read,edge⟩

theorem source_member_owner {unit : graph.Unit} {t : Slice U16} {d : raw.Document} {g h : graph.Graph}
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    ∀ (m : graph.Member) p, g.members.val.length ≤ m.val →
      h.members.val[m.val]? = some p →
        ∃ (i : raw.Body) (s : raw.Scope) (a : graph.Algorithm),
          d.tree.bodies.val[i.val]? = some s ∧
          Lowering.Edge (Lowering.baseOf unit g).bodies i p.owner ∧
          h.bodies.val[p.owner.val]? = some a ∧
          a.kind ≠ .Family ∧ m ∈ a.properties.val := by
  have final := tracked_scopes index fit call
  intro m p fresh get
  obtain ⟨src,a,hit,listed⟩ := final.2 m p fresh get
  obtain ⟨_,read,kind⟩ := final.1 p.owner src
  cases Option.some.inj (read.symm.trans hit)
  obtain ⟨i,s,rawAt,edge⟩ := src
  exact ⟨i,s,_,rawAt,edge,hit,kind,listed⟩

end RustM4.SourceAdmission
