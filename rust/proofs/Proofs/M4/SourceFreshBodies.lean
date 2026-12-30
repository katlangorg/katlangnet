import Proofs.M4.DiscoverSuffix

/-! A child module can start after arbitrary earlier tables. Track both
row addresses and every listed member through the declaration pass,
including slots allocated after the parsed scopes. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM2 Lowering SourceImage.Discovery

namespace SourceFreshBodies

private def Row (base g : graph.Graph) (id : graph.Rows) : Prop :=
  ∃ v, g.rows.val[id.val]? = some v ∧ ∀ n ∈ v.val, base.nodes.val.length ≤ n.val

/-- Keep all fields that can later be selected by a change of kind. -/
private def Body (base g : graph.Graph) (a : graph.Algorithm) : Prop :=
  Row base g a.opens ∧ Row base g a.output ∧
  (∀ u ∈ a.arms.val, base.bodies.val.length ≤ u.body.val) ∧
  ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p ∧
    base.bodies.val.length ≤ p.body.val

private def Fresh (base g : graph.Graph) : Prop :=
  base.nodes.val.length ≤ g.nodes.val.length ∧
  base.bodies.val.length ≤ g.bodies.val.length ∧ Row base g 0#usize ∧
  ∀ (i : graph.Instance) a, base.bodies.val.length ≤ i.val →
    g.bodies.val[i.val]? = some a → Body base g a

variable {base g h : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {unit : graph.Unit} {t : Slice U16} {d : raw.Document}

private theorem Row.jobs {id} (ok : Row base g id) : ∀ j ∈ rowJobs g id, Since base j := by
  obtain ⟨v,get,all⟩ := ok
  intro j hit
  simp only [rowJobs,get,Option.map_some,Option.getD_some] at hit
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
  exact all _ mem

private theorem Body.jobs (ok : Body base g a) : ∀ j ∈ contents g a, Since base j := by
  obtain ⟨opens,output,arms,props⟩ := ok
  intro j hit
  rcases List.mem_append.mp hit with first | other
  · exact opens.jobs _ first
  split at other
  · obtain ⟨_,mem,rfl⟩ := List.mem_map.mp other
    exact arms _ mem
  rcases List.mem_append.mp other with member | last
  · obtain ⟨m,mem,rfl⟩ := List.mem_map.mp member
    obtain ⟨_,get,low⟩ := props m mem
    simp only [propJob,get]
    exact low
  exact output.jobs _ last

private theorem translated {x y : Usize} (data : Rebased (baseOf unit base) t d g)
    (edge : Edge (baseOf unit base).bundles x y) (inside : x.val < d.tree.bundles.val.length) :
    Row base g y := by
  obtain ⟨v,get,pairs⟩ := data.rows _ _ (List.getElem?_eq_getElem inside)
  rw [←edge] at get
  refine ⟨v,get,SourceImage.across pairs ?_⟩
  intro _ _ _ address
  rw [address]
  exact Nat.le_add_right _ _

/-- Use the same parsed index for the shell and the empty member and arm lists. -/
private theorem shells (valid : Configured.Absent.Indices d.tree)
    (empty : Ownership.containsRows base 0#usize []) (prior : Existing base g)
    (data : Rebased (baseOf unit base) t d g) (sizes : Sizes base g d.tree)
    (count : g.bodies.val.length = base.bodies.val.length + d.tree.bodies.val.length)
    (all : Bodies (baseOf unit base) base.next_identity.val d.tree g)
    (unused : ∀ (k : Nat) s, d.tree.bodies.val[k]? = some s →
      ∃ b, g.bodies.val[base.bodies.val.length+k]? = some b ∧ Empty b) :
    Fresh base g := by
  obtain ⟨v,read,blank⟩ := empty
  refine ⟨by rw [sizes.nodes]; exact Nat.le_add_right _ _,
    by rw [count]; exact Nat.le_add_right _ _,⟨v,prior.rows _ _ read,by simp [blank]⟩,?_⟩
  intro j b low hit
  have high := (List.getElem?_eq_some_iff.mp hit).choose
  rw [count] at high
  have inside : j.val - base.bodies.val.length < d.tree.bodies.val.length := by omega
  have get := List.getElem?_eq_getElem inside
  obtain ⟨_,atBody,⟨_,opens,output⟩,_⟩ := all _ _ get
  obtain ⟨_,atSlot,_,props,arms,_⟩ := unused _ _ get
  change g.bodies.val[base.bodies.val.length + (j.val - base.bodies.val.length)]? = some _ at atBody
  rw [Nat.add_sub_of_le low] at atBody atSlot
  cases Option.some.inj (atBody.symm.trans hit)
  cases Option.some.inj (atSlot.symm.trans hit)
  obtain ⟨left,right⟩ := valid.rows _ (List.getElem_mem inside)
  exact ⟨translated data opens left,translated data output right,by simp [arms],by simp [props]⟩

private theorem Row.keep {id} (ok : Row base g id) (rows : Keeps g.rows.val h.rows.val) :
    Row base h id := by
  obtain ⟨v,get,all⟩ := ok
  exact ⟨v,rows _ _ get,all⟩

private theorem Fresh.tables (ok : Fresh base g) (same : h.bodies = g.bodies)
    (nodes : h.nodes = g.nodes) (rows : Keeps g.rows.val h.rows.val)
    (members : Keeps g.members.val h.members.val) : Fresh base h := by
  obtain ⟨ns,bs,zero,all⟩ := ok
  refine ⟨by rwa [nodes],by rwa [same],zero.keep rows,?_⟩
  intro j b low read
  rw [same] at read
  obtain ⟨opens,output,arms,props⟩ := all j b low read
  refine ⟨opens.keep rows,output.keep rows,arms,?_⟩
  intro m mem
  obtain ⟨p,get,bound⟩ := props m mem
  exact ⟨p,members _ _ get,bound⟩

private theorem Fresh.names (ok : Fresh base g) (names : graph.Names) :
    Fresh base {g with names} := ok

private theorem Fresh.edit (ok : Fresh base g) {back}
    (call : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm)
    (fields : Body base g a → Body base g b) : Fresh base (back b) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  obtain ⟨nodes,bodies,zero,all⟩ := ok
  refine ⟨nodes,by rw [put_length]; exact bodies,zero,?_⟩
  intro j x low hit
  by_cases same : j = i
  · subst j
    cases Option.some.inj (hit.symm.trans (put_self read b))
    exact fields (all _ _ low read)
  rw [put_other _ same] at hit
  exact all _ _ low hit

private theorem Fresh.slot (ok : Fresh base g) {kind}
    (call : graph.Graph.slot g kind = .ok (i,h)) :
    Fresh base h ∧ base.bodies.val.length ≤ i.val := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have add : v.val = g.bodies.val ++ [unused g.next_identity kind] := Host.pushedAny push
  obtain ⟨nodes,bodies,zero,all⟩ := ok
  refine ⟨⟨nodes,?_,zero,?_⟩,bodies⟩
  · change _ ≤ v.val.length
    rw [add,List.length_append]
    exact bodies.trans (Nat.le_add_right _ _)
  intro j x low hit
  change v.val[j.val]? = some x at hit
  rw [add] at hit
  by_cases old : j.val < g.bodies.val.length
  · rw [List.getElem?_append_left old] at hit
    exact all _ _ low hit
  rw [List.getElem?_append_right (Nat.le_of_not_gt old)] at hit
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hit)
  refine ⟨zero,zero,?_,?_⟩ <;> simp [unused]

/-- The new member index is the old table length. Read the actual property
at that index so the default case of propJob cannot be taken. -/
private theorem Fresh.declare (ok : Fresh base g) {p m}
    (call : graph.Graph.declare g p = .ok (m,h))
    (target : base.bodies.val.length ≤ p.body.val) : Fresh base h := by
  unfold graph.Graph.declare at call
  obtain ⟨v,add,call⟩ := returned call
  obtain ⟨⟨b,_⟩,edit,call⟩ := returned call
  obtain ⟨w,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have table := Host.pushedAny add
  have next : Fresh base {g with members := v} :=
    ok.tables rfl rfl (.refl _) (.append _ table)
  apply next.edit edit {b with properties := w}
  rintro ⟨opens,output,arms,props⟩
  refine ⟨opens,output,arms,?_⟩
  intro k mem
  change k ∈ w.val at mem
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · exact props k old
  exact ⟨p,by change v.val[g.members.val.length]? = some p; simp [table],target⟩

private theorem Fresh.expression (ok : Fresh base g) {v loc n}
    (call : graph.Graph.expression g v loc = .ok (n,h)) :
    Fresh base h ∧ base.nodes.val.length ≤ n.val := by
  unfold graph.Graph.expression at call
  obtain ⟨xs,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine ⟨⟨?_,ok.2⟩,ok.1⟩
  change _ ≤ xs.val.length
  rw [Host.pushedAny push,List.length_append]
  exact ok.1.trans (Nat.le_add_right _ _)

private theorem Fresh.single (ok : Fresh base g) {n id}
    (call : graph.Graph.single g n = .ok (id,h)) (low : base.nodes.val.length ≤ n.val) :
    Fresh base h ∧ Row base h id := by
  unfold graph.Graph.single at call
  obtain ⟨xs,one,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have rows := Host.pushedAny push
  refine ⟨ok.tables rfl rfl (.append _ rows) (.refl _),⟨xs,?_,?_⟩⟩
  · change v.val[g.rows.val.length]? = some xs
    simp [rows]
  simpa [Host.pushedAny one] using low

variable {r : lower.Region} {owner : graph.Instance} {src : graph.Property}

private theorem Fresh.signature (ok : Fresh base g) {v n}
    (call : graph.Graph.signature g v = .ok (n,h)) : Fresh base h := by
  unfold graph.Graph.signature at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok

private theorem captures {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r t g ps = .ok (h,out))
    (ok : Fresh base g) : Fresh base h := by
  induction xs generalizing it ps g with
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
    exact ih more call (ok.names names)

private theorem Fresh.unpack (ok : Fresh base g) {sigId ps}
    (call : lower.Region.unpack r ps t g = .ok (sigId,h)) : Fresh base h := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact ((captures (rest_start _) read ok).signature first).signature call

/-- Each target replaces two default outputs with singleton rows. Only the
projection is published by the declaration at the end of the iteration. -/
private theorem projections {it : Cursor raw.Pattern} {xs sigId} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner src t g sigId = .ok h)
    (ok : Fresh base g) : Fresh base h := by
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
    obtain ⟨⟨binding,_⟩,editHelper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨_,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,arg,call⟩ := returned call
    obtain ⟨⟨_,_⟩,args,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨rows,_⟩,singleton,call⟩ := returned call
    obtain ⟨⟨wrapper,_⟩,editWrapper,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    obtain ⟨read,node⟩ := ((ok.names names).slot helper).1.expression value
    obtain ⟨first,row⟩ := read.single bundle node
    have boundHelper := first.edit editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)}
      (fun old => ⟨old.1,row,old.2.2⟩)
    obtain ⟨next,target⟩ := boundHelper.slot projection
    obtain ⟨operand,index⟩ := (next.expression callee).1.expression arg
    obtain ⟨result,fresh⟩ := (operand.single args index).1.expression invoke
    obtain ⟨second,out⟩ := result.single singleton fresh
    have projected := second.edit editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)}
      (fun old => ⟨old.1,out,old.2.2⟩)
    rw [List.length_cons] at bound
    exact ih (it := j) more (by omega) call (projected.declare stored target)

private theorem Fresh.assignment (ok : Fresh base g) {v}
    (call : lower.Region.assignment r owner src v t g = .ok h) : Fresh base h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  exact projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (rest_start _) (by simp) call (ok.unpack first)

private theorem arm {c u} (call : lower.Region.arm r c = .ok u) :
    r.bodies.val ≤ u.body.val := by
  unfold lower.Region.arm at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,loc,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact SourceImage.Imported.offset loc

private theorem Body.addArm (ok : Body base g a) {u v}
    (write : v = a.arms.val ++ [u]) (low : base.bodies.val.length ≤ u.body.val) :
    ∀ x ∈ v, base.bodies.val.length ≤ x.body.val := by
  intro x mem
  rw [write,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · exact ok.2.2.1 _ old
  exact low

private theorem branches {it : Iter raw.Clause} {xs} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g owner = .ok h)
    (off : base.bodies.val.length ≤ r.bodies.val) (ok : Fresh base g) : Fresh base h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons head tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,made,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨family,_⟩,group,call⟩ := returned call
    obtain ⟨arms,push,call⟩ := returned call
    have first := ok.edit own {branch with kind := .Branch} id
    apply ih more call
    apply first.edit group {family with arms}
    exact fun old => ⟨old.1,old.2.1,old.addArm (Host.pushedAny push) (off.trans (arm made)),old.2.2.2⟩

private theorem family {cs} (call : lower.Region.family r owner cs t g = .ok h)
    (off : base.bodies.val.length ≤ r.bodies.val) (ok : Fresh base g) : Fresh base h := by
  unfold lower.Region.family at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,loc,call⟩ := returned call
      obtain ⟨⟨b,_⟩,edit,call⟩ := returned call
      obtain ⟨parameters,_,call⟩ := returned call
      obtain ⟨_,made,call⟩ := returned call
      obtain ⟨arms,push,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have updated := ok.edit edit {b with kind := .Written, parameters, arms} fun old =>
        ⟨old.1,old.2.1,old.addArm (Host.pushedAny push) (off.trans (arm made)),old.2.2.2⟩
      exact (updated.names names).declare stored (off.trans (SourceImage.Imported.offset loc))
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,added,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨start,target⟩ := ok.slot slot
    have built := branches (rest_start _) added off start
    exact (built.names names).declare stored target

private theorem members {tree} {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner t tree g = .ok h)
    (off : base.bodies.val.length ≤ r.bodies.val) (ok : Fresh base g) : Fresh base h := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons decl ds ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    cases decl with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,loc,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      exact ih more call ((ok.names names).declare stored (off.trans (SourceImage.Imported.offset loc)))
    | Assignment serial row targets body =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,loc,call⟩ := returned call
      obtain ⟨⟨b,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,added,call⟩ := returned call
      have held := (ok.names names).edit edit {b with assignment := some (.Holder row)} id
      have first := held.declare stored (off.trans (SourceImage.Imported.offset loc))
      exact ih more call (first.assignment added)
    | Clauses =>
      obtain ⟨group,_,call⟩ := returned call
      cases group with
      | none => simp at call
      | some cs =>
        obtain ⟨_,added,call⟩ := returned call
        exact ih more call (family added off ok)

private theorem owners {tree} {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r t tree it g = .ok h)
    (off : base.bodies.val.length ≤ r.bodies.val) (ok : Fresh base g) : Fresh base h := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons s ss ih =>
    obtain ⟨j,read,tail,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound
    exact ih (it := j) tail (by omega) call (members (rest_start _) step off ok)

end SourceFreshBodies

open SourceFreshBodies

/-- Discovery from a newly appended body stays in the child module's
node and body suffixes, even for generated algorithms. -/
theorem source_fresh_bodies {unit : graph.Unit} {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} {g h : graph.Graph}
    (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (empty : Ownership.containsRows g 0#usize [])
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    ∀ (i : graph.Instance) a, g.bodies.val.length ≤ i.val →
      h.bodies.val[i.val]? = some a →
        ∀ j ∈ contents h a, Since g j := by
  obtain ⟨_,prior,data,_,_,_,count,_,_,all,unused,_,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have first := shells (ParserRoom.Extent.indices read) empty prior data sizes count all unused
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have final := owners rest (by simp [enumerated]) pass le_rfl first
  intro i a low hit
  exact (final.2.2.2 i a low hit).jobs

end RustM4.SourceAdmission
