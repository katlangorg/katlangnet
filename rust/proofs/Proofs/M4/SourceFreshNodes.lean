import Proofs.M4.DiscoverSuffix

/-! Discovery successors of the node interval allocated by one append.
The prefix may contain equal expressions at unrelated addresses. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM2 Lowering SourceImage.Discovery

namespace SourceFreshNodes

open Ownership (children arguments tagged)
open Configured.Absent (Indexed Indices Routed Growth)

variable {base g h : graph.Graph} {unit : graph.Unit} {t : Slice U16} {d : raw.Document}
  {term : graph.Term} {n : graph.Node} {es : List Ownership.Address}

-- Keep the actual list, including repeated operands and the dot fallback.
-- Discovery filters the fallback only when turning addresses into jobs.
private def Fresh (base g : graph.Graph) (term : graph.Term) : Prop :=
  ∃ es, children g term = some es ∧ (∀ x ∈ es, base.nodes.val.length ≤ x.1.val) ∧
    ∀ b, term = .Block b → base.bodies.val.length ≤ b.val

private theorem Fresh.successors (ok : Fresh base g term) (order : children g term = some es)
    (n : graph.Node) : ∀ j ∈ (expression n es term).below, Since base j := by
  obtain ⟨_,read,nodes,bodies⟩ := ok
  cases Option.some.inj (read.symm.trans order)
  by_cases block : ∃ b, term = .Block b
  · obtain ⟨b,rfl⟩ := block
    intro j hit
    cases List.mem_singleton.mp hit
    exact bodies b rfl
  have below : (expression n es term).below = es.flatMap SourceImage.Discovery.target := by
    cases eq : term
    case Block b => exact (block ⟨b,eq⟩).elim
    all_goals rfl
  rw [below]
  intro j hit
  obtain ⟨x,seen,job⟩ := List.mem_flatMap.mp hit
  have low := nodes x seen
  unfold SourceImage.Discovery.target at job
  split at job
  · contradiction
  cases List.mem_singleton.mp job
  exact low

private theorem lowerBound {i j k : Usize} (edge : Edge k i j) : k.val ≤ j.val := by
  rw [edge]
  exact Nat.le_add_right _ _

private theorem row {i j} (data : Rebased (baseOf unit base) t d g)
    (edge : Edge (baseOf unit base).bundles i j) (inside : i.val < d.tree.bundles.val.length) :
    ∃ ys, g.rows.val[j.val]? = some ys ∧ ∀ x ∈ ys.val, base.nodes.val.length ≤ x.val := by
  obtain ⟨ys,get,pairs⟩ := data.rows _ _ (List.getElem?_eq_getElem inside)
  rw [← edge] at get
  exact ⟨ys,get,SourceImage.across pairs fun _ _ _ e => lowerBound e⟩

private theorem args {xs : List graph.Node} (ok : ∀ x ∈ xs, base.nodes.val.length ≤ x.val) :
    ∀ a ∈ arguments xs, base.nodes.val.length ≤ a.1.val := by
  intro a seen
  obtain ⟨⟨_,_⟩,atIndex,rfl⟩ := List.mem_map.mp seen
  exact ok _ (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp atIndex))

private theorem callEdge {r : graph.Rows} {v} (head : base.nodes.val.length ≤ n.val)
    (get : g.rows.val[r.val]? = some v) (items : ∀ x ∈ v.val, base.nodes.val.length ≤ x.val) :
    Fresh base g (.Call n r) :=
  ⟨_,Option.map_eq_some_iff.mpr ⟨v,get,rfl⟩,List.forall_mem_cons.mpr ⟨head,args items⟩,by simp⟩

private theorem blockEdge {b : graph.Instance} (low : base.bodies.val.length ≤ b.val) :
    Fresh base g (.Block b) :=
  ⟨[],rfl,by simp,by intro i eq; cases eq; exact low⟩

private theorem translated {f} (data : Rebased (baseOf unit base) t d g)
    (indices : Indexed d.tree f) (image : Image (baseOf unit base) t d g.names f term) :
    Fresh base g term := by
  cases image with
  | block edge => exact blockEdge (lowerBound edge)
  | grace e | unary e | spread e =>
    exact ⟨_,rfl,by simpa [tagged,baseOf] using lowerBound e,by simp⟩
  | binary a b =>
    exact ⟨_,rfl,by simpa [tagged,baseOf] using And.intro (lowerBound a) (lowerBound b),by simp⟩
  | list edge | capture edge =>
    obtain ⟨ys,get,items⟩ := row data edge indices
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨ys,get,rfl⟩,by simpa [tagged] using items,by simp⟩
  | call head edge =>
    obtain ⟨_,get,items⟩ := row data edge indices.2
    exact callEdge (lowerBound head) get items
  | project head edge =>
    obtain ⟨ys,get,items⟩ := row data edge indices
    refine ⟨_,Option.map_eq_some_iff.mpr ⟨ys,get,rfl⟩,?_,by simp⟩
    exact List.forall_mem_cons.mpr ⟨lowerBound head,by simpa [tagged] using items⟩
  | chain head edge =>
    obtain ⟨ys,get,pairs⟩ := data.links _ _ (List.getElem?_eq_getElem indices)
    rw [← edge] at get
    refine ⟨_,Option.map_eq_some_iff.mpr ⟨ys,get,rfl⟩,List.forall_mem_cons.mpr ⟨lowerBound head,?_⟩,
      by simp⟩
    have items : ∀ x ∈ ys.val, base.nodes.val.length ≤ x.operand.val :=
      SourceImage.across pairs fun _ _ _ e => lowerBound e.2
    simpa [tagged] using items
  | @dot _ _ opt _ _ _ targetRow _ receiver _ route fallback =>
    cases opt <;> cases targetRow <;> simp only [Optional] at route
    · exact ⟨_,rfl,by simpa [tagged,baseOf] using And.intro (lowerBound receiver) (lowerBound fallback),
        by simp⟩
    obtain ⟨ys,get,items⟩ := row data route indices
    refine ⟨_,Option.map_eq_some_iff.mpr ⟨ys,get,rfl⟩,?_,by simp⟩
    exact List.forall_mem_cons.mpr ⟨lowerBound receiver,
      List.forall_mem_cons.mpr ⟨lowerBound fallback,args items⟩⟩
  | _ => exact ⟨[],rfl,by simp,by simp⟩

-- The invariant starts at the saved node count, even after later owners
-- have added their own projection expressions to the same table.
private def Suffix (base g : graph.Graph) : Prop :=
  base.bodies.val.length ≤ g.bodies.val.length ∧ base.nodes.val.length ≤ g.nodes.val.length ∧
    ∀ (i : Nat) e, base.nodes.val.length ≤ i → g.nodes.val[i]? = some e → Fresh base g e.term

private theorem document (valid : Indices d.tree) (data : Rebased (baseOf unit base) t d g)
    (count : g.bodies.val.length = base.bodies.val.length + d.tree.bodies.val.length)
    (sizes : Sizes base g d.tree) : Suffix base g := by
  refine ⟨Nat.le.intro count.symm,Nat.le.intro sizes.nodes.symm,?_⟩
  intro i e low hit
  have high := (List.getElem?_eq_some_iff.mp hit).choose
  rw [sizes.nodes] at high
  have inside : i - base.nodes.val.length < d.tree.nodes.val.length := by omega
  obtain ⟨_,get,image,_⟩ := data.nodes _ _ (List.getElem?_eq_getElem inside)
  change g.nodes.val[base.nodes.val.length + (i - base.nodes.val.length)]? = some _ at get
  rw [Nat.add_sub_of_le low] at get
  cases Option.some.inj (get.symm.trans hit)
  exact translated data (valid.terms _ (List.getElem_mem inside)) image

private theorem Fresh.later (ok : Fresh base g term) (rows : Keeps g.rows.val h.rows.val)
    (links : h.links = g.links) : Fresh base h term := by
  obtain ⟨xs,get,rest⟩ := ok
  refine ⟨xs,?_,rest⟩
  cases term
  case Comparison => simpa only [children,links] using get
  case Dot _ _ _ opt _ =>
    cases opt
    · exact get
    obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp get
    exact Option.map_eq_some_iff.mpr ⟨_,rows _ _ read,rfl⟩
  case Capture | List | Call | Select =>
    obtain ⟨_,read,rfl⟩ := Option.map_eq_some_iff.mp get
    exact Option.map_eq_some_iff.mpr ⟨_,rows _ _ read,rfl⟩
  all_goals exact get

private theorem Suffix.same (ok : Suffix base g) (bodies : g.bodies.val.length ≤ h.bodies.val.length)
    (nodes : h.nodes = g.nodes) (rows : h.rows = g.rows) (links : h.links = g.links) :
    Suffix base h := by
  refine ⟨ok.1.trans bodies,by rw [nodes]; exact ok.2.1,?_⟩
  intro i e low hit
  rw [nodes] at hit
  exact (ok.2.2 i e low hit).later (by rw [rows]; exact .refl _) links

private theorem Suffix.names (ok : Suffix base g) (names : graph.Names) :
    Suffix base {g with names} := ok.same le_rfl rfl rfl rfl

private theorem Suffix.edit {i a back} (ok : Suffix base g)
    (call : graph.Graph.edit g i = .ok (a,back)) (x : graph.Algorithm) : Suffix base (back x) := by
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  exact ok.same (by rw [put_length]) rfl rfl rfl

private theorem Suffix.slot {b k} (ok : Suffix base g) (call : graph.Graph.slot g k = .ok (b,h)) :
    Suffix base h ∧ base.bodies.val.length ≤ b.val := by
  obtain ⟨index,count⟩ := SlotCount.slot call
  refine ⟨?_,by rw [index]; exact ok.1⟩
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok.same (by rw [count]; omega) rfl rfl rfl

-- With zero visitor charge neither the body count nor the node count
-- can increase. Rows may still grow, so carry their successful reads.
private theorem Suffix.zero {k} (ok : Suffix base g) (step : Routed g h 0 k) : Suffix base h := by
  refine ⟨ok.1.trans step.adds.bodies,ok.2.1.trans step.adds.nodes,?_⟩
  intro i e low hit
  have high := (List.getElem?_eq_some_iff.mp hit).choose
  have bound := step.fits
  have more := step.adds.bodies
  unfold Configured.Absent.size at bound
  have prior : i < g.nodes.val.length := by omega
  have read := List.getElem?_eq_getElem prior
  have get := read.trans ((step.adds.preserved _ _ read).symm.trans hit)
  exact (ok.2.2 i e low get).later step.adds.original step.links

private theorem Suffix.insert (ok : Suffix base g)
    (call : graph.Graph.expression g term none = .ok (n,h)) (fresh : Fresh base g term) :
    Suffix base h ∧ base.nodes.val.length ≤ n.val ∧ n.val < h.nodes.val.length := by
  unfold graph.Graph.expression at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have update := Host.pushedAny push
  have high : g.nodes.val.length < v.val.length := by simp [update]
  refine ⟨⟨ok.1,ok.2.1.trans high.le,?_⟩,ok.2.1,high⟩
  intro i e low hit
  change v.val[i]? = some e at hit
  rw [update] at hit
  by_cases before : i < g.nodes.val.length
  · rw [List.getElem?_append_left before] at hit
    exact (ok.2.2 i e low hit).later (.refl _) rfl
  rw [List.getElem?_append_right (Nat.le_of_not_gt before)] at hit
  cases List.mem_singleton.mp (List.mem_of_getElem? hit)
  exact fresh.later (.refl _) rfl

variable {r : lower.Region} {owner : graph.Instance} {src : graph.Property} {tree : raw.Tree}

private theorem readEdge {key} : Fresh base g (.Read key) := ⟨[],rfl,by simp,by simp⟩

private theorem projections {it : Cursor raw.Pattern} {xs sigId} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner src t g sigId = .ok h)
    (ok : Suffix base g) : Suffix base h := by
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
    obtain ⟨⟨_,_⟩,argsRow,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨rows,_⟩,result,call⟩ := returned call
    obtain ⟨⟨wrapper,_⟩,editWrapper,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    obtain ⟨allocated,body⟩ := (ok.names names).slot helper
    obtain ⟨read,_,active⟩ := allocated.insert value readEdge
    have outputAt := read.zero (Routed.single bundle active).1
    have boundHelper := outputAt.edit editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)}
    obtain ⟨block,fn,_⟩ := (boundHelper.slot projection).1.insert callee (blockEdge body)
    obtain ⟨input,fresh,live⟩ := block.insert arg readEdge
    obtain ⟨add,_,_,atArgs,one⟩ := Routed.single argsRow live
    have supplied := callEdge fn atArgs (by simpa [one] using fresh)
    obtain ⟨invoked,_,placed⟩ := (input.zero add).insert invoke supplied
    have ready := invoked.zero (Routed.single result placed).1
    have done := ready.edit editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)}
    rw [List.length_cons] at bound
    exact ih (it := j) more (by omega) call (done.zero (Growth.declared stored))

private theorem assignment {ps : Slice raw.Pattern}
    (call : lower.Region.assignment r owner src ps t g = .ok h)
    (ok : Suffix base g) : Suffix base h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,setup,call⟩ := returned call
  exact projections (it := ⟨⟨ps,0⟩,0#usize⟩) (xs := ps.val)
    (rest_start _) (by simp) call (ok.zero (Growth.unpack setup))

private theorem branches {it : Iter raw.Clause} {xs family} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g family = .ok h)
    (ok : Suffix base g) : Suffix base h := by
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
    have first := ok.edit branch {a with kind := .Branch}
    exact ih more call (first.edit group {b with arms})

private theorem family {cs} (call : lower.Region.family r owner cs t g = .ok h)
    (ok : Suffix base g) : Suffix base h := by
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
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have put := ok.edit edit {a with kind := .Written, parameters, arms}
      exact (put.names names).zero (Growth.declared stored)
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,group,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    have made := branches (rest_start _) group (ok.slot slot).1
    exact (made.names names).zero (Growth.declared stored)

private theorem members {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner t tree g = .ok h)
    (ok : Suffix base g) : Suffix base h := by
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
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      exact ih more call ((ok.names names).zero (Growth.declared stored))
    | Assignment serial row targets body =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have hold := (ok.names names).edit edit {a with assignment := some (.Holder row)}
      exact ih more call (assignment enter (hold.zero (Growth.declared stored)))
    | Clauses =>
      obtain ⟨o,_,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,group,call⟩ := returned call
        exact ih more call (family group ok)

private theorem owners {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r t tree it g = .ok h)
    (ok : Suffix base g) : Suffix base h := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons s ss ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [declareAt,lower.append_loop5,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    rw [List.length_cons] at bound
    exact ih (it := j) more (by omega) call (members (iterates s.declarations) step ok)

end SourceFreshNodes

open SourceFreshNodes

theorem source_fresh_nodes {unit : graph.Unit} {t : Slice U16} {cap : Usize} {profile : reader.Profile}
    {d : raw.Document} {g h : graph.Graph}
    (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    ∀ (n : graph.Node) e es, g.nodes.val.length ≤ n.val →
      h.nodes.val[n.val]? = some e → Ownership.children h e.term = some es →
        ∀ j ∈ (expression n es e.term).below, Since g j := by
  obtain ⟨a,_,data,_,_,_,count,_,_,_,_,_,sizes,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have first := document (ParserRoom.Extent.indices read) data count sizes
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have final := owners rest (by simp [enumerated]) pass first
  intro n e es low get order
  exact (final.2.2 n.val e low get).successors order n

end RustM4.SourceAdmission
