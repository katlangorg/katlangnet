import Proofs.M4.SourceScheduledResolutionCarried
import Proofs.M4.SourceStoredFallback
import Proofs.M4.SourceMemberOwner
import Proofs.M4.SourceFreshBodies

/-! The declaration pass of the lowering appends reads, blocks and calls, but
no dot. The bodies that it reserves keep the blank row of opens, and a clause
family keeps the blank row of outputs as well. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {n b : Nat} {g h : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {t : Slice U16} {r : lower.Region} {owner : graph.Instance} {src : graph.Property}

/-- The part of a graph after the document holds no dot and opens nothing. -/
private structure Bare (n b : Nat) (g : graph.Graph) : Prop where
  nodes : n ≤ g.nodes.val.length
  bodies : b ≤ g.bodies.val.length
  terms : ∀ (i : Nat) e, n ≤ i → g.nodes.val[i]? = some e → ∀ m k s x f, e.term ≠ .Dot m k s x f
  rows : ∀ (i : graph.Instance) a, b ≤ i.val → g.bodies.val[i.val]? = some a →
    a.opens = 0#usize ∧ (a.kind = .Family → a.output = 0#usize)

private theorem Bare.same (ok : Bare n b g) (nodes : h.nodes = g.nodes)
    (bodies : h.bodies = g.bodies) : Bare n b h :=
  ⟨by rw [nodes]; exact ok.nodes,by rw [bodies]; exact ok.bodies,by rw [nodes]; exact ok.terms,
    by rw [bodies]; exact ok.rows⟩

private theorem Bare.edit (ok : Bare n b g) {back}
    (call : graph.Graph.edit g i = .ok (a,back)) (c : graph.Algorithm) (opens : c.opens = a.opens)
    (output : c.kind = .Family → a.kind = .Family ∧ c.output = a.output) : Bare n b (back c) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  refine ⟨ok.nodes,by rw [put_length]; exact ok.bodies,ok.terms,?_⟩
  intro j x low hit
  by_cases same : j = i
  · subst j
    cases Option.some.inj (hit.symm.trans (put_self read c))
    obtain ⟨first,last⟩ := ok.rows _ _ low read
    refine ⟨opens.trans first,fun kind => ?_⟩
    obtain ⟨was,eq⟩ := output kind
    exact eq.trans (last was)
  rw [put_other _ same] at hit
  exact ok.rows _ _ low hit

private theorem Bare.slot (ok : Bare n b g) {kind}
    (call : graph.Graph.slot g kind = .ok (i,h)) :
    Bare n b h ∧ ∀ c, h.bodies.val[i.val]? = some c → c.kind = kind := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have add : v.val = g.bodies.val ++ [unused g.next_identity kind] := Host.pushedAny push
  refine ⟨⟨ok.nodes,?_,ok.terms,?_⟩,?_⟩
  · change _ ≤ v.val.length
    rw [add,List.length_append]
    exact ok.bodies.trans (Nat.le_add_right _ _)
  · intro j x low hit
    change v.val[j.val]? = some x at hit
    rw [add] at hit
    by_cases old : j.val < g.bodies.val.length
    · rw [List.getElem?_append_left old] at hit
      exact ok.rows _ _ low hit
    rw [List.getElem?_append_right (Nat.le_of_not_gt old)] at hit
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hit)
    exact ⟨rfl,fun _ => rfl⟩
  intro c hit
  change v.val[g.bodies.val.length]? = some c at hit
  rw [add] at hit
  simp only [List.getElem?_concat_length,Option.some.injEq] at hit
  subst hit
  rfl

private theorem Bare.declare (ok : Bare n b g) {p m}
    (call : graph.Graph.declare g p = .ok (m,h)) : Bare n b h := by
  unfold graph.Graph.declare at call
  obtain ⟨v,_,call⟩ := returned call
  obtain ⟨⟨c,_⟩,edit,call⟩ := returned call
  obtain ⟨w,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact (ok.same (h := {g with members := v}) rfl rfl).edit edit {c with properties := w} rfl
    fun kind => ⟨kind,rfl⟩

private theorem Bare.expression (ok : Bare n b g) {v : graph.Term} {loc m}
    (call : graph.Graph.expression g v loc = .ok (m,h))
    (plain : ∀ m k s x f, v ≠ .Dot m k s x f) : Bare n b h ∧ h.bodies = g.bodies := by
  unfold graph.Graph.expression at call
  obtain ⟨xs,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have add := Host.pushedAny push
  refine ⟨⟨?_,ok.bodies,?_,ok.rows⟩,rfl⟩
  · change _ ≤ xs.val.length
    rw [add,List.length_append]
    exact ok.nodes.trans (Nat.le_add_right _ _)
  intro j e low hit
  change xs.val[j]? = some e at hit
  rw [add] at hit
  by_cases old : j < g.nodes.val.length
  · rw [List.getElem?_append_left old] at hit
    exact ok.terms j e low hit
  rw [List.getElem?_append_right (Nat.le_of_not_gt old)] at hit
  cases List.mem_singleton.mp (List.mem_of_getElem? hit)
  exact plain

private theorem Bare.single (ok : Bare n b g) {m id}
    (call : graph.Graph.single g m = .ok (id,h)) : Bare n b h ∧ h.bodies = g.bodies := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨ok.same rfl rfl,rfl⟩

private theorem Bare.signature (ok : Bare n b g) {v m}
    (call : graph.Graph.signature g v = .ok (m,h)) : Bare n b h := by
  unfold graph.Graph.signature at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok.same rfl rfl

private theorem Bare.named (ok : Bare n b g) (names : graph.Names) : Bare n b {g with names} :=
  ok.same rfl rfl

private theorem captures {it : Iter raw.Pattern} {xs ps out} (rest : Rest it xs)
    (call : lower.Region.unpack_loop it r t g ps = .ok (h,out)) (ok : Bare n b g) :
    Bare n b h := by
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
    exact ih more call (ok.named names)

private theorem Bare.unpack (ok : Bare n b g) {sigId ps}
    (call : lower.Region.unpack r ps t g = .ok (sigId,h)) : Bare n b h := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact ((captures (rest_start _) read ok).signature first).signature call

private theorem projections {it : Cursor raw.Pattern} {xs sigId} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner src t g sigId = .ok h)
    (ok : Bare n b g) : Bare n b h := by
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
    obtain ⟨one,kind⟩ := (ok.named names).slot helper
    obtain ⟨two,same2⟩ := one.expression value fun _ _ _ _ _ => nofun
    obtain ⟨three,same3⟩ := two.single bundle
    have plain : binding.kind = .Written := kind _ (by
      have read := (SourceImage.PropertyOwners.slotOf editHelper).1
      rwa [same3,same2] at read)
    have four := three.edit editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId it.count)} rfl
      fun family => by cases plain.symm.trans family
    obtain ⟨five,kind⟩ := four.slot projection
    obtain ⟨six,same6⟩ := five.expression callee fun _ _ _ _ _ => nofun
    obtain ⟨seven,same7⟩ := six.expression arg fun _ _ _ _ _ => nofun
    obtain ⟨eight,same8⟩ := seven.single args
    obtain ⟨nine,same9⟩ := eight.expression invoke fun _ _ _ _ _ => nofun
    obtain ⟨ten,same10⟩ := nine.single singleton
    have plain : wrapper.kind = .Inferred := kind _ (by
      have read := (SourceImage.PropertyOwners.slotOf editWrapper).1
      rwa [same10,same9,same8,same7,same6] at read)
    have projected := ten.edit editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body it.count)} rfl
      fun family => by cases plain.symm.trans family
    rw [List.length_cons] at bound
    exact ih (it := j) more (by omega) call (projected.declare stored)

private theorem Bare.assignment (ok : Bare n b g) {v}
    (call : lower.Region.assignment r owner src v t g = .ok h) : Bare n b h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,first,call⟩ := returned call
  exact projections (xs := v.val) (it := ⟨⟨v,0⟩,0#usize⟩)
    (rest_start _) (by simp) call (ok.unpack first)

private theorem branches {it : Iter raw.Clause} {xs} (rest : Rest it xs)
    (call : lower.Region.family_loop it r g owner = .ok h) (ok : Bare n b g) : Bare n b h := by
  induction xs generalizing it g with
  | nil =>
    rw [lower.Region.family_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons head tail ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.family_loop,get,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨branch,_⟩,own,call⟩ := returned call
    obtain ⟨⟨family,_⟩,group,call⟩ := returned call
    obtain ⟨arms,_,call⟩ := returned call
    have first := ok.edit own {branch with kind := .Branch} rfl fun kind => by cases kind
    exact ih more call (first.edit group {family with arms} rfl fun kind => ⟨kind,rfl⟩)

private theorem family {cs} (call : lower.Region.family r owner cs t g = .ok h)
    (ok : Bare n b g) : Bare n b h := by
  unfold lower.Region.family at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨c,_⟩,edit,call⟩ := returned call
      obtain ⟨parameters,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨arms,_,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have updated := ok.edit edit {c with kind := .Written, parameters, arms} rfl
        fun kind => by cases kind
      exact (updated.named names).declare stored
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,added,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    exact ((branches (rest_start _) added (ok.slot slot).1).named names).declare stored

private theorem members {tree} {it : Iter raw.Declaration} {ds} (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner t tree g = .ok h) (ok : Bare n b g) :
    Bare n b h := by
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
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      exact ih more call ((ok.named names).declare stored)
    | Assignment serial row targets body =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨c,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,added,call⟩ := returned call
      have held := (ok.named names).edit edit {c with assignment := some (.Holder row)} rfl
        fun kind => ⟨kind,rfl⟩
      exact ih more call ((held.declare stored).assignment added)
    | Clauses =>
      obtain ⟨group,_,call⟩ := returned call
      cases group with
      | none => simp at call
      | some cs =>
        obtain ⟨_,added,call⟩ := returned call
        exact ih more call (family added ok)

private theorem owners {tree} {it : Cursor raw.Scope} {ss} (rest : Rest it.iter ss)
    (bound : it.count.val + ss.length ≤ Usize.max)
    (call : declareAt r t tree it g = .ok h) (ok : Bare n b g) : Bare n b h := by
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
    exact ih (it := j) tail (by omega) call (members (rest_start _) step ok)

/-- An entry of a parsed tree is a fallback, or the operand of a Grace that is one. -/
def Beside (a : raw.Tree) (f c : raw.Node) : Prop :=
  c = f ∨ ∃ e flags, a.nodes.val[f.val]? = some e ∧ e.form = .Grace c flags

/-- What the parser owes. The stored fallback of a dot is a name, or one Grace
over a name, and no open row of a body holds it or its operand. -/
def OpenNames : Prop :=
  ∀ t cap profile d, parser.parse t cap profile = .ok d → Clauses.Fallbacks d.tree ∧
    ∀ e ∈ d.tree.nodes.val, ∀ m k x f, e.form = .Dot m k x f →
      ∀ s ∈ d.tree.bodies.val, ∀ v, d.tree.bundles.val[s.opens.val]? = some v →
        ∀ c ∈ v.val, ¬Beside d.tree f c

private theorem numbered {k : Nat} (cap : k ≤ Usize.max) : ∃ w : Usize, w.val = k :=
  ⟨Usize.ofNatCore k (by
    have := Nat.two_pow_pos System.Platform.numBits
    simp [Usize.max,Usize.numBits] at cap ⊢
    omega),rfl⟩

/-- The shape of a lowered document follows from the shape of its tree. -/
theorem shape_of_names (names : OpenNames) : DocumentShape := by
  intro t cap profile d read unit g h index counted fit empty call
  obtain ⟨shape,apart⟩ := names t cap profile d read
  have valid := ParserRoom.Extent.indices read
  obtain ⟨_,again,_,_,linked,_⟩ := Lowering.append index counted fit
  cases (Prod.mk.inj (Result.ok_injective (again.symm.trans call))).2
  have kinds := SourceAdmission.source_scope_kind index fit call
  obtain ⟨a,prior,_,_,_,_,count,_,_,_,_,_,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  rw [(Prod.mk.inj (Result.ok_injective done)).2] at pass
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have adds := (Absent.Growth.owners rest (by simp [enumerated]) pass).adds
  have bare : Bare (g.nodes.val.length + d.tree.nodes.val.length)
      (g.bodies.val.length + d.tree.bodies.val.length) h := by
    refine owners rest (by simp [enumerated]) pass ⟨sizes.nodes.ge,count.ge,?_,?_⟩
    · intro i e low hit
      have := (List.getElem?_eq_some_iff.mp hit).choose
      rw [sizes.nodes] at this
      omega
    intro i b low hit
    have := (List.getElem?_eq_some_iff.mp hit).choose
    rw [count] at this
    omega
  have blank : Ownership.containsRows h 0#usize [] := by
    obtain ⟨v,at_,nil⟩ := empty
    exact ⟨v,adds.original _ _ (prior.rows _ _ at_),nil⟩
  obtain ⟨first,shells⟩ := linked.shells
  have nodeAt := linked.tables.nodes
  have rowAt := linked.tables.rows
  constructor
  · intro i b low hit kind
    by_cases extra : g.bodies.val.length + d.tree.bodies.val.length ≤ i.val
    · obtain ⟨opens,output⟩ := bare.rows i b extra hit
      rw [opens,output kind]
      exact ⟨blank,blank⟩
    have inside : i.val - g.bodies.val.length < d.tree.bodies.val.length := by omega
    obtain ⟨w,eq⟩ := numbered (inside.le.trans d.tree.bodies.property)
    obtain ⟨c,at_,other⟩ := kinds w _ (List.getElem?_eq_getElem (by rw [eq]; exact inside)) i (by
      change i.val = g.bodies.val.length + w.val
      omega)
    cases Option.some.inj (at_.symm.trans hit)
    exact (other kind).elim
  intro n e m k s x f low hit dot c side
  have inside : n.val - g.nodes.val.length < d.tree.nodes.val.length := by
    by_contra far
    exact bare.terms n.val e (by omega) hit m k s x f dot
  obtain ⟨y,at_,image,_⟩ := nodeAt _ _ (List.getElem?_eq_getElem inside)
  change h.nodes.val[g.nodes.val.length + (n.val - g.nodes.val.length)]? = _ at at_
  rw [Nat.add_sub_of_le low] at at_
  cases Option.some.inj (at_.symm.trans hit)
  rw [dot] at image
  generalize form : (d.tree.nodes.val[n.val - g.nodes.val.length]).form = z at image
  cases image with
  | @dot _ _ _ f' _ _ _ _ _ _ _ back =>
  have mem := List.getElem_mem inside
  obtain ⟨w,stored,kind⟩ := shape _ mem _ _ _ _ form
  obtain ⟨v,found,copy,_⟩ := nodeAt _ _ stored
  have spot : f.val = g.nodes.val.length + f'.val := back
  change h.nodes.val[g.nodes.val.length + f'.val]? = _ at found
  rw [← spot] at found
  -- The entry of the document that `c` copies.
  have origin : ∃ c' : raw.Node, c.val = g.nodes.val.length + c'.val ∧ Beside d.tree f' c' ∧
      ∃ v, h.nodes.val[c.val]? = some v ∧ ((∃ key, v.term = .Read key) ∨
        c = f ∧ ∃ o left right, v.term = .Grace o left right) := by
    rcases kind with ⟨field,plain⟩ | ⟨j,flags,u,field,wrap,inner,plain⟩
    · rw [plain] at copy
      generalize outer : v.term = z at copy
      cases copy
      rcases side with rfl | ⟨v',left,right,same,grace⟩
      · exact ⟨f',spot,.inl rfl,v,found,.inl ⟨_,outer⟩⟩
      cases Option.some.inj (found.symm.trans same)
      cases outer.symm.trans grace
    rw [wrap] at copy
    generalize outer : v.term = z at copy
    cases copy with
    | grace next =>
    rcases side with rfl | ⟨v',left,right,same,grace⟩
    · exact ⟨f',spot,.inl rfl,v,found,.inr ⟨rfl,_,_,_,outer⟩⟩
    cases Option.some.inj (found.symm.trans same)
    cases outer.symm.trans grace
    obtain ⟨o,below,last,_⟩ := nodeAt _ _ inner
    change h.nodes.val[g.nodes.val.length + j.val]? = _ at below
    have here : c.val = g.nodes.val.length + j.val := next
    rw [← here] at below
    rw [plain] at last
    generalize bottom : o.term = z at last
    cases last
    exact ⟨j,here,.inr ⟨w,flags,stored,wrap⟩,o,below,.inl ⟨_,bottom⟩⟩
  obtain ⟨c',spot,beside,facts⟩ := origin
  refine ⟨by omega,facts,?_⟩
  intro i b v low hit row held
  by_cases extra : g.bodies.val.length + d.tree.bodies.val.length ≤ i.val
  · obtain ⟨u,at_,nil⟩ := blank
    rw [(bare.rows i b extra hit).1] at row
    cases Option.some.inj (row.symm.trans at_)
    rw [nil] at held
    cases held
  have inside : i.val - g.bodies.val.length < d.tree.bodies.val.length := by omega
  obtain ⟨b',at_,fields,_⟩ := shells _ _ (List.getElem?_eq_getElem inside)
  change h.bodies.val[g.bodies.val.length + (i.val - g.bodies.val.length)]? = _ at at_
  rw [Nat.add_sub_of_le low] at at_
  cases Option.some.inj (at_.symm.trans hit)
  have scope := List.getElem_mem inside
  have source := List.getElem?_eq_getElem (valid.rows _ scope).1
  obtain ⟨ys,at_,pairs⟩ := rowAt _ _ source
  rw [← fields.2.1] at at_
  cases Option.some.inj (at_.symm.trans row)
  refine SourceImage.across (ok := fun y => y ≠ c) pairs (fun x mem' y edge same => ?_) c held rfl
  subst same
  refine apart _ mem _ _ _ _ form _ scope _ source x mem' ?_
  have : x = c' := UScalar.eq_of_val_eq (by
    have : y.val = g.nodes.val.length + x.val := edge
    omega)
  rw [this]
  exact beside

end RustM4.Configured.SourceScheduledResolution
