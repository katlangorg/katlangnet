import Proofs.M4.Bodies
import Proofs.M4.ListedMembers
import Proofs.M4.ShellRecords
import Proofs.M4.SlotCount
import Relations.M4.Reservation

/-! Find the body of every property that a document adds to the member
table. Direct properties and ordinary clauses use a raw body that no
assignment holds. An assignment declares its own body first, under the
scope that contains it. Families and projections get a slot allocated
after all translated scopes. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Lowering ParserRoom RustM2

namespace SourceMemberOrigins

/-- In the assignment case one raw scope gives both the body and the
owner. Knowing only that some scope holds the body would lose the writer. -/
private def Origin (r : lower.Region) (tree : raw.Tree) (p : graph.Property) : Prop :=
  (∃ x : raw.Body, Shells.Free tree x.val ∧ Edge r.bodies x p.body) ∨
  (∃ (x y : raw.Body) (s : raw.Scope),
    tree.bodies.val[y.val]? = some s ∧ x.val ∈ Shells.held s ∧
    Edge r.bodies x p.body ∧ Edge r.bodies y p.owner) ∨
  r.bodies.val + tree.bodies.val.length ≤ p.body.val

/-- The body table already covers the translated scopes. Every slot
allocated later is therefore past them. -/
private def Tracks (r : lower.Region) (tree : raw.Tree) (cut : Nat) (g : graph.Graph) : Prop :=
  r.bodies.val + tree.bodies.val.length ≤ g.bodies.val.length ∧
  ∀ (m : graph.Member) p, cut ≤ m.val → g.members.val[m.val]? = some p → Origin r tree p

variable {r : lower.Region} {tree : raw.Tree} {cut : Nat} {g h : graph.Graph}
  {i owner : graph.Instance} {text : Slice U16}

private theorem Tracks.names (ok : Tracks r tree cut g) (names : graph.Names) :
    Tracks r tree cut {g with names} := ok

private theorem Tracks.slot {k} (ok : Tracks r tree cut g)
    (call : graph.Graph.slot g k = .ok (i,h)) :
    Tracks r tree cut h ∧ r.bodies.val + tree.bodies.val.length ≤ i.val := by
  obtain ⟨key,size⟩ := SlotCount.slot call
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨⟨by rw [size]; exact Nat.le_succ_of_le ok.1,ok.2⟩,by rw [key]; exact ok.1⟩

private theorem Tracks.edit {a b back} (ok : Tracks r tree cut g)
    (call : graph.Graph.edit g i = .ok (a,back)) : Tracks r tree cut (back b) := by
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  exact ⟨by rw [put_length]; exact ok.1,ok.2⟩

private theorem Tracks.declare {p m} (ok : Tracks r tree cut g)
    (call : graph.Graph.declare g p = .ok (m,h)) (source : Origin r tree p) :
    Tracks r tree cut h := by
  unfold graph.Graph.declare at call
  obtain ⟨table,add,call⟩ := returned call
  obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have added : Tracks r tree cut {g with members := table} := by
    refine ⟨ok.1,?_⟩
    intro j q fresh get
    change table.val[j.val]? = some q at get
    rw [Host.pushedAny add] at get
    by_cases old : j.val < g.members.val.length
    · rw [List.getElem?_append_left old] at get
      exact ok.2 j q fresh get
    rw [List.getElem?_append_right (Nat.le_of_not_gt old)] at get
    obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? get)
    exact source
  exact added.edit edit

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

private theorem Tracks.unpack {id ps} (ok : Tracks r tree cut g)
    (call : lower.Region.unpack r ps text g = .ok (id,h)) : Tracks r tree cut h := by
  simp only [lower.Region.unpack,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
  obtain ⟨⟨_,_⟩,collect,call⟩ := returned call
  obtain ⟨⟨_,_⟩,contents,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact ((ok.captures (rest_start _) collect).signature contents).signature call

/-- Each target allocates a helper and then a projection. Only the
projection becomes a member, and its slot is past the translated scopes. -/
private theorem Tracks.projections {src id} {it : Cursor raw.Pattern} {xs}
    (ok : Tracks r tree cut g) (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max)
    (call : lower.Region.assignment_loop it r owner src text g id = .ok h) :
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
    obtain ⟨⟨_,_⟩,output,call⟩ := returned call
    obtain ⟨⟨_,_⟩,bindAt,call⟩ := returned call
    obtain ⟨⟨_,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨_,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,arg,call⟩ := returned call
    obtain ⟨⟨_,_⟩,args,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    obtain ⟨⟨_,_⟩,wrapAt,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
    have first := (((ok.names names).slot helper).1.expression value).single output
    obtain ⟨second,fresh⟩ := (first.edit bindAt).slot projection
    have built := (((second.expression callee).expression arg).single args).expression invoke
    have done := ((built.single rows).edit wrapAt).declare publish (.inr (.inr fresh))
    rw [List.length_cons] at bound
    exact ih (it := j) done more (by omega) call

private theorem Tracks.assignment {src} {ps : Slice raw.Pattern} (ok : Tracks r tree cut g)
    (call : lower.Region.assignment r owner src ps text g = .ok h) : Tracks r tree cut h := by
  simp only [lower.Region.assignment,core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
  obtain ⟨⟨_,_⟩,unpack,call⟩ := returned call
  exact (ok.unpack unpack).projections (it := ⟨⟨ps,0⟩,0#usize⟩) (xs := ps.val)
    (rest_start _) (by simp) call

private theorem Tracks.branches {it : Iter raw.Clause} {xs} (ok : Tracks r tree cut g)
    (rest : Rest it xs) (call : lower.Region.family_loop it r g i = .ok h) :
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
    obtain ⟨⟨_,_⟩,branch,call⟩ := returned call
    obtain ⟨⟨_,_⟩,group,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact ih ((ok.edit branch).edit group) more call

/-- The address range has room for all translated scopes. Translating an
index inside the raw table therefore never saturates. -/
private theorem placed {x : raw.Body} (space : r.bodies.val + tree.bodies.val.length ≤ Usize.max)
    (inside : x.val < tree.bodies.val.length) (call : lower.Region.body r x = .ok i) :
    Edge r.bodies x i := by
  obtain ⟨_,again,edge⟩ := body_at r x (by unfold Room; omega)
  cases Result.ok_injective (again.symm.trans call)
  exact edge

/-- An ordinary group publishes the body of its first clause. A
conditional group publishes the family slot allocated for it. -/
private theorem Tracks.family {cs} (ok : Tracks r tree cut g)
    (space : r.bodies.val + tree.bodies.val.length ≤ Usize.max)
    (arms : ∀ c ∈ cs.branches.val, Shells.Free tree c.body.val)
    (call : lower.Region.family r owner cs text g = .ok h) : Tracks r tree cut h := by
  unfold lower.Region.family at call
  obtain ⟨o,read,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    have front : cs.branches.val[(0#usize).val]? = some head := by
      simpa only [fetch,deref_val,Result.ok.injEq] using read
    have free := arms head (List.mem_of_getElem? front)
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,body,call⟩ := returned call
      obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
      cases Result.ok_injective call
      exact ((ok.edit edit).names names).declare publish
        (.inl ⟨_,free,placed space free.1 body⟩)
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨_,branches,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,publish,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨start,fresh⟩ := ok.slot slot
    exact ((start.branches (rest_start _) branches).names names).declare publish
      (.inr (.inr fresh))

/-- The owner and the declarations come from the same raw scope. -/
private theorem Tracks.members {it : Iter raw.Declaration} {ds} {y : raw.Body} {s : raw.Scope}
    (ok : Tracks r tree cut g) (links : Shells.Links tree)
    (space : r.bodies.val + tree.bodies.val.length ≤ Usize.max)
    (scope : tree.bodies.val[y.val]? = some s) (under : Edge r.bodies y owner)
    (inside : ∀ d ∈ ds, d ∈ s.declarations.val) (rest : Rest it ds)
    (call : lower.Region.members_loop it r owner text tree g = .ok h) : Tracks r tree cut h := by
  have seen := List.mem_of_getElem? scope
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons d ds ih =>
    obtain ⟨_,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    obtain ⟨mem,later⟩ := List.forall_mem_cons.mp inside
    cases d with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,body,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      have free := links.props s seen _ mem _ _ _ _ rfl
      exact ih ((ok.names names).declare store (.inl ⟨_,free,placed space free.1 body⟩))
        later more call
    | Assignment serial row targets body =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,slot,call⟩ := returned call
      obtain ⟨⟨_,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      have held : body.val ∈ Shells.held s :=
        List.mem_flatMap.mpr ⟨_,mem,List.mem_singleton_self _⟩
      have edge := placed space (links.assign seen mem).2 slot
      have holder := ((ok.names names).edit edit).declare store
        (.inr (.inl ⟨body,y,s,scope,held,edge,under⟩))
      exact ih (holder.assignment enter) later more call
    | Clauses id =>
      obtain ⟨o,read,call⟩ := returned call
      cases o with
      | none => simp at call
      | some cs =>
        obtain ⟨_,group,call⟩ := returned call
        have lookup : tree.groups.val[id.val]? = some cs := by
          simpa only [fetch,deref_val,Result.ok.injEq] using read
        have arms := links.arms cs (List.mem_of_getElem? lookup)
        exact ih (ok.family space arms group) later more call

/-- The enumeration index selects the scope that the loop reads, so the
translated owner is the owner of these declarations. -/
private theorem Tracks.owners {it : Cursor raw.Scope} {ss} (ok : Tracks r tree cut g)
    (links : Shells.Links tree) (space : r.bodies.val + tree.bodies.val.length ≤ Usize.max)
    (rest : Rest it.iter ss) (aligned : tree.bodies.val.drop it.count.val = ss)
    (call : declareAt r text tree it g = .ok h) : Tracks r tree cut h := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    exact ok
  | cons s ss ih =>
    have scope : tree.bodies.val[it.count.val]? = some s := by
      simpa [List.getElem?_drop] using congrArg (fun xs => xs[(0:Nat)]?) aligned
    have inside := (List.getElem?_eq_some_iff.mp scope).choose
    have size := congrArg List.length aligned
    have room := tree.bodies.property
    rw [List.length_drop] at size
    obtain ⟨j,read,tail,inc⟩ := RustM4.advance (it := it) rest (by omega)
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨_,slot,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    have under := placed (r := r) space inside slot
    have done := ok.members links space scope under (fun _ mem => mem)
      (iterates s.declarations) step
    exact ih (it := j) done tail (by rw [inc,← List.drop_drop,aligned]; rfl) call

end SourceMemberOrigins

open SourceMemberOrigins

/-- Every member that a document adds gets its body from its own
declaration. That body is a free raw body, the body of an assignment in
the declaring scope, or a slot allocated after the translated scopes.
Earlier tables, pending bodies and repeated names or targets need no
condition. -/
theorem source_member_origins {g h : graph.Graph} {unit : graph.Unit} {t : Slice U16}
    {d : raw.Document} {cap : Usize} {profile : reader.Profile}
    (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h)) :
    ∀ m : graph.Member, ∀ p, g.members.val.length ≤ m.val →
      h.members.val[m.val]? = some p →
        (∃ x : raw.Body, Shells.Free d.tree x.val ∧ Edge (baseOf unit g).bodies x p.body) ∨
        (∃ (x y : raw.Body) (s : raw.Scope),
          d.tree.bodies.val[y.val]? = some s ∧ x.val ∈ Shells.held s ∧
          Edge (baseOf unit g).bodies x p.body ∧ Edge (baseOf unit g).bodies y p.owner) ∨
        g.bodies.val.length + d.tree.bodies.val.length ≤ p.body.val := by
  obtain ⟨u,_,_,_,_,_,size,_,same,_,_,_,_,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have start : Tracks (baseOf unit g) d.tree g.members.val.length u := by
    refine ⟨size.ge,?_⟩
    intro m p fresh get
    rw [same,List.getElem?_eq_none fresh] at get
    contradiction
  exact (start.owners (Shells.links read).1 fit.slots.addresses (iterates _) rfl pass).2

end RustM4.SourceAdmission
