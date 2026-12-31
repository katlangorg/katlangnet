import Proofs.M4.ListedMembers

/-! Acquiring the imports of a selected clause never shortens the
expression table. A new module only appends expressions. A splice may
overwrite the expression of its request, so an earlier entry can change
and the old table need not be a prefix of the new one. Each step is read
from its own return. A refusal and a cancellation are ordinary returns,
and neither a budget nor termination is assumed. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source

namespace SourceRequiredGrowth

open Access.Root modules.acquire

variable {g h : graph.Graph}

/-- The table of expressions is at least as long as before. -/
private abbrev Grows (g h : graph.Graph) : Prop :=
  g.nodes.val.length ≤ h.nodes.val.length

/-! Steps on the graph alone. Only a new expression lengthens the table. -/

private theorem edited {i a back} (call : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) : Grows g (back x) := by
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  exact le_rfl

private theorem slot {kind i} (call : graph.Graph.slot g kind = .ok (i,h)) : Grows g h := by
  unfold graph.Graph.slot at call
  obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  unfold graph.Graph.fresh at fresh
  obtain ⟨_,_,fresh⟩ := returned fresh
  cases Result.ok_injective fresh
  exact le_rfl

private theorem declared {p m} (call : graph.Graph.declare g p = .ok (m,h)) : Grows g h := by
  unfold graph.Graph.declare at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,owner,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact edited owner _

private theorem signature {items p} (call : graph.Graph.signature g items = .ok (p,h)) :
    Grows g h := by
  unfold graph.Graph.signature at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact le_rfl

private theorem single {n rows} (call : graph.Graph.single g n = .ok (rows,h)) : Grows g h := by
  unfold graph.Graph.single at call
  obtain ⟨_,_,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact le_rfl

private theorem expression {term site n}
    (call : graph.Graph.expression g term site = .ok (n,h)) : Grows g h := by
  unfold graph.Graph.expression at call
  obtain ⟨_,added,call⟩ := returned call
  cases Result.ok_injective call
  simp [Grows,Host.pushedAny added]

/-! Appending a document. The first pass pushes one expression for each
parsed one. Only the targets of an assignment add more. -/

private theorem terms {text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4} :
    ∀ it names nodes, Returns (fun out => nodes.val.length ≤ out.2.val.length)
      (lower.append_loop0 it text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 names nodes
        u i i1 i2 i3 i4) := by
  apply lower.append_loop0.fixpoint_induct text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4
    (motive := fun loop => ∀ it names nodes,
      Returns (fun out => nodes.val.length ≤ out.2.val.length) (loop it names nodes))
  · frame_admissible
  intro loop ih it names nodes out call
  dsimp only at call
  obtain ⟨⟨next,_⟩,_,call⟩ := returned call
  cases next with
  | none => cases Result.ok_injective call; exact le_rfl
  | some =>
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,added,call⟩ := returned call
    have rest := ih _ _ _ _ call
    rw [Host.pushedAny added,List.length_append] at rest
    exact (Nat.le_add_right _ _).trans rest

private theorem bundles {u i i1 i2 i3 i4} :
    ∀ it g, Returns (Grows g) (lower.append_loop1 it g u i i1 i2 i3 i4) := by
  apply lower.append_loop1.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ it g, Returns (Grows g) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨next,_⟩,_,call⟩ := returned call
  cases next with
  | none => cases Result.ok_injective call; exact le_rfl
  | some =>
    obtain ⟨_,add,call⟩ := returned call
    unfold lower.Region.bundle at add
    obtain ⟨_,_,add⟩ := returned add
    obtain ⟨_,_,add⟩ := returned add
    obtain ⟨_,_,add⟩ := returned add
    cases Result.ok_injective add
    exact (ih _ _ _ call :)

private theorem links {u i i1 i2 i3 i4} :
    ∀ it g, Returns (Grows g) (lower.append_loop2 it g u i i1 i2 i3 i4) := by
  apply lower.append_loop2.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ it g, Returns (Grows g) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨next,_⟩,_,call⟩ := returned call
  cases next with
  | none => cases Result.ok_injective call; exact le_rfl
  | some =>
    obtain ⟨_,add,call⟩ := returned call
    unfold lower.Region.links at add
    obtain ⟨_,_,add⟩ := returned add
    obtain ⟨_,_,add⟩ := returned add
    obtain ⟨_,_,add⟩ := returned add
    cases Result.ok_injective add
    exact (ih _ _ _ call :)

private theorem items {r text doc} :
    ∀ it g ps, Returns (fun out => Grows g out.1)
      (lower.Region.pattern_list_loop it r text doc g ps) := by
  apply lower.Region.pattern_list_loop.fixpoint_induct r text doc
    (motive := fun loop => ∀ it g ps, Returns (fun out => Grows g out.1) (loop it g ps))
  · frame_admissible
  intro loop ih it g ps out call
  dsimp only at call
  obtain ⟨⟨next,_⟩,_,call⟩ := returned call
  cases next with
  | none => cases Result.ok_injective call; exact le_rfl
  | some =>
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact (ih _ _ _ _ call :)

private theorem patterns {text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4} :
    ∀ it g, Returns (Grows g) (lower.append_loop3 it text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 g
      u i i1 i2 i3 i4) := by
  apply lower.append_loop3.fixpoint_induct text v v1 v2 v3 v4 v5 v6 v7 o n o1 o2 u i i1 i2 i3 i4
    (motive := fun loop => ∀ it g, Returns (Grows g) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨next,_⟩,_,call⟩ := returned call
  cases next with
  | none => cases Result.ok_injective call; exact le_rfl
  | some =>
    obtain ⟨_,add,call⟩ := returned call
    unfold lower.Region.pattern_list at add
    obtain ⟨_,_,add⟩ := returned add
    obtain ⟨⟨_,_⟩,built,add⟩ := returned add
    obtain ⟨⟨_,_⟩,stored,add⟩ := returned add
    cases Result.ok_injective add
    exact (items _ _ _ _ built).trans ((signature stored).trans (ih _ _ _ call))

private theorem scopes {u i i1 i2 i3 i4} :
    ∀ it g, Returns (Grows g) (lower.append_loop4 it g u i i1 i2 i3 i4) := by
  apply lower.append_loop4.fixpoint_induct u i i1 i2 i3 i4
    (motive := fun loop => ∀ it g, Returns (Grows g) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨next,_⟩,_,call⟩ := returned call
  cases next with
  | none => cases Result.ok_injective call; exact le_rfl
  | some =>
    obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
    obtain ⟨⟨_,_⟩,body,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact (slot fresh).trans ((edited body _).trans (ih _ _ _ call))

private theorem captures {r text} :
    ∀ it g ps, Returns (fun out => Grows g out.1) (lower.Region.unpack_loop it r text g ps) := by
  apply lower.Region.unpack_loop.fixpoint_induct r text
    (motive := fun loop => ∀ it g ps, Returns (fun out => Grows g out.1) (loop it g ps))
  · frame_admissible
  intro loop ih it g ps out call
  dsimp only at call
  obtain ⟨⟨next,_⟩,_,call⟩ := returned call
  cases next with
  | none => cases Result.ok_injective call; exact le_rfl
  | some p =>
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact (ih _ _ _ _ call :)

private theorem unpacked {r xs text p}
    (call : lower.Region.unpack r xs text g = .ok (p,h)) : Grows g h := by
  unfold lower.Region.unpack at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,inner,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact (captures _ _ _ _ read).trans ((signature inner).trans (signature call))

/-- Each target adds four expressions, one for its helper and three for
its projection. The bodies and bundles between them are stored elsewhere. -/
private theorem targets {r owner src text p} :
    ∀ it g, Returns (Grows g) (lower.Region.assignment_loop it r owner src text g p) := by
  apply lower.Region.assignment_loop.fixpoint_induct r owner src text p
    (motive := fun loop => ∀ it g, Returns (Grows g) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨next,_⟩,_,call⟩ := returned call
  cases next with
  | none => cases Result.ok_injective call; exact le_rfl
  | some pair =>
    obtain ⟨_,target⟩ := pair
    cases target <;> try solve | simp at call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,helper,call⟩ := returned call
    obtain ⟨⟨_,_⟩,value,call⟩ := returned call
    obtain ⟨⟨_,_⟩,output,call⟩ := returned call
    obtain ⟨⟨_,_⟩,binding,call⟩ := returned call
    obtain ⟨⟨_,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨_,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,argument,call⟩ := returned call
    obtain ⟨⟨_,_⟩,supply,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨_,_⟩,rows,call⟩ := returned call
    obtain ⟨⟨_,_⟩,wrapper,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    have reading := (expression value).trans (single output)
    have operands := (expression callee).trans ((expression argument).trans (single supply))
    have invoking := operands.trans ((expression invoke).trans (single rows))
    exact (slot helper).trans (reading.trans ((edited binding _).trans ((slot projection).trans
      (invoking.trans ((edited wrapper _).trans ((declared stored).trans (ih _ _ _ call)))))))

private theorem assigned {r owner src xs text}
    (call : lower.Region.assignment r owner src xs text g = .ok h) : Grows g h := by
  unfold lower.Region.assignment at call
  obtain ⟨⟨_,_⟩,setup,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact (unpacked setup).trans (targets _ _ _ call)

private theorem arms {r i} :
    ∀ it g, Returns (Grows g) (lower.Region.family_loop it r g i) := by
  apply lower.Region.family_loop.fixpoint_induct r i
    (motive := fun loop => ∀ it g, Returns (Grows g) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨next,_⟩,_,call⟩ := returned call
  cases next with
  | none => cases Result.ok_injective call; exact le_rfl
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,branch,call⟩ := returned call
    obtain ⟨⟨_,_⟩,group,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact (edited branch _).trans ((edited group _).trans (ih _ _ _ call))

private theorem family {r owner cs text}
    (call : lower.Region.family r owner cs text g = .ok h) : Grows g h := by
  unfold lower.Region.family at call
  obtain ⟨head,_,call⟩ := returned call
  cases head with
  | none => simp at call
  | some =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,body,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      exact (edited body _).trans (declared stored :)
    · obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,added,call⟩ := returned call
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      exact (slot fresh).trans ((arms _ _ _ added).trans (declared stored :))

private theorem members {r owner text tree} :
    ∀ it g, Returns (Grows g) (lower.Region.members_loop it r owner text tree g) := by
  apply lower.Region.members_loop.fixpoint_induct r owner text tree
    (motive := fun loop => ∀ it g, Returns (Grows g) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨next,_⟩,_,call⟩ := returned call
  cases next with
  | none => cases Result.ok_injective call; exact le_rfl
  | some d =>
    cases d with
    | Property =>
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      exact (declared stored).trans (ih _ _ _ call)
    | Assignment =>
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,holder,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,added,call⟩ := returned call
      exact (edited holder _).trans ((declared stored).trans
        ((assigned added).trans (ih _ _ _ call)))
    | Clauses =>
      obtain ⟨group,_,call⟩ := returned call
      cases group with
      | none => simp at call
      | some =>
        obtain ⟨_,added,call⟩ := returned call
        exact (family added).trans (ih _ _ _ call)

private theorem owners {text u i i1 i2 i3 i4 v v1 v2 v3 v4 v5} :
    ∀ it g, Returns (Grows g) (lower.append_loop5 it text g u i i1 i2 i3 i4 v v1 v2 v3 v4 v5) := by
  apply lower.append_loop5.fixpoint_induct text u i i1 i2 i3 i4 v v1 v2 v3 v4 v5
    (motive := fun loop => ∀ it g, Returns (Grows g) (loop it g))
  · frame_admissible
  intro loop ih it g out call
  dsimp only at call
  obtain ⟨⟨next,_⟩,_,call⟩ := returned call
  cases next with
  | none => cases Result.ok_injective call; exact le_rfl
  | some pair =>
    obtain ⟨_,_⟩ := pair
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,scope,call⟩ := returned call
    unfold lower.Region.members at scope
    obtain ⟨_,_,scope⟩ := returned scope
    exact (members _ _ _ scope).trans (ih _ _ _ call)

private theorem appended {unit text d r}
    (call : lower.append unit text d g = .ok (r,h)) : Grows g h := by
  unfold lower.append at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,nodes,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rows,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,chains,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,heads,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,fresh,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,added,call⟩ := returned call
  cases Result.ok_injective call
  have tables := (bundles _ _ _ rows).trans ((links _ _ _ chains).trans (patterns _ _ _ heads))
  exact (terms _ _ _ _ nodes).trans
    (tables.trans ((scopes _ _ _ fresh).trans (owners _ _ _ added)))

/-! Steps of the loader. Most of them return the graph that they were
given, or change only a body, a member or the names. -/

variable {l k : Loader} {notes out : reports.Reports}

private theorem registered : ∀ it g targets active cached,
    Returns (fun out => Grows g out.1) (Loader.new_loop0 it g targets active cached) := by
  apply Loader.new_loop0.fixpoint_induct
    (motive := fun loop => ∀ it g targets active cached,
      Returns (fun out => Grows g out.1) (loop it g targets active cached))
  · frame_admissible
  intro loop ih it g targets active cached out call
  dsimp only at call
  obtain ⟨⟨next,_⟩,_,call⟩ := returned call
  cases next with
  | none => cases Result.ok_injective call; exact le_rfl
  | some pair =>
    obtain ⟨_,_⟩ := pair
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact (ih _ _ _ _ _ _ call :)

private theorem created {settings table}
    (call : Loader.new g settings table = .ok (l,h)) : Grows g h := by
  unfold Loader.new at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_⟩,urls,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact registered _ _ _ _ _ _ urls

private theorem deferred {clause load c}
    (call : Loader.defer l g clause load c = .ok (k,h)) : Grows g h := by
  unfold Loader.defer at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact le_rfl
  obtain ⟨⟨_,_⟩,body,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact edited body _

/-- A pending clause is marked before the form of its request is read. -/
private theorem spelled {load c word}
    (call : Loader.spelling l g notes load c = .ok (word,k,h,out)) : Grows g h := by
  unfold Loader.spelling at call
  obtain ⟨⟨_,arena,_⟩,mark,call⟩ := returned call
  have step : Grows g arena := by
    cases place : load.branch <;> rw [place] at mark
    · cases Result.ok_injective mark
      exact le_rfl
    obtain ⟨⟨_,_⟩,wait,mark⟩ := returned mark
    cases Result.ok_injective mark
    exact deferred wait
  dsimp only at call
  cases form : load.form <;> rw [form] at call
  case Static =>
    cases Result.ok_injective call
    exact step
  case Recovered =>
    simp only [uncurry_apply_pair] at call
    split at call <;> cases Result.ok_injective call <;> exact step
  all_goals
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call <;> cases Result.ok_injective call <;> exact step

/-- A write through a borrowed slot keeps the length of its vector. -/
private theorem written {α : Type} {v : alloc.vec.Vec α} {i : Usize} {o back}
    (call : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) v.slice i =
      .ok (o,back)) (x : Option α) : (back x).val.length = v.val.length := by
  cases Result.ok_injective ((RustM3.update v i).symm.trans call)
  simp [Slice.set_opt,alloc.vec.Vec.val]

/-- A splice points its request at the module. The request is held by a
member or by an expression, whose entry is then replaced in place. -/
private theorem spliced {r unit cached}
    (call : cache.Loader.splice l g r unit cached = .ok (k,h)) : Grows g h := by
  unfold cache.Loader.splice at call
  obtain ⟨source,_,call⟩ := returned call
  cases source with
  | none => simp at call
  | some s =>
    dsimp only at call
    cases root : s.root <;> rw [root] at call
    · simp at call
    obtain ⟨⟨nodes,_,_⟩,change,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    change g.nodes.val.length ≤ nodes.val.length
    cases holder : r.literal.holder <;> rw [holder] at change
    · obtain ⟨⟨_,_⟩,table,change⟩ := returned change
      cases Result.ok_injective table
      obtain ⟨⟨o,_⟩,entry,change⟩ := returned change
      obtain ⟨_,store,change⟩ := returned change
      cases Result.ok_injective change
      cases o <;> cases Result.ok_injective store <;> exact (written entry _).ge
    · obtain ⟨⟨_,_⟩,_,change⟩ := returned change
      obtain ⟨⟨_,_⟩,_,change⟩ := returned change
      obtain ⟨_,_,change⟩ := returned change
      cases Result.ok_injective change
      exact le_rfl

private theorem reused {r unit}
    (call : cache.Loader.hit l g notes r unit = .ok (k,h,out)) : Grows g h := by
  unfold cache.Loader.hit at call
  obtain ⟨source,_,call⟩ := returned call
  cases source with
  | none => simp at call
  | some =>
    obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    · obtain ⟨⟨_,_⟩,change,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact spliced change
    · cases Result.ok_injective call
      exact le_rfl

private theorem completed {r unit prior}
    (call : cache.Loader.finish l g notes r unit prior = .ok (k,h)) : Grows g h := by
  unfold cache.Loader.finish at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,change,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact spliced change
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact spliced change

/-- A module of an allowed height is appended and its root is stamped.
A module that is too high is refused before the graph is touched. -/
private theorem entered {r unit room}
    (call : Loader.parsed l g notes r unit room = .ok (k,h,out)) : Grows g h := by
  unfold Loader.parsed at call
  obtain ⟨source,_,call⟩ := returned call
  cases source with
  | none => simp at call
  | some s =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases height : s.tree.height <;> rw [height] at call <;> dsimp only at call
    on_goal 2 =>
      split at call
      · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        cases Result.ok_injective call
        exact le_rfl
    all_goals
      obtain ⟨⟨_,_⟩,add,call⟩ := returned call
      obtain ⟨root,_,call⟩ := returned call
      cases root with
      | none => simp at call
      | some =>
        obtain ⟨⟨_,_⟩,body,call⟩ := returned call
        obtain ⟨⟨entry,_⟩,_,call⟩ := returned call
        obtain ⟨⟨_,arena⟩,stamp,call⟩ := returned call
        have step : Grows g arena := by
          cases entry <;> cases Result.ok_injective stamp <;>
            exact (appended add).trans (edited body _)
        obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        cases Result.ok_injective call
        exact step

private theorem accepted {r room text}
    (call : Loader.accept l g notes r room text = .ok (k,h,out)) : Grows g h := by
  unfold Loader.accept at call
  dsimp only at call
  split at call
  · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact le_rfl
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      cases Result.ok_injective call
      exact le_rfl
    · exact entered call
  · cases Result.ok_injective call
    exact le_rfl

/-- A failed answer interns its text. A cancelled one leaves the graph alone. -/
private theorem fetched {table r}
    (call : Loader.fetch l g notes table r = .ok (k,h,out)) : Grows g h := by
  unfold Loader.fetch at call
  split at call
  · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact le_rfl
  dsimp only at call
  split at call
  · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact le_rfl
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨room,_,call⟩ := returned call
  cases room with
  | none =>
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact le_rfl
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨resource,_,call⟩ := returned call
    cases resource with
    | none => simp at call
    | some x =>
      dsimp only at call
      cases reply : x.response <;> rw [reply] at call
      case Source => exact accepted call
      case Failed =>
        obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        cases Result.ok_injective call
        exact le_rfl
      case Cancelled =>
        cases Result.ok_injective call
        exact le_rfl

private theorem visited {table c load}
    (call : Loader.visit l g notes table c load = .ok (k,h,out)) : Grows g h := by
  unfold Loader.visit at call
  obtain ⟨⟨word,_,_,_⟩,read,call⟩ := returned call
  have start := spelled read
  cases word with
  | none => cases Result.ok_injective call; exact start
  | some =>
    dsimp only at call
    split at call
    · cases Result.ok_injective call
      exact start
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨target,_,call⟩ := returned call
    cases target with
    | none =>
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      cases Result.ok_injective call
      exact start
    | some =>
      obtain ⟨_,_,call⟩ := returned call
      split at call
      · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        cases Result.ok_injective call
        exact start
      obtain ⟨known,_,call⟩ := returned call
      rcases known with _ | _ | _
      iterate 2
        dsimp only at call
        split at call
        · cases Result.ok_injective call
          exact start
        · exact start.trans (fetched call)
      dsimp only at call
      split at call
      · obtain ⟨_,_,call⟩ := returned call
        split at call
        · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
          cases Result.ok_injective call
          exact start
        · exact start.trans (reused call)
      · exact start.trans (reused call)

private theorem stepped {table task}
    (call : Loader.step l g notes table task = .ok (k,h,out)) : Grows g h := by
  unfold Loader.step at call
  cases task with
  | Visit => exact visited call
  | Complete =>
    obtain ⟨⟨_,_⟩,done,call⟩ := returned call
    cases Result.ok_injective call
    exact completed done

/-- The loop returns when no work is left, or with one task taken off
if the run was cancelled. Both exits return the graph as it stands. -/
private theorem drained {table} : ∀ l g notes,
    Returns (fun out => Grows g out.2.2.2.2.2.2.2.2.2.2.1)
      (Loader.execute_loop l g notes table) := by
  apply Loader.execute_loop.fixpoint_induct table
    (motive := fun loop => ∀ l g notes,
      Returns (fun out => Grows g out.2.2.2.2.2.2.2.2.2.2.1) (loop l g notes))
  · frame_admissible
  intro loop ih l g notes out call
  dsimp only at call
  obtain ⟨⟨task,_⟩,_,call⟩ := returned call
  cases task with
  | none => cases Result.ok_injective call; exact le_rfl
  | some =>
    split at call
    · cases Result.ok_injective call
      exact le_rfl
    obtain ⟨⟨_,_,_⟩,step,call⟩ := returned call
    exact (stepped step).trans (ih _ _ _ _ call)

private theorem executed {table}
    (call : Loader.execute l g notes table = .ok (k,h,out)) : Grows g h := by
  unfold Loader.execute at call
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  exact drained _ _ _ _ run

end SourceRequiredGrowth

open SourceRequiredGrowth in
/-- Acquiring the imports of a selected clause never makes the table of
expressions shorter. This holds for every return, whether the requests
succeed, are refused or are cancelled. An expression that was already
stored can still be replaced, so only the length is claimed. -/
theorem source_required_growth {g h : graph.Graph} {settings : modules.acquire.Settings}
    {table : Inputs} {before after : Modules} {item : PendingBody} {notes out : reports.Reports}
    (call : modules.acquire.require g settings table before item notes = .ok (after,h,out)) :
    g.nodes.val.length ≤ h.nodes.val.length := by
  unfold modules.acquire.require at call
  obtain ⟨⟨_,_⟩,start,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,body,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  exact (created start).trans ((edited body _).trans (executed run))

end RustM4.Clauses
