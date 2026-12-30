import Proofs.M4.AbsentUnpack

/-! Lowering appends the document's raw nodes before it visits the
declarations. In the pinned Aeneas vector model each later projection
call points to a block stored by the same assignment target. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

namespace SourceWrittenCall

open Access.Root Configured.Absent

/-- Only calls in the new interval have a callee obligation. Earlier
entries, including the helper blocks of earlier targets, stay in place. -/
private def Writes (g h : graph.Graph) : Prop :=
  Lowering.Keeps g.nodes.val h.nodes.val ∧
  ∀ (i : Nat) (f : graph.Node) args a b, g.nodes.val.length ≤ i →
    h.nodes.val[i]? = some ⟨.Call f args,a,b⟩ →
    ∃ helper, h.nodes.val[f.val]? = some ⟨.Block helper,none,none⟩

variable {g h v : graph.Graph}

private theorem earlier {xs ys : List graph.Expression} {i : Nat} {x}
    (keep : Lowering.Keeps xs ys) (inside : i < xs.length) (seen : ys[i]? = some x) :
    xs[i]? = some x := by
  have get := List.getElem?_eq_getElem inside
  exact get.trans ((keep _ _ get).symm.trans seen)

private theorem Writes.trans (first : Writes g h) (next : Writes h v) : Writes g v := by
  refine ⟨first.1.trans next.1,?_⟩
  intro i f args a b low call
  by_cases inside : i < h.nodes.val.length
  · obtain ⟨helper,stored⟩ := first.2 i f args a b low (earlier next.1 inside call)
    exact ⟨helper,next.1 _ _ stored⟩
  exact next.2 i f args a b (Nat.le_of_not_gt inside) call

private theorem Writes.same (eq : h.nodes = g.nodes) : Writes g h := by
  unfold Writes
  rw [eq]
  refine ⟨.refl _,?_⟩
  intro i f args a b low call
  rw [List.getElem?_eq_none low] at call
  contradiction

private theorem Writes.names (step : Writes g h) (names : graph.Names) :
    Writes g {h with names} := step

private theorem Writes.zero {k} (step : Routed g h 0 k) : Writes g h := by
  refine ⟨step.adds.preserved,?_⟩
  intro i f args a b low call
  have high := (List.getElem?_eq_some_iff.mp call).choose
  have bound := step.fits
  have bodies := step.adds.bodies
  unfold size at bound
  omega

private theorem Writes.slot {k i} (add : graph.Graph.slot g k = .ok (i,h)) : Writes g h := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at add
  obtain ⟨_,_,add⟩ := returned add
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective add)
  exact .same rfl

private theorem Writes.edit {i a back} (edit : graph.Graph.edit g i = .ok (a,back))
    (x : graph.Algorithm) : Writes g (back x) := by
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  exact .same rfl

private theorem Writes.single {n rows} (put : graph.Graph.single g n = .ok (rows,h)) :
    Writes g h :=
  .same (Growth.single put).2.2.2

private theorem Writes.declare {p m} (add : graph.Graph.declare g p = .ok (m,h)) :
    Writes g h :=
  .zero (Growth.declared add)

/-- A successful push identifies the new node at its returned index.
For a call, the callee must already be a block before the push. -/
private theorem expression {n t} (push : graph.Graph.expression g t none = .ok (n,h))
    (target : ∀ f args, t = .Call f args →
      ∃ helper, g.nodes.val[f.val]? = some ⟨.Block helper,none,none⟩) :
    Writes g h ∧ h.nodes.val[n.val]? = some ⟨t,none,none⟩ := by
  unfold graph.Graph.expression at push
  obtain ⟨nodes,add,push⟩ := returned push
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective push)
  have update := Host.pushedAny add
  have keep := Lowering.Keeps.append _ update
  refine ⟨⟨keep,?_⟩,by simp [update]⟩
  intro i f args a b low call
  change nodes.val[i]? = _ at call
  rw [update,List.getElem?_append_right low] at call
  have same := List.mem_singleton.mp (List.mem_of_getElem? call)
  obtain ⟨helper,stored⟩ := target f args (congrArg graph.Expression.term same.symm)
  exact ⟨helper,keep _ _ stored⟩

private theorem targets {r owner src text sigId} :
    ∀ it g, Returns (Writes g) (lower.Region.assignment_loop it r owner src text g sigId) := by
  apply lower.Region.assignment_loop.fixpoint_induct r owner src text sigId
    (motive := fun loop => ∀ it g, Returns (Writes g) (loop it g))
  · frame_admissible
  intro loop ih it g out run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .same rfl
  | some pair =>
    obtain ⟨index,target⟩ := pair
    cases target <;> try solve | simp at run
    obtain ⟨⟨_,names⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,helper,run⟩ := returned run
    obtain ⟨⟨_,_⟩,value,run⟩ := returned run
    obtain ⟨⟨output,_⟩,bundle,run⟩ := returned run
    obtain ⟨⟨binding,_⟩,editHelper,run⟩ := returned run
    obtain ⟨⟨_,_⟩,projection,run⟩ := returned run
    obtain ⟨⟨_,_⟩,callee,run⟩ := returned run
    obtain ⟨⟨_,_⟩,arg,run⟩ := returned run
    obtain ⟨⟨_,_⟩,args,run⟩ := returned run
    obtain ⟨⟨_,_⟩,invoke,run⟩ := returned run
    obtain ⟨⟨rows,_⟩,result,run⟩ := returned run
    obtain ⟨⟨wrapper,_⟩,editWrapper,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,publish,run⟩ := returned run
    have named : Writes g {g with names} := .same rfl
    have first := (named.trans (.slot helper)).trans (expression value (by simp)).1
    have bound := (first.trans (.single bundle)).trans (.edit editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId index)})
    obtain ⟨block,stored⟩ := expression callee (by simp)
    have inputs := (expression arg (by simp)).1.trans (.single args)
    have call := (expression invoke (by
      intro f xs eq
      cases eq
      exact ⟨_,inputs.1 _ _ stored⟩)).1
    have body := ((bound.trans (.slot projection)).trans block).trans inputs
    have written := ((body.trans call).trans (.single result)).trans (.edit editWrapper
      {wrapper with output := rows, assignment := some (.Projection src.body index)})
    exact (written.trans (.declare publish)).trans (ih _ _ _ run)

private theorem assignment {r owner src xs text}
    (run : lower.Region.assignment r owner src xs text g = .ok h) : Writes g h := by
  unfold lower.Region.assignment at run
  obtain ⟨⟨_,_⟩,setup,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact (Writes.zero (Growth.unpack setup)).trans (targets _ _ _ run)

private theorem branches {r family} :
    ∀ it g, Returns (Writes g) (lower.Region.family_loop it r g family) := by
  apply lower.Region.family_loop.fixpoint_induct r family
    (motive := fun loop => ∀ it g, Returns (Writes g) (loop it g))
  · frame_admissible
  intro loop ih it g out run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .same rfl
  | some branch =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨a,_⟩,arm,run⟩ := returned run
    obtain ⟨⟨b,_⟩,group,run⟩ := returned run
    obtain ⟨arms,_,run⟩ := returned run
    have first := Writes.edit arm {a with kind := .Branch}
    exact (first.trans (.edit group {b with arms})).trans (ih _ _ _ run)

private theorem family {r owner cs text}
    (run : lower.Region.family r owner cs text g = .ok h) : Writes g h := by
  unfold lower.Region.family at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨a,_⟩,edit,run⟩ := returned run
      obtain ⟨parameters,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨arms,_,run⟩ := returned run
      obtain ⟨⟨_,names⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,publish,run⟩ := returned run
      cases Result.ok_injective run
      have put := Writes.edit edit {a with kind := .Written, parameters, arms}
      exact (put.names names).trans (.declare publish)
    obtain ⟨⟨_,_⟩,fresh,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,added,run⟩ := returned run
    obtain ⟨⟨_,names⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,publish,run⟩ := returned run
    cases Result.ok_injective run
    have built := (Writes.slot fresh).trans (branches _ _ _ added)
    exact (built.names names).trans (.declare publish)

private theorem members {r owner text tree} :
    ∀ it g, Returns (Writes g) (lower.Region.members_loop it r owner text tree g) := by
  apply lower.Region.members_loop.fixpoint_induct r owner text tree
    (motive := fun loop => ∀ it g, Returns (Writes g) (loop it g))
  · frame_admissible
  intro loop ih it g out run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .same rfl
  | some d =>
    cases d with
    | Property =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,publish,run⟩ := returned run
      exact (Writes.declare publish).trans (ih _ _ _ run)
    | Assignment serial row targets body =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨a,_⟩,edit,run⟩ := returned run
      obtain ⟨⟨_,_⟩,publish,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,added,run⟩ := returned run
      have held := Writes.edit edit {a with assignment := some (.Holder row)}
      exact (held.trans (.declare publish)).trans ((assignment added).trans (ih _ _ _ run))
    | Clauses =>
      obtain ⟨group,_,run⟩ := returned run
      cases group with
      | none => simp at run
      | some cs =>
        obtain ⟨_,added,run⟩ := returned run
        exact (family added).trans (ih _ _ _ run)

private theorem owners {text u i i1 i2 i3 i4 v v1 v2 v3 v4 v5} :
    ∀ it g, Returns (Writes g) (lower.append_loop5 it text g u i i1 i2 i3 i4 v v1 v2 v3 v4 v5) := by
  apply lower.append_loop5.fixpoint_induct text u i i1 i2 i3 i4 v v1 v2 v3 v4 v5
    (motive := fun loop => ∀ it g, Returns (Writes g) (loop it g))
  · frame_admissible
  intro loop ih it g out run
  dsimp only at run
  obtain ⟨⟨o,_⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact .same rfl
  | some pair =>
    obtain ⟨_,_⟩ := pair
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,visit,run⟩ := returned run
    unfold lower.Region.members at visit
    obtain ⟨_,_,visit⟩ := returned visit
    exact (members _ _ _ visit).trans (ih _ _ _ run)

end SourceWrittenCall

open SourceWrittenCall

/-- A call of a read in this append's node interval belongs to the
raw document, even when both observations are made after further growth. -/
theorem source_written_call {unit : graph.Unit} {t : Slice U16} {d : raw.Document}
    {g h v : graph.Graph} {n f : graph.Node} {args : graph.Rows} {key : graph.Name}
    {a b c e : Option graph.Site}
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (append : lower.append unit t d g = .ok (Lowering.baseOf unit g,h))
    (keep : Lowering.Keeps h.nodes.val v.nodes.val)
    (lo : g.nodes.val.length ≤ n.val) (hi : n.val < h.nodes.val.length)
    (call : v.nodes.val[n.val]? = some ⟨.Call f args,a,b⟩)
    (read : v.nodes.val[f.val]? = some ⟨.Read key,c,e⟩) :
    SourceImage.Address (Lowering.baseOf unit g) d n := by
  obtain ⟨mid,_,_,_,_,_,_,_,_,_,_,_,sizes,run⟩ :=
    Lowering.initial_keep index fit.tables fit.slots
  rw [run] at append
  obtain ⟨_,step,done⟩ := returned append
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  refine ⟨lo,?_⟩
  change n.val < g.nodes.val.length + d.tree.nodes.val.length
  rw [← sizes.nodes]
  by_contra outside
  have stored := earlier keep hi call
  obtain ⟨_,block⟩ := (owners _ _ _ step).2 n.val f args a b (Nat.le_of_not_gt outside) stored
  cases Option.some.inj ((keep _ _ block).symm.trans read)

end RustM4.SourceAdmission
