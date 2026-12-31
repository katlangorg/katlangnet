import Proofs.M4.AbsentChains
import Proofs.M4.ListedMembers
import Proofs.M4.ShellRecords

/-! Where each block in the graph returned by one append gets its body.
An earlier block keeps its address. A written block is translated from a
raw body that is not an assignment holder. The declaration pass adds a
block only as the callee of a projection. It targets the helper slot of
the same assignment target, after every translated scope. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Lowering ParserRoom
open Configured.Absent (Growth Routed)

namespace SourceBlockOrigins

open Access.Root

/-- The base is the graph before the declaration pass. A later copy equal
to an expression in the base has the same target, so membership is enough
and no address of an expression has to be compared. -/
private def Above (base g : graph.Graph) : Prop :=
  base.bodies.val.length ≤ g.bodies.val.length ∧
  ∀ e ∈ g.nodes.val, e ∈ base.nodes.val ∨
    ∀ i, e.term = .Block i → base.bodies.val.length ≤ i.val

variable {base g h : graph.Graph}

private theorem Above.names (ok : Above base g) (names : graph.Names) :
    Above base {g with names} := ok

private theorem Above.edit (ok : Above base g) {i a back}
    (call : graph.Graph.edit g i = .ok (a,back)) (x : graph.Algorithm) :
    Above base (back x) := by
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  exact ⟨by rw [put_length]; exact ok.1,ok.2⟩

private theorem Above.slot (ok : Above base g) {k i}
    (call : graph.Graph.slot g k = .ok (i,h)) :
    Above base h ∧ base.bodies.val.length ≤ i.val := by
  obtain ⟨index,count⟩ := SlotCount.slot call
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ⟨⟨by rw [count]; exact Nat.le_succ_of_le ok.1,ok.2⟩,by rw [index]; exact ok.1⟩

private theorem Above.expression (ok : Above base g) {t n}
    (call : graph.Graph.expression g t none = .ok (n,h))
    (target : ∀ i, t = .Block i → base.bodies.val.length ≤ i.val) : Above base h := by
  unfold graph.Graph.expression at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine ⟨ok.1,?_⟩
  intro e mem
  change e ∈ v.val at mem
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
  rcases mem with prior | rfl
  · exact ok.2 e prior
  exact .inr target

private theorem Above.single (ok : Above base g) {n rows}
    (call : graph.Graph.single g n = .ok (rows,h)) : Above base h := by
  unfold Above
  rw [SlotCount.single call,(Growth.single call).2.2.2]
  exact ok

-- Bodies and expressions share one charge. A step that spends none of
-- it leaves both counts alone, so every read finds the earlier entry.
private theorem Above.zero (ok : Above base g) {k} (step : Routed g h 0 k) :
    Above base h := by
  refine ⟨ok.1.trans step.adds.bodies,?_⟩
  intro e mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  have high := (List.getElem?_eq_some_iff.mp hit).choose
  have bound := step.fits
  have more := step.adds.bodies
  unfold Configured.Absent.size at bound
  have read := List.getElem?_eq_getElem (show i < g.nodes.val.length by omega)
  cases Option.some.inj ((step.adds.preserved _ _ read).symm.trans hit)
  exact ok.2 _ (List.mem_of_getElem? read)

private abbrev Preserves (base g : graph.Graph) (run : Result graph.Graph) :=
  Above base g → Returns (Above base) run

/-- The generated callee is the helper slot allocated by the same
iteration, before its projection slot. -/
private theorem targets {r owner src text sigId} :
    ∀ it g, Preserves base g
      (lower.Region.assignment_loop it r owner src text g sigId) := by
  apply lower.Region.assignment_loop.fixpoint_induct r owner src text sigId
    (motive := fun loop => ∀ it g, Preserves base g (loop it g))
  · frame_admissible
  intro loop ih it g ok out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact ok
  | some pair =>
    obtain ⟨index,target⟩ := pair
    cases target <;> try solve | simp at call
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
    obtain ⟨⟨rows,_⟩,result,call⟩ := returned call
    obtain ⟨⟨wrapper,_⟩,editWrapper,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    obtain ⟨reserved,low⟩ := (ok.names names).slot helper
    have bound := ((reserved.expression value (by simp)).single bundle).edit editHelper
      {binding with parameters := sigId, output, assignment := some (.Helper sigId index)}
    have block := (bound.slot projection).1.expression callee
      (by intro i eq; cases eq; exact low)
    have invoked := ((block.expression arg (by simp)).single args).expression invoke (by simp)
    have done := (invoked.single result).edit editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body index)}
    exact ih _ _ (done.zero (Growth.declared stored)) _ call

private theorem Above.assignment (ok : Above base g) {r owner src xs text}
    (call : lower.Region.assignment r owner src xs text g = .ok h) : Above base h := by
  unfold lower.Region.assignment at call
  obtain ⟨⟨_,_⟩,setup,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact targets _ _ (ok.zero (Growth.unpack setup)) _ call

private theorem branches {r family} :
    ∀ it g, Preserves base g (lower.Region.family_loop it r g family) := by
  apply lower.Region.family_loop.fixpoint_induct r family
    (motive := fun loop => ∀ it g, Preserves base g (loop it g))
  · frame_admissible
  intro loop ih it g ok out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact ok
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨a,_⟩,arm,call⟩ := returned call
    obtain ⟨⟨b,_⟩,group,call⟩ := returned call
    obtain ⟨arms,_,call⟩ := returned call
    exact ih _ _ ((ok.edit arm {a with kind := .Branch}).edit group {b with arms}) _ call

private theorem Above.family (ok : Above base g) {r owner cs text}
    (call : lower.Region.family r owner cs text g = .ok h) : Above base h := by
  unfold lower.Region.family at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some =>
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
      have written := ok.edit edit {a with kind := .Written, parameters, arms}
      exact (written.names names).zero (Growth.declared stored)
    obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,added,call⟩ := returned call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    cases Result.ok_injective call
    have built := branches _ _ (ok.slot slot).1 _ added
    exact (built.names names).zero (Growth.declared stored)

private theorem members {r owner text tree} :
    ∀ it g, Preserves base g (lower.Region.members_loop it r owner text tree g) := by
  apply lower.Region.members_loop.fixpoint_induct r owner text tree
    (motive := fun loop => ∀ it g, Preserves base g (loop it g))
  · frame_admissible
  intro loop ih it g ok out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact ok
  | some d =>
    cases d with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      exact ih _ _ ((ok.names names).zero (Growth.declared stored)) _ call
    | Assignment serial row =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,added,call⟩ := returned call
      have held := (ok.names names).edit edit {a with assignment := some (.Holder row)}
      exact ih _ _ ((held.zero (Growth.declared stored)).assignment added) _ call
    | Clauses =>
      obtain ⟨group,_,call⟩ := returned call
      cases group with
      | none => simp at call
      | some =>
        obtain ⟨_,added,call⟩ := returned call
        exact ih _ _ (ok.family added) _ call

private theorem owners {text u i i1 i2 i3 i4 v v1 v2 v3 v4 v5} :
    ∀ it g, Preserves base g
      (lower.append_loop5 it text g u i i1 i2 i3 i4 v v1 v2 v3 v4 v5) := by
  apply lower.append_loop5.fixpoint_induct text u i i1 i2 i3 i4 v v1 v2 v3 v4 v5
    (motive := fun loop => ∀ it g, Preserves base g (loop it g))
  · frame_admissible
  intro loop ih it g ok out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact ok
  | some pair =>
    obtain ⟨_,_⟩ := pair
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,visit,call⟩ := returned call
    unfold lower.Region.members at visit
    obtain ⟨_,_,visit⟩ := returned visit
    exact ih _ _ (members _ _ ok _ visit) _ call

end SourceBlockOrigins

open SourceBlockOrigins

/-- An expression in the returned graph is old, translated from the
document or generated for a deconstruction. The last bound counts bodies,
not expressions. -/
theorem source_block_origins {g h : graph.Graph} {unit : graph.Unit} {t : Slice U16}
    {d : raw.Document} {cap : Usize} {profile : reader.Profile}
    (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h)) :
    ∀ e ∈ h.nodes.val, ∀ i, e.term = .Block i →
      (∃ old ∈ g.nodes.val, old.term = .Block i) ∨
      (∃ x : raw.Body, Shells.Free d.tree x.val ∧ Edge (baseOf unit g).bodies x i) ∨
      g.bodies.val.length + d.tree.bodies.val.length ≤ i.val := by
  obtain ⟨old,_⟩ := Configured.Absent.appended_arrays index fit.tables call
  obtain ⟨a,_,data,_,_,_,count,_,_,_,_,_,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have kept := (Growth.owners (iterates d.tree.bodies) (by simp [enumerated]) pass).adds.preserved
  intro e mem i block
  rcases (owners _ _ ⟨le_rfl,fun _ => .inl⟩ _ pass).2 e mem with prior | fresh
  · obtain ⟨n,hit⟩ := List.mem_iff_getElem?.mp prior
    by_cases low : n < g.nodes.val.length
    · -- The full append and its final pass agree on the old prefix.
      have get := List.getElem?_eq_getElem low
      cases Option.some.inj ((old _ _ get).symm.trans (kept _ _ hit))
      exact .inl ⟨_,List.mem_of_getElem? get,block⟩
    have high := (List.getElem?_eq_some_iff.mp hit).choose
    rw [sizes.nodes] at high
    have inside : n - g.nodes.val.length < d.tree.nodes.val.length := by omega
    obtain ⟨_,get,image,_⟩ := data.nodes _ _ (List.getElem?_eq_getElem inside)
    change a.nodes.val[g.nodes.val.length + (n - g.nodes.val.length)]? = some _ at get
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt low)] at get
    cases Option.some.inj (get.symm.trans hit)
    have safe := (Shells.links read).1.blocks _ (List.getElem_mem inside)
    generalize d.tree.nodes.val[n - g.nodes.val.length].form = form at image safe
    rw [block] at image
    cases image with
    | block edge => exact .inr (.inl ⟨_,safe _ rfl,edge⟩)
  rw [← count]
  exact .inr (.inr (fresh i block))

end RustM4.SourceAdmission
