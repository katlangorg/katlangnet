import Proofs.M4.ImportEarlier
import Proofs.M4.ListedMembers
import Relations.M4.SourceImage

/-! A new holder leads through a new body and a new output row to a
new node. Follow every successful table write, including the singleton
rows built while lowering assignments. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel

namespace SourceNewHolder

open Lowering Access.Root

private def Suffix {α : Type} (start : Nat) (xs : List α) (P : α → Prop) : Prop :=
  ∀ i x, start ≤ i → xs[i]? = some x → P x

private theorem Suffix.push {α : Type} {start : Nat} {xs ys : List α} {P : α → Prop} {z : α}
    (ok : Suffix start xs P) (add : ys = xs ++ [z]) (last : P z) : Suffix start ys P := by
  intro i x fresh read
  rw [add] at read
  by_cases lt : i < xs.length
  · rw [List.getElem?_append_left lt] at read
    exact ok _ _ fresh read
  rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at read
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? read)
  exact last

private def Output (base : graph.Graph) (a : graph.Algorithm) : Prop :=
  a.kind = .Inferred → a.assignment = none → base.rows.val.length ≤ a.output.val

/-- Only the inferred projection slot can be waiting for its assignment
tag. Its own edit must discharge the exception before publication. -/
private def Ready (base g : graph.Graph) (waiting : Option graph.Instance) : Prop :=
  base.nodes.val.length ≤ g.nodes.val.length ∧
  base.bodies.val.length ≤ g.bodies.val.length ∧
  Suffix base.members.val.length g.members.val (fun p => base.bodies.val.length ≤ p.body.val) ∧
  Suffix base.rows.val.length g.rows.val (fun v => ∀ n ∈ v.val, base.nodes.val.length ≤ n.val) ∧
  ∀ (i : graph.Instance) a, base.bodies.val.length ≤ i.val → g.bodies.val[i.val]? = some a →
    waiting ≠ some i → Output base a

variable {base g h : graph.Graph} {i : graph.Instance} {waiting : Option graph.Instance}

private theorem Ready.names (ok : Ready base g none) (names : graph.Names) :
    Ready base {g with names} none := ok

private theorem Ready.edit (ok : Ready base g waiting) {a back}
    (call : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm)
    (atSlot : waiting = none ∨ waiting = some i)
    (good : (waiting = none → Output base a) → Output base b) : Ready base (back b) none := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  obtain ⟨nodes,bodies,members,rows,outputs⟩ := ok
  refine ⟨nodes,by rw [put_length]; exact bodies,members,rows,?_⟩
  intro j x fresh hit _
  by_cases same : j = i
  · subst j
    cases Option.some.inj (hit.symm.trans (put_self read b))
    exact good (fun free => outputs _ _ fresh read (by simp [free]))
  rw [put_other _ same] at hit
  apply outputs _ _ fresh hit
  rcases atSlot with rfl | rfl
  · simp
  exact fun eq => same (Option.some.inj eq).symm

private theorem Ready.change (ok : Ready base g none) {a back}
    (call : graph.Graph.edit g i = .ok (a,back)) (b : graph.Algorithm)
    (good : Output base a → Output base b) : Ready base (back b) none :=
  ok.edit call b (.inl rfl) (fun old => good (old rfl))

private theorem Ready.slot (ok : Ready base g none) {kind}
    (call : graph.Graph.slot g kind = .ok (i,h)) (pending : Option graph.Instance)
    (reserve : kind = .Inferred → pending = some i) :
    base.bodies.val.length ≤ i.val ∧ Ready base h pending := by
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have add : v.val = g.bodies.val ++ [unused g.next_identity kind] := Host.pushedAny push
  obtain ⟨nodes,bodies,members,rows,outputs⟩ := ok
  refine ⟨bodies,nodes,?_,members,rows,?_⟩
  · change _ ≤ v.val.length
    rw [add,List.length_append]
    exact bodies.trans (Nat.le_add_right _ _)
  intro j x fresh hit valid
  change v.val[j.val]? = some x at hit
  rw [add] at hit
  by_cases lt : j.val < g.bodies.val.length
  · rw [List.getElem?_append_left lt] at hit
    exact outputs _ _ fresh hit (by simp)
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  rw [List.length_append,List.length_singleton] at bound
  have eq : j = alloc.vec.Vec.len g.bodies :=
    UScalar.eq_of_val_eq (show j.val = g.bodies.val.length by omega)
  rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at hit
  obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hit)
  intro inferred
  exact (valid ((reserve inferred).trans (congrArg some eq.symm))).elim

private theorem Ready.declare (ok : Ready base g none) {p m}
    (call : graph.Graph.declare g p = .ok (m,h)) (fresh : base.bodies.val.length ≤ p.body.val) :
    Ready base h none := by
  unfold graph.Graph.declare at call
  obtain ⟨v,push,call⟩ := returned call
  obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
  obtain ⟨props,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨nodes,bodies,members,rows,outputs⟩ := ok
  have added : Ready base {g with members := v} none :=
    ⟨nodes,bodies,members.push (Host.pushedAny push) fresh,rows,outputs⟩
  exact added.change edit {a with properties := props} id

private theorem Ready.expression (ok : Ready base g waiting) {v loc n}
    (call : graph.Graph.expression g v loc = .ok (n,h)) :
    Ready base h waiting ∧ base.nodes.val.length ≤ n.val := by
  unfold graph.Graph.expression at call
  obtain ⟨xs,push,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  refine ⟨⟨?_,ok.2⟩,ok.1⟩
  change _ ≤ xs.val.length
  rw [Host.pushedAny push,List.length_append]
  exact ok.1.trans (Nat.le_add_right _ _)

private theorem Ready.single (ok : Ready base g waiting) {n row}
    (call : graph.Graph.single g n = .ok (row,h)) (fresh : base.nodes.val.length ≤ n.val) :
    Ready base h waiting := by
  unfold graph.Graph.single at call
  obtain ⟨xs,one,call⟩ := returned call
  unfold graph.Graph.bundle at call
  obtain ⟨_,push,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  obtain ⟨nodes,bodies,members,rows,outputs⟩ := ok
  refine ⟨nodes,bodies,members,rows.push (Host.pushedAny push) ?_,outputs⟩
  have singleton : xs.val = [n] := by simp [Host.pushedAny one]
  intro j mem
  rw [singleton,List.mem_singleton] at mem
  exact mem.symm ▸ fresh

private theorem Ready.signature (ok : Ready base g none) {v n}
    (call : graph.Graph.signature g v = .ok (n,h)) : Ready base h none := by
  unfold graph.Graph.signature at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  exact ok

private theorem captures {r text} :
    ∀ it g ps, Ready base g none →
      Returns (fun p => Ready base p.1 none) (lower.Region.unpack_loop it r text g ps) := by
  apply lower.Region.unpack_loop.fixpoint_induct r text
    (motive := fun loop => ∀ it g ps, Ready base g none →
      Returns (fun p => Ready base p.1 none) (loop it g ps))
  · frame_admissible
  intro loop ih it g ps ok out call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact ok
  | some p =>
    cases p <;> try solve | simp at call
    obtain ⟨⟨_,names⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact ih _ _ _ (ok.names names) _ call

private theorem Ready.unpack (ok : Ready base g none) {r xs text id}
    (call : lower.Region.unpack r xs text g = .ok (id,h)) : Ready base h none := by
  unfold lower.Region.unpack at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,read,call⟩ := returned call
  obtain ⟨⟨_,_⟩,inner,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact ((captures _ _ _ ok _ read).signature inner).signature call

private abbrev Preserves (base g : graph.Graph) (run : Result graph.Graph) :=
  Ready base g none → Returns (fun h => Ready base h none) run

/-- Each target adds three singleton rows. Even if a scope's output
addresses one of these rows, its sole expression is fresh. -/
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
    obtain ⟨⟨j,_⟩,projection,call⟩ := returned call
    obtain ⟨⟨_,_⟩,callee,call⟩ := returned call
    obtain ⟨⟨_,_⟩,arg,call⟩ := returned call
    obtain ⟨⟨_,_⟩,args,call⟩ := returned call
    obtain ⟨⟨_,_⟩,invoke,call⟩ := returned call
    obtain ⟨⟨rows,_⟩,result,call⟩ := returned call
    obtain ⟨⟨wrapper,_⟩,editWrapper,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
    obtain ⟨_,reserved⟩ := (ok.names names).slot helper none (by simp)
    obtain ⟨read,fresh⟩ := reserved.expression value
    have bound := (read.single bundle fresh).change editHelper {binding with
      parameters := sigId, output, assignment := some (.Helper sigId index)} (by simp [Output])
    obtain ⟨high,waiting⟩ := bound.slot projection (some j) (fun _ => rfl)
    obtain ⟨operands,newArg⟩ := (waiting.expression callee).1.expression arg
    obtain ⟨called,newCall⟩ := (operands.single args newArg).expression invoke
    have tagged := (called.single result newCall).edit editWrapper {wrapper with
      output := rows, assignment := some (.Projection src.body index)}
      (.inr rfl) (by simp [Output])
    exact ih _ _ (tagged.declare stored high) _ call

private theorem Ready.assignment (ok : Ready base g none) {r owner src xs text}
    (call : lower.Region.assignment r owner src xs text g = .ok h) : Ready base h none := by
  unfold lower.Region.assignment at call
  obtain ⟨⟨_,_⟩,setup,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  exact targets _ _ (ok.unpack setup) _ call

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
  | some branch =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨a,_⟩,arm,call⟩ := returned call
    obtain ⟨⟨b,_⟩,group,call⟩ := returned call
    obtain ⟨arms,_,call⟩ := returned call
    have marked := ok.change arm {a with kind := .Branch} (by simp [Output])
    exact ih _ _ (marked.change group {b with arms} id) _ call

private theorem Ready.family (ok : Ready base g none) {r : lower.Region} {owner cs text}
    (start : base.bodies.val.length ≤ r.bodies.val)
    (call : lower.Region.family r owner cs text g = .ok h) : Ready base h none := by
  unfold lower.Region.family at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some head =>
    cases tag : cs.grouping <;> rw [tag] at call
    · obtain ⟨_,body,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨parameters,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨arms,_,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      have written := ok.change edit {a with kind := .Written, parameters, arms} (by simp [Output])
      exact (written.names names).declare stored (start.trans (SourceImage.Imported.offset body))
    · obtain ⟨⟨_,_⟩,slot,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,added,call⟩ := returned call
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      cases Result.ok_injective call
      obtain ⟨fresh,reserved⟩ := ok.slot slot none (by simp)
      have built := branches _ _ reserved _ added
      exact (built.names names).declare stored fresh

private theorem members {r : lower.Region} {owner text tree}
    (start : base.bodies.val.length ≤ r.bodies.val) :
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
      obtain ⟨_,body,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      have fresh := start.trans (SourceImage.Imported.offset body)
      exact ih _ _ ((ok.names names).declare stored fresh) _ call
    | Assignment serial row targets body =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,slot,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,stored,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,added,call⟩ := returned call
      have held := (ok.names names).change edit {a with assignment := some (.Holder row)}
        (by simp [Output])
      have fresh := start.trans (SourceImage.Imported.offset slot)
      exact ih _ _ ((held.declare stored fresh).assignment added) _ call
    | Clauses =>
      obtain ⟨group,_,call⟩ := returned call
      cases group with
      | none => simp at call
      | some cs =>
        obtain ⟨_,added,call⟩ := returned call
        exact ih _ _ (ok.family start added) _ call

private theorem owners {text u i} {i1 : Usize} {i2 i3 i4 v v1 v2 v3 v4 v5}
    (start : base.bodies.val.length ≤ i1.val) :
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
    have done := members (r := ⟨u,i,i1,i2,i3,i4⟩) start _ _ ok _ visit
    exact ih _ _ done _ call

/-- The length equation turns a forward placement result into coverage
of every successful lookup beyond the old table. -/
private theorem covered {α β : Type} {start : Nat} {xs : List α} {ys : List β} {P : β → Prop}
    (size : ys.length = start + xs.length)
    (placed : ∀ i x, xs[i]? = some x → ∃ y, ys[start+i]? = some y ∧ P y) :
    Suffix start ys P := by
  intro j y fresh hit
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  have lt : j - start < xs.length := by omega
  obtain ⟨z,read,ok⟩ := placed _ _ (List.getElem?_eq_getElem lt)
  rw [Nat.add_sub_of_le fresh] at read
  cases Option.some.inj (hit.symm.trans read)
  exact ok

private theorem rebased {start : Usize} {xs ys : List Usize}
    (pairs : List.Forall₂ (Edge start) xs ys) : ∀ n ∈ ys, start.val ≤ n.val := by
  induction pairs with
  | nil => simp
  | cons head _ ih =>
    intro n mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le.intro head.symm
    exact ih _ tail

private theorem appended {unit : graph.Unit} {t : Slice U16} {d : raw.Document}
    (index : Words.Indexed g.names) (fit : Budget unit g t d)
    (append : lower.append unit t d g = .ok (baseOf unit g,h)) : Ready g h none := by
  obtain ⟨a,_,rebase,_,_,_,len,_,same,shells,_,_,sizes,step⟩ :=
    initial_keep index fit.tables fit.slots
  have rows : Suffix g.rows.val.length a.rows.val
      (fun v => ∀ n ∈ v.val, g.nodes.val.length ≤ n.val) := by
    refine covered sizes.rows ?_
    intro i x read
    obtain ⟨y,hit,pairs⟩ := rebase.rows i x read
    exact ⟨y,hit,rebased pairs⟩
  have bodies : Suffix g.bodies.val.length a.bodies.val (Output g) := by
    refine covered len ?_
    intro i s read
    obtain ⟨b,hit,fields⟩ := shells i s read
    exact ⟨b,hit,fun _ _ => Nat.le.intro fields.1.2.2.symm⟩
  have initial : Ready g a none := by
    refine ⟨Nat.le.intro sizes.nodes.symm,Nat.le.intro len.symm,?_,rows,
      fun _ _ fresh hit _ => bodies _ _ fresh hit⟩
    rw [same]
    intro i p fresh hit
    rw [List.getElem?_eq_none fresh] at hit
    contradiction
  rw [step] at append
  obtain ⟨_,run,last⟩ := returned append
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective last)
  unfold declareAt at run
  exact owners (i1 := (baseOf unit g).bodies) le_rfl _ _ initial _ run

end SourceNewHolder

theorem source_new_holder
    {unit : graph.Unit} {t : Slice U16} {d : raw.Document} {g h : graph.Graph}
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (append : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    ∀ (m : graph.Member) (n : graph.Node), g.members.val.length ≤ m.val →
      SourceImage.Holds h n m → g.nodes.val.length ≤ n.val := by
  obtain ⟨_,_,members,rows,outputs⟩ := SourceNewHolder.appended index fit append
  intro m n fresh held
  obtain ⟨p,a,_,_,v,get,read,kind,tag,_,_,_,_,_,out,one⟩ := held
  have high := members _ _ fresh get
  have row := outputs p.body a high read (by simp) kind tag
  exact rows _ _ row out n (by simp [one])

end RustM4.SourceAdmission
