import Proofs.M4.ForestLoaded

/-! An appended document stores its pattern lists after the whole earlier
table, whatever was installed there before. Each new child edge is the
parser's own address moved to that offset. Every address that was clear
before the call stays clear, including the reserved empty list. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM2 Lowering ParserRoom Configured.Absent

namespace SourceAppendForest

open Ownership.HeadLists (children)
open PatternSlots.Claims (inner shifted descendants)

variable {r : lower.Region} {unit : graph.Unit} {g h : graph.Graph} {t : Slice U16}
  {d : raw.Document} {tree : raw.Tree}

-- Raw child addresses start at one. The reserved list keeps every offset positive.
private def moved (offset i : Nat) : Nat := offset - 1 + i

private theorem edge {words entry p q} (room : 0 < r.patterns.val)
    (pair : Heads.Corresponds r t d words entry p q) :
    (Patterns.child q).map (·.val) =
      ((inner p).map fun i => 1 + i.val).map (moved r.patterns.val) := by
  cases p <;> simp only [Heads.Corresponds] at pair
  case Bind | Hole | Text => obtain ⟨_,_,rfl⟩ := pair; rfl
  case Number => obtain ⟨_,_,_,_,_,rfl⟩ := pair; rfl
  case Boolean => subst q; rfl
  case Sequence i _ | List i _ =>
    obtain ⟨j,eq,rfl⟩ := pair
    change some j.val = some (moved r.patterns.val (1 + i.val))
    rw [eq]
    unfold moved
    congr 1
    omega

private theorem list {words id pos xs ys} (room : 0 < r.patterns.val)
    (pair : Heads.Placed r t d words id pos xs ys) :
    children ys = (shifted xs).map (moved r.patterns.val) := by
  unfold shifted
  rw [List.map_filterMap]
  induction pair with
  | nil => rfl
  | cons _ first _ ih =>
    unfold children at ih ⊢
    rw [List.filterMap_cons,List.filterMap_cons,edge room first,ih]

private theorem aligned (room : 0 < g.patterns.val.length) (old : Existing g h)
    (data : Rebased (baseOf unit g) t d h) (sizes : Sizes g h d.tree) :
    Forest.edges h =
      Forest.edges g ++ (descendants d.tree).map (moved g.patterns.val.length) := by
  obtain ⟨rest,whole⟩ := List.prefix_iff_getElem?.mpr fun i low =>
    old.heads i _ (List.getElem?_eq_getElem low)
  have count := sizes.patterns
  rw [←whole,List.length_append,Nat.add_left_cancel_iff] at count
  have same : rest.map (fun ps => children ps.val) =
      d.tree.patterns.val.map fun ps =>
        (shifted ps.val).map (moved g.patterns.val.length) := by
    apply List.ext_getElem (by simp [count])
    intro k low _
    have inside : k < d.tree.patterns.val.length := by simpa [count] using low
    obtain ⟨_,_,pos,stored,pair⟩ := data.heads k _ (List.getElem?_eq_getElem inside)
    change _ = g.patterns.val.length + k at pos
    rw [pos,←whole,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] at stored
    rw [List.getElem_map,(List.getElem?_eq_some_iff.mp stored).choose_spec,List.getElem_map]
    exact list (r := baseOf unit g) room pair
  unfold Forest.edges descendants
  rw [←whole,List.flatMap_append,List.map_flatMap]
  congr 1
  rw [List.flatMap_def,List.flatMap_def,same]

private theorem fresh {n k : Nat} (room : 0 < n) (valid : PatternSlots.Valid tree)
    (seen : k ∈ (descendants tree).map (moved n)) :
    ∃ i : Nat, k = n + i ∧ i < tree.patterns.val.length ∧ 1 + i ∈ descendants tree := by
  obtain ⟨_,hit,rfl⟩ := List.mem_map.mp seen
  obtain ⟨ps,stored,item⟩ := List.mem_flatMap.mp hit
  obtain ⟨p,here,link⟩ := List.mem_filterMap.mp item
  obtain ⟨i,own,rfl⟩ := Option.map_eq_some_iff.mp link
  refine ⟨i.val,?_,?_,hit⟩
  · unfold moved
    omega
  have limit := valid.nested ps stored p here
  cases p <;> cases own <;> exact limit

end SourceAppendForest

open SourceAppendForest

theorem source_append_forest {g h : graph.Graph} {unit : graph.Unit} {t : Slice U16}
    {d : raw.Document} {cap : Usize} {profile : reader.Profile}
    (read : parser.parse t cap profile = .ok d)
    (prior : Forest.Safe g)
    (index : Words.Indexed g.names)
    (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    Forest.Safe h ∧ ∀ k, Forest.Clear g k → Forest.Clear h k := by
  obtain ⟨a,old,data,_,_,_,count,_,_,_,unused,stay,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have valid := PatternSlots.parsed read
  have claims := PatternSlots.Claims.parsed read
  have room := prior.blank.1
  have size := sizes.patterns
  have all := aligned room old data sizes
  have origin {k} (seen : k ∈ Forest.edges a) : k ∈ Forest.edges g ∨ ∃ i : Nat,
      k = g.patterns.val.length + i ∧ i < d.tree.patterns.val.length ∧
        1 + i ∈ PatternSlots.Claims.descendants d.tree := by
    rw [all,List.mem_append] at seen
    exact seen.imp_right (fresh room valid)
  have carry {k} (free : Forest.Clear g k) : Forest.Clear a k := by
    have low := free.1
    refine ⟨by omega,fun seen => ?_⟩
    rcases origin seen with was|⟨_,_,_⟩
    · exact free.2 was
    omega
  have safe : Forest.Safe a := by
    refine ⟨carry prior.blank,?_,?_,?_⟩
    · rw [all]
      refine List.nodup_append.mpr
        ⟨prior.unique,claims.children.map fun _ _ => Nat.add_left_cancel,?_⟩
      rintro i was _ new rfl
      have low := prior.bounded i was
      obtain ⟨_,_,_⟩ := fresh room valid new
      omega
    · intro i seen
      rcases origin seen with was|⟨_,_,_⟩
      · have low := prior.bounded i was
        omega
      omega
    intro b seen
    obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp seen
    by_cases early : k < g.bodies.val.length
    · rw [stay k early] at get
      have was := prior.stored b (List.mem_of_getElem? get)
      exact ⟨carry was.head,fun x arm => carry (was.arms x arm)⟩
    have low := (List.getElem?_eq_some_iff.mp get).choose
    have inside : k - g.bodies.val.length < d.tree.bodies.val.length := by omega
    obtain ⟨_,atSlot,_,_,arms,params,_⟩ := unused _ _ (List.getElem?_eq_getElem inside)
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt early)] at atSlot
    cases Option.some.inj (atSlot.symm.trans get)
    refine ⟨?_,by simp [arms]⟩
    rw [params]
    exact carry prior.blank
  have pool : Forest.Pool (baseOf unit g) d.tree a := by
    intro cs group c arm
    change Forest.Clear a (g.patterns.val.length + c.parameters.val)
    have low : c.parameters.val < d.tree.patterns.val.length := valid.groups cs group c arm
    refine ⟨by omega,fun seen => ?_⟩
    rcases origin seen with was|⟨_,eq,_,hit⟩
    · have limit := prior.bounded _ was
      omega
    exact claims.head group arm (Nat.add_left_cancel eq ▸ hit)
  have tail : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have step := Forest.Step.owners tail (by simp [enumerated]) pass safe pool
  exact ⟨step.keeps safe,fun _ free => step.carry safe (carry free)⟩

end RustM4.SourceAdmission
