import Proofs.Driver.ClauseHeader

/-! Inserting an arm preserves the order of every unrelated family. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {r : Mask} {a : Point}

variable {s : Source} {g : Group} {gs : List Group} {idx : Usize} {ids : List raw.Group}
  {names : ByName} {b : Syntax.Arm} {m : Parser} {zone : Zone} {items : Items}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {id loc : source.Span} {pub : Bool} {rows : raw.Bundle}

variable {first : Usize}
variable {st : HeadStart}
variable {arms : List Syntax.Arm} {old : Option Group}

def oldArms : Option Group → List Syntax.Arm
  | none => []
  | some g => g.arms

def oldPublic (pub : Bool) : Option Group → Bool
  | none => pub
  | some g => (Grammar.armHead g.first).isPublic

/-- All other families are already complete up to this point in
source order. Only the family at idx is awaiting a new branch. -/
def retained (s : Source) (r : Mask) (m : Parser) (idx : raw.Group)
    (old : Option Group) (b : Syntax.Arm) (id : raw.Group) (g : Group) :=
  if id = idx then
    g.arms = oldArms old ++ [b] ∧
    (Grammar.armHead g.first).isPublic = oldPublic (Grammar.armHead b).isPublic old
  else Joined s r m id g

def Besides (s : Source) (r : Mask) (m : Parser) (idx : raw.Group) (old : Option Group)
    (b : Syntax.Arm) (ids : List raw.Group) (gs : List Group) :=
  List.Forall₂ (retained s r m idx old b) ids gs

def familyFor (s : Source) (items : Items) (loc : source.Span) :=
  items.groups.find? (sameGroup s loc)

def insertArm (s : Source) (items : Items) (b : Syntax.Arm) :=
  {items with groups := Group.add s b items.groups}

/-- Lookups and the declaration order are known before the body is
parsed, even when this is the first member of a new family. -/
structure Home (w : SourceFile) (zone : Zone) (m : Parser) (items : Items) (ids : List raw.Group)
    (names : ByName) (idx : raw.Group) (id : source.Span) : Prop
    extends Base zone.parent m, LinesAt zone (zone.activeMask ids) m.tree
      items.opens items.rows items.declarations where
  localIds : zone.localGroups ids
  own : idx ∈ ids
  armLimit : (oldArms (familyFor w.s items id)).length ≤ familyUnits items.groups
  active : ∃ st, m.declarations.tables.val[zone.table.val]? = some st ∧ st.order.val = ids ∧
    Registry st (properties w.s items.declarations) names (limitFor items.declarations items.groups + 1)
  order : ∀ b, (Grammar.armHead b).nameSpan = id →
    let gs := Group.add w.s b items.groups
    Lineup w.s ids gs names ∧
    Besides w.s (zone.activeMask ids) m idx (familyFor w.s items id) b ids gs ∧
    familyUnits gs = familyUnits items.groups + armUnits b

end

/-! Completion of a branch restores the table and local scope invariants. -/

section

variable {w : SourceFile} {r : Mask} {a : Point}

variable {x : Pat} {i : Nat}

variable {s : Source} {g : Group} {gs : List Group} {idx : Usize} {ids : List raw.Group}
  {names : ByName} {b : Syntax.Arm} {m q : Parser} {zone : Zone} {items : Items}

variable {next : Items}

open Machine (Steps dispatch)

variable {id loc : source.Span}

variable {st : HeadStart}
variable {cs : raw.Clauses} {f : Family} {old : Option Group}

theorem Besides.stable (h : Besides s r m idx old b ids gs)
    (keep : Holds m.tree r q.tree)
    (rawAt : ∀ i ∈ ids, i ≠ idx → ∀ x, m.tree.groups.val[i.val]? = some x →
      q.tree.groups.val[i.val]? = some x)
    (privateAt : ∀ i ∈ ids, i ≠ idx → ∀ x, m.declarations.families.val[i.val]? = some x →
      q.declarations.families.val[i.val]? = some x) :
    Besides s r q idx old b ids gs := by
  apply transformPairs h
  intro i mem g _ stored
  unfold retained at *
  split at stored
  next eq => rwa [ite_eq_left eq]
  next ne =>
    rw [ite_eq_right ne]
    obtain ⟨cs,f,loc,at',ok⟩ := stored
    exact ⟨cs,f,rawAt i mem ne _ loc,privateAt i mem ne _ at',ok.weaken keep (Preserves.refl _ _)⟩

theorem Home.grow (h : Home w zone m items ids names idx id) (big : Base m q) :
    Home w zone q items ids names idx id := by
  obtain ⟨st,get,order,reg⟩ := h.active
  refine ⟨h.toBase.trans big,h.toLinesAt.grow big.toExtends,h.localIds,h.own,h.armLimit,
    ⟨st,big.tables get,order,reg⟩,?_⟩
  intro b same
  obtain ⟨aligned,beside,num⟩ := h.order b same
  exact ⟨aligned,beside.stable (supports big.toExtends _) (fun _ _ _ _ a => big.groups a)
    (fun _ _ _ _ a => big.families a),num⟩

theorem Home.filled (h : Home w zone m items ids names idx id)
    (same : (Grammar.armHead b).nameSpan = id)
    (ready : Assembly w.s (zone.activeMask ids) m idx (oldArms (familyFor w.s items id) ++ [b])
      (oldPublic (Grammar.armHead b).isPublic (familyFor w.s items id))) :
    State w zone m (insertArm w.s items b) ids names ∧
    unitsFor (insertArm w.s items b) = unitsFor items + armUnits b := by
  obtain ⟨st,get,order,reg⟩ := h.active
  obtain ⟨aligned,beside,num⟩ := h.order b same
  refine ⟨⟨⟨h.toBase,h.toLinesAt,h.localIds,aligned.indices,?_⟩,
    aligned,st,get,order,reg.enlarge ?_⟩,?_⟩
  · apply transformPairs beside
    intro i _ g _ stored
    unfold retained at stored
    split at stored
    next eq =>
      subst i
      unfold Joined
      rw [stored.1,stored.2];exact ready
    next => exact stored
  · simp only [limitFor,insertArm,num,armUnits];omega
  · simp only [unitsFor,insertArm,num];omega

end

/-! Only the family selected by the head changes its clause list. -/

section

variable {r : Mask}

variable {i j : Nat}

variable {s : Source} {g : Group} {gs : List Group} {idx : Usize} {ids : List raw.Group}
  {names : ByName} {b : Syntax.Arm} {m : Parser}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {slot : Usize} {d : Declarations}

variable {old : Option Group}

theorem unrelated (pre : PendingGroups s r m ids gs) (ne : idx ∉ ids) :
    Besides s r m idx old b ids gs := by
  apply transformPairs pre
  intro i mem g _ h
  have diff : i ≠ idx := fun same => ne (same ▸ mem)
  rwa [retained,ite_eq_right diff]

theorem retainedOrder
    (pre : PendingGroups s r m ids gs)
    (paired : List.Forall₂ (fun id g => names (nameOf s g) = some id) ids gs)
    (once : ids.Nodup) (different : (namesOf s gs).Nodup)
    (found : gs.find? (sameGroup s (Grammar.armHead b).nameSpan) = some g)
    (slot : names (nameOf s g) = some idx) :
    Besides s r m idx (some g) b ids (gs.map (extendArm s b)) := by
  induction paired with
  | nil => contradiction
  | @cons i d ids gs here pairs ih =>
    cases pre with
    | cons joined remain =>
      rw [List.nodup_cons] at once
      simp only [namesOf,List.map_cons,List.nodup_cons] at different
      rw [List.map_cons]
      rw [List.find?_cons] at found
      by_cases yes : sameGroup s (Grammar.armHead b).nameSpan d
      · simp only [yes,Option.some.injEq] at found
        subst d
        rw [slot,Option.some.injEq] at here
        subst i
        have key : s.spelling (Grammar.armHead b).nameSpan = nameOf s g := of_decide_eq_true yes
        rw [extendArm,ite_eq_left yes,constantElsewhere s b (by rw [key];exact different.1)]
        exact .cons (by rw [retained,ite_eq_left rfl];exact ⟨rfl,rfl⟩) (unrelated remain once.1)
      simp only [Bool.eq_false_iff.mpr yes] at found
      have neq : i ≠ idx := by
        intro eq
        subst i
        obtain ⟨j,mem,val⟩ := pairedRight pairs (List.mem_of_find?_eq_some found)
        rw [slot,Option.some.injEq] at val
        exact once.1 (val ▸ mem)
      exact .cons (by rw [retained,ite_eq_right neq,extendArm,ite_eq_right yes];exact joined)
        (ih remain once.2 different.2 found)

end

/-! A registered group is counted once and retained at its assigned position. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {a : Point}

variable {x : Pat} {i : Nat}

variable {s : Source} {g : Group} {gs : List Group} {idx : Usize} {ids : List raw.Group}
  {names : ByName} {b : Syntax.Arm} {m y : Parser} {zone : Zone} {items : Items}
  {xs ys : List Action}

open Machine (Steps dispatch)

variable {id : source.Span} {rows : raw.Bundle}

variable {slot : Usize}

variable {arms : List Syntax.Arm} {fresh : Bool} {pending : Pending}

theorem zipped {α β} {l r : α → β → Prop} {xs ys} (left : List.Forall₂ l xs ys)
    (right : List.Forall₂ r xs ys) : List.Forall₂ (fun x y => l x y ∧ r x y) xs ys := by
  induction left with
  | nil => exact .nil
  | cons a _ ih =>
    cases right with
    | cons b tail => exact .cons ⟨a,b⟩ (ih tail)

theorem armBound (h : g ∈ gs) :
    g.arms.length ≤ familyUnits gs := by
  induction gs with
  | nil => contradiction
  | cons a xs ih =>
    rw [familyCons]
    rcases List.mem_cons.mp h with eq|mem
    · subst a
      have := clauseCount g.arms
      unfold groupUnits;omega
    have := ih mem;omega

theorem Home.ofPresent
    (wrk : Work w zone m ids items.groups items.opens items.rows items.declarations)
    (namesOK : Lineup w.s ids items.groups names)
    (found : familyFor w.s items id = some g)
    (slot : names (w.s.spelling id) = some idx)
    (active : ∃ t, m.declarations.tables.val[zone.table.val]? = some t ∧ t.order.val = ids ∧
      Registry t (properties w.s items.declarations) names (limitFor items.declarations items.groups + 1)) :
    Home w zone m items ids names idx id ∧ Joined w.s (zone.activeMask ids) m idx g := by
  have yes : sameGroup w.s id g = true := List.find?_some found
  have key : w.s.spelling id = nameOf w.s g := of_decide_eq_true yes
  have mem := List.mem_of_find?_eq_some found
  obtain ⟨i,own,hit⟩ := namesOK.located g mem
  rw [key] at slot
  have eq := Option.some.inj (hit.symm.trans slot)
  subst i
  have ready := wrk.pending
  have there : Joined w.s (zone.activeMask ids) m idx g := by
    obtain ⟨i,_,pair⟩ := pairedRight
      (zipped namesOK.paired ready) mem
    have eq := Option.some.inj (pair.1.symm.trans slot)
    exact eq ▸ pair.2
  refine ⟨⟨wrk.toBase,wrk.toLinesAt,wrk.fresh,own,by rw [found];exact armBound mem,
    active,?_⟩,there⟩
  intro b same
  have some' : items.groups.any (sameGroup w.s (Grammar.armHead b).nameSpan) = true :=
    List.any_eq_true.mpr ⟨g,mem,by rwa [same]⟩
  dsimp only
  rw [found,Group.add,ite_eq_left some']
  exact ⟨namesOK.keep b,retainedOrder ready namesOK.paired namesOK.indices namesOK.words
    (by rwa [same]) slot,extendedUnits _ _ namesOK.words (by rw [same,key];exact List.mem_map.mpr ⟨g,mem,rfl⟩)⟩

end

end RustM3.Driver
