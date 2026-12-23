import Proofs.Driver.Destination

/-! Lookup reuses the recorded family or appends a previously unseen name. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {t : raw.Tree} {v : Reader}

variable {x : Pat} {j : Nat}

variable {s : Source} {g : Group} {idx : Usize} {ids : List raw.Group} {names : ByName}
  {b : Syntax.Arm} {m : Parser} {zone : Zone} {items : Items}

open Machine (Steps dispatch)

variable {id loc : source.Span} {rows : raw.Bundle}

variable {slot : Usize} {d : Declarations}
variable {st : HeadStart}
variable {arms : List Syntax.Arm} {fresh : Bool}

theorem writtenBack {α : Type} {v : alloc.vec.Vec α} {x : α}
    (val : v.val[idx.val]? = some x) : write v idx x = v := by
  apply alloc.vec.Vec.ext
  obtain ⟨le,eq⟩ := List.getElem?_eq_some_iff.mp val
  rw [write_val,←eq,List.set_getElem_self]

theorem findPresent (h : AwaitClause w zone m items ids names st.slot id)
    (table : st.table = zone.table)
    (found : familyFor w.s items id = some g) :
    ∃ idx, (∀ t, Parser.find_family {m with stack := t} st = .ok (idx,{m with stack := t})) ∧
      Home w zone m items ids names idx id ∧ Joined w.s (zone.activeMask ids) m idx g := by
  obtain ⟨tab,get,ord,ns,dir,len,loc⟩ := h.active
  obtain ⟨idx,_,hit⟩ := h.aligned.found found
  have slot := entryAt dir loc
  have back : Fragment.changed m.declarations zone.table
      (Fragment.setSym tab st.slot (slotFor (properties w.s items.declarations) names (w.s.spelling id))) =
      m.declarations := by
    simp [Fragment.setSym,Fragment.changed,writtenBack slot,writtenBack get]
  refine ⟨idx,?_,Home.ofPresent h.toWork h.aligned found hit ⟨tab,get,ord,ns,dir,len⟩⟩
  intro t
  have key := Fragment.lookupSymbol get slot
  unfold slotFor at key back
  rw [hit] at key back
  simp only [Parser.find_family,table,key,bind_ok]
  let d := Fragment.changed m.declarations zone.table
    (Fragment.setSym tab st.slot ⟨decide (w.s.spelling id ∈ properties w.s items.declarations),some idx⟩)
  change Result.ok (idx,{m with stack := t,declarations := d}) = _
  unfold d
  rw [back]

theorem Home.ofFresh (base : Base zone.parent m)
    (lines : LinesAt zone (zone.activeMask (ids++[idx])) m.tree items.opens items.rows items.declarations)
    (pend : PendingGroups w.s (zone.activeMask (ids++[idx])) m ids items.groups)
    (local' : zone.localGroups ids)
    (namesOK : Lineup w.s ids items.groups names)
    (absent : familyFor w.s items id = none)
    (fresh : idx ∉ ids) (new : zone.parent.tree.groups.val.length ≤ idx.val)
    (active : ∃ t, m.declarations.tables.val[zone.table.val]? = some t ∧ t.order.val = ids++[idx] ∧
      Registry t (properties w.s items.declarations) (placed names (w.s.spelling id) idx)
        (limitFor items.declarations items.groups + 1)) :
    Home w zone m items (ids++[idx]) (placed names (w.s.spelling id) idx) idx id := by
  have miss := namesOK.absent absent
  refine ⟨base,lines,?_,by simp,by rw [absent];exact Nat.zero_le _,active,?_⟩
  · intro j mem
    rcases List.mem_append.mp mem with yes|yes
    · exact local' j yes
    rw [List.mem_singleton.mp yes];exact new
  intro b same
  have no : items.groups.any (sameGroup w.s (Grammar.armHead b).nameSpan) = false := by
    rw [←namesOK.present,same,miss];rfl
  have key : nameOf w.s ⟨b,[]⟩ = w.s.spelling id := by rw [←same];rfl
  dsimp only
  rw [absent,Group.add,ite_eq_right (by simp [no])]
  refine ⟨by rw [←key];exact namesOK.append fresh (by rw [key,miss]),?_,?_⟩
  · apply Depth.concatenate (unrelated pend fresh)
    exact .cons (by rw [retained,ite_eq_left rfl];exact ⟨rfl,rfl⟩) .nil
  rw [familyMore];simp [groupUnits,Group.arms]

end

/-! Before the first arm, both vectors have equally many positions and a fresh conditional header. -/

section

variable {w : SourceFile} {r : Mask} {p : Point}

variable {x : Pat} {j : Nat}

variable {s : Source} {g : Group} {m : Parser} {mask : Mask}

open Machine (Steps dispatch)

variable {loc : source.Span} {pub : Bool}

variable {first : Usize}
variable {k : catalog.Key} {fact : signatures.Facts}
variable {cs : raw.Clauses} {f : Family} {old : Option Group} {bad fresh : Bool}

/-- Both vectors grow in lockstep. The new family has no first head yet. -/
def createGroup (m : Parser) (pub : Bool)
    (room : m.tree.groups.val.length < Usize.max)
    (space : m.declarations.families.val.length < Usize.max) : Parser :=
  {m with
    tree := {m.tree with groups := Arena.snoc m.tree.groups {Fragment.noClauses with «public» := pub} room}
    declarations := {m.declarations with families := Arena.snoc m.declarations.families Fragment.blankFamily space}}

variable {space : m.declarations.families.val.length < Usize.max}
  {room : m.tree.groups.val.length < Usize.max}

theorem createBase (m : Parser) (pub : Bool) (room space) :
    Base m (createGroup m pub room space) :=
  ⟨{(Extends.refl _) with groups := fun _ _ g => Arena.earlier g _ room},
    fun _ _ g => g,fun _ _ g => Arena.earlier g _ space⟩

theorem createAssembly (h : Live w r p m) (pub : Bool) (room space) (mask : Mask) :
    Assembly w.s mask (createGroup m pub room space) (Arena.fresh m.tree.groups) [] pub := by
  refine ⟨{Fragment.noClauses with «public» := pub},Fragment.blankFamily,Arena.newest _ _ room,?_,
    rfl,rfl,rfl,.nil,noKeys w.s,?_,.none⟩
  · simp [createGroup,Arena.index,Arena.list,h.groups]
  · simp [Reference,baseAt,Fragment.blankFamily]

theorem createLive (h : Live w r p m) (pub : Bool) (room space) :
    Live w (protect r (.group (Arena.fresh m.tree.groups))) p (createGroup m pub room space) := by
  have fresh : ¬existsAt m.tree (.group (Arena.fresh m.tree.groups)) := by
    simp [existsAt,Arena.index]
  have keep := supports (createBase m pub room space).toExtends r
  have safe := Preserves.openNew (r := r) fresh
  refine ⟨h.toAt.transport keep safe,h.numbers,h.holes,h.assignments,?_,?_,?_⟩
  · simp [createGroup,Arena.list,h.groups]
  · intro j grp at' kind
    simp only [createGroup,Arena.list] at at'
    have lt : j.val < m.tree.groups.val.length := by
      have := (List.getElem?_eq_some_iff.mp at').choose
      simp only [List.length_append,List.length_cons,List.length_nil] at this
      by_contra bad
      have eq : j.val = m.tree.groups.val.length := by omega
      simp [eq] at at'
      subst grp
      contradiction
    rw [List.getElem?_append_left lt] at at'
    obtain ⟨free,f,k,x,s,cs,family,fact,loc,bs⟩ := h.cert j grp at' kind
    exact ⟨fun used => free (safe _ lt used),f,k,x,s,cs,Arena.earlier family _ space,fact,loc,
      bs.weaken keep safe⟩
  rintro k (old|rfl)
  · have yes := h.ownedSlots k old
    cases k <;> simp only [createGroup,existsAt,Arena.list,List.length_append] at * <;> omega
  simp [existsAt,createGroup,Arena.index,Arena.list]

theorem createCost (m : Parser) (p : Point) (pub : Bool) (room space) :
    bill (createGroup m pub room space) p = bill m p+1 := by
  simp [bill,createGroup,Arena.list];omega

end

/-! The directory now records the group at its permanent ordinal. -/

section

variable {w : SourceFile} {t : raw.Tree} {p : Point}

variable {s : Source} {idx : Usize} {ids : List raw.Group} {names : ByName} {word : Word}
  {m q : Parser} {zone : Zone} {items : Items}

open Machine (Steps dispatch)

variable {slot first : Usize} {d : Declarations}
variable {st : HeadStart}
variable {old : Option Group} {fresh : Bool}

structure Arrived (w : SourceFile) (zone : Zone) (m : Parser) (p : Point) (items : Items)
    (st : HeadStart) (ids : List raw.Group)
    (q : Parser) (idx : raw.Group) (js : List raw.Group) (after : ByName) : Prop
    extends Home w zone q items js after idx (w.s.word st.first.val).span where
  toLive : Live w (zone.activeMask js) p q
  step : ∀ t, Parser.find_family {m with stack := t} st = .ok (idx,{q with stack := t})
  saved : Holds m.tree (zone.activeMask ids) q.tree
  safe : Preserves (zone.activeMask ids) m.tree (zone.activeMask js)
  old : Assembly w.s (zone.activeMask js) q idx
    (oldArms (familyFor w.s items (w.s.word st.first.val).span))
    (oldPublic st.public (familyFor w.s items (w.s.word st.first.val).span))
  cost : bill q p ≤ bill m p+1

def installGroup (m : Parser) (idx slot : Usize) (tab : Table) (sym : Symbol)
    (room : tab.order.val.length < Usize.max) (group : raw.Group) :=
  let fresh := Fragment.setSym tab slot {sym with group := some group}
  let d := Fragment.changed m.declarations idx fresh
  Fragment.changed d idx {fresh with order := Arena.snoc tab.order group room}

theorem installation (m : Parser) (idx slot : Usize) (tab : Table) (sym : Symbol) (room group) :
    TableWrite m.declarations idx (installGroup m idx slot tab sym room group) :=
  (writeTable _ _ _).trans (writeTable _ _ _)

theorem newEntry {tab : Table} {ns props : List Word}
    (m : Parser)
    (get : m.declarations.tables.val[idx.val]? = some tab)
    (dir : Directory tab ns props names)
    (entry : ns[slot.val]? = some word) (room : tab.order.val.length < Usize.max)
    (group : raw.Group) :
    ∃ t, (installGroup m idx slot tab (slotFor props names word) room group).tables.val[idx.val]? =
      some t ∧ t.order.val = tab.order.val++[group] ∧
      Directory t ns props (placed names word group) := by
  let fresh := Fragment.setSym tab slot {slotFor props names word with group := some group}
  have known := dir.family entry group
  exact ⟨_,tableAt (tableAt get fresh) _,Arena.list _ _ room,⟨known.named,known.entries,known.known⟩⟩

end

/-! The generated branch for a new family extends the table in encounter order. -/

section

variable {g : Group} {more : List Group} {idx : Usize} {m : Parser} {zone : Zone}

open Machine (Steps dispatch)

variable {slot : Usize} {d : Declarations}
variable {st : HeadStart}
variable {cs : raw.Clauses} {fresh : Bool}

theorem allocateFamily {tab : Table} {sym : Symbol} (table : st.table = zone.table)
    (get : m.declarations.tables.val[zone.table.val]? = some tab)
    (pos : tab.symbols.val[st.slot.val]? = some sym)
    (absent : sym.group = none)
    (room : m.tree.groups.val.length < Usize.max)
    (space : m.declarations.families.val.length < Usize.max)
    (more : tab.order.val.length < Usize.max) (stack : Stack) :
    let n := createGroup m st.public room space
    let idx := Arena.fresh m.tree.groups
    Parser.find_family {m with stack := stack} st = .ok (idx,
      {n with stack := stack,declarations := installGroup n zone.table st.slot tab sym more idx}) := by
  obtain ⟨property,group⟩ := sym
  change group = none at absent
  subst group
  let sym : Symbol := ⟨property,none⟩
  let idx := Arena.fresh m.tree.groups
  let cs := {Fragment.noClauses with «public» := st.public}
  let fresh := Fragment.setSym tab st.slot {sym with group := some idx}
  let d := Fragment.changed m.declarations zone.table fresh
  let later := {d with families := Arena.snoc d.families Fragment.blankFamily space}
  have location : later.tables.val[zone.table.val]? = some fresh := tableAt get _
  have build : Family.new = .ok Fragment.blankFamily := by
    simp [Family.new,catalog.Catalog.new,Fragment.blankFamily,Names.blank]
  simp only [Parser.find_family,table,Fragment.lookupSymbol get pos,bind_ok,build]
  change (do
    let g ← alloc.vec.Vec.push m.tree.groups cs
    let f' ← alloc.vec.Vec.push d.families Fragment.blankFamily
    let (t',back) ← Declarations.table_mut {d with families := f'} zone.table
    let o ← alloc.vec.Vec.push t'.order idx
    .ok (idx,{m with stack := stack,tree := {m.tree with groups := g}, declarations := back {t' with order := o}})) = _
  have size : d.families.val.length < Usize.max := space
  rw [Arena.append _ _ room,Arena.append d.families _ size]
  simp only [bind_tc_ok]
  change (do
    let (t',back) ← Declarations.table_mut later zone.table
    let o ← alloc.vec.Vec.push t'.order idx
    .ok (idx,{m with
      stack := stack
      tree := {m.tree with groups := Arena.snoc m.tree.groups cs room}
      declarations := back {t' with order := o}})) = _
  rw [Fragment.writable location]
  simp [Arena.append _ _ more,fresh,Fragment.setSym]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end

end RustM3.Driver
