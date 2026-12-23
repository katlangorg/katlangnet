import Proofs.Driver.ScopeChange

/-! Delayed family reports are charged before the enclosing scope is closed. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {p : Point}

variable {g : Group} {gs : List Group} {m q : Parser} {ds : List Syntax.Declaration}
  {zone : Zone}

variable {os es : List Term}

def closedMembers (ds : List Syntax.Declaration) (gs : List Group) :=
  ds ++ gs.map Group.declaration

def checkedNotes (p : Point) (gs : List Group) := logged p (gs.flatMap familyChecks)

theorem finalNotes (p : Point) (g : Group) (gs : List Group) :
    checkedNotes p (g::gs) = checkedNotes (logged p (familyChecks g)) gs := by
  rw [checkedNotes,List.flatMap_cons,logMore];rfl

theorem finalMembers (ds : List Syntax.Declaration) (g : Group) (gs : List Group) :
    closedMembers ds (g::gs) = closedMembers (ds++[g.declaration]) gs := by
  simp [closedMembers,List.append_assoc]

def FitsGroups (w : SourceFile) (p : Point) (ds : List Syntax.Declaration) (gs : List Group) :=
  Space w p (familyUnits gs) ∧ limitFor ds gs ≤ Usize.max

theorem FitsGroups.next (h : FitsGroups w p ds (g::gs))
    (cost : (familyChecks g).length ≤ 6*g.arms.length) :
    FitsGroups w (logged p (familyChecks g)) (ds++[g.declaration]) gs := by
  obtain ⟨space,room⟩ := h
  rw [familyCons,groupReleased] at space
  rw [limitFor,familyCons,groupReleased] at room
  refine ⟨(logMotion _ cost).space space (by omega),?_⟩
  rw [limitFor,declaredMore];omega

theorem FitsGroups.first (h : FitsGroups w p ds (g::gs)) :
    Space w p (6*g.arms.length) ∧ declaredUnits ds < Usize.max := by
  obtain ⟨space,room⟩ := h
  have min := groupUnits_min g
  rw [familyCons] at space
  rw [limitFor,familyCons] at room
  constructor
  · rw [groupReleased] at space
    unfold Space at *;omega
  omega

structure Concluded (w : SourceFile) (zone : Zone) (m q : Parser)
    (p : Point) (gs : List Group) (ds : List Syntax.Declaration) (os es : List Term) : Prop
    extends Work w zone q [] [] os es (closedMembers ds gs) where
  live : Live w (zone.activeMask []) (checkedNotes p gs) q
  size : bill q (checkedNotes p gs) + declaredUnits (closedMembers ds gs) ≤
    bill m p + limitFor ds gs

end

/-! Complete the ordered family list and append its declarations after the other members. -/

section

variable {w : SourceFile} {t : raw.Tree} {p : Point}

variable {g : Group} {gs : List Group} {idx : Usize} {ids : List raw.Group} {m q y : Parser}
  {ds : List Syntax.Declaration} {zone : Zone} {items : Items}

variable {os es : List Term}

variable {st : Table} {k : Usize}

set_option maxHeartbeats 1800000 in
theorem finishGroups (work : Work w zone m ids gs os es ds)
    (live : Live w (zone.activeMask ids) p m)
    (fit : FitsGroups w p ds gs) (items : Items)
    (get : m.declarations.tables.val[zone.table.val]? = some st)
    (order : st.order.val.drop k.val = ids) :
    ∃ q, (∀ stack, finishing m zone items st k stack = .ok (doneWith q stack)) ∧
      Concluded w zone m q p gs ds os es := by
  induction ids generalizing p m k gs ds with
  | nil =>
    have empty : gs = [] := by cases work.pending;rfl
    subst gs
    have old : checkedNotes p [] = p := by simp [checkedNotes,logged]
    have same : closedMembers ds [] = ds := by simp [closedMembers]
    refine ⟨m,?_,by rw [same];exact work,by rw [old];exact live,?_⟩
    · intro stack
      have last : ¬ k < alloc.vec.Vec.len st.order := by
        change ¬ k.val < st.order.val.length
        have h := congrArg List.length order
        rw [List.length_drop,List.length_nil] at h;omega
      rw [finishing,Parser.complete_groups_loop,ite_eq_right last];rfl
    simp [old,same,limitFor,familyUnits]
  | cons idx ids ih =>
    cases gs with
    | nil => cases work.pending
    | cons g gs =>
      obtain ⟨_,_,later⟩ := nextGroup get order items
      obtain ⟨q,file,rest⟩ := work.finalizeOne live fit.first.1
      obtain ⟨t,put,ready,withMember,same⟩ := rest.add file.toLive fit.first.2 file.saved
      have loc : q.declarations.tables.val[zone.table.val]? = some st := by rwa [file.decls]
      obtain ⟨y,run,final⟩ := ih withMember ready (fit.next file.price) loc later
      refine ⟨y,finishEarlier get order items file put run,
        by rw [finalMembers];exact final.toWork,
        by rw [finalNotes];exact final.live,?_⟩
      have cap := final.size
      have cost := (logMotion p file.price).bill q
      rw [same,limitFor,declaredMore] at cap
      rw [file.size p] at cost
      rw [finalNotes,finalMembers,limitFor,familyCons,groupReleased]
      omega

end

/-! Every returned scope releases its pending slots and owns its resulting tree. -/

section

variable {w : SourceFile} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {x : Pat}

variable {s : Source} {idx : Usize} {ids : List raw.Group} {names : ByName} {b : Syntax.Arm}
  {m q : Parser} {ds : List Syntax.Declaration} {zone : Zone} {items : Items}

variable {os es : List Term}

variable {st : Table} {k : Usize}

theorem finishBody (h : State w zone m items ids names)
    (live : Live w (zone.activeMask ids) p m)
    (fit : FitsGroups w p items.declarations items.groups) :
    ∃ q, (∀ stack, Parser.complete_groups {m with stack := stack} (zone.frame items) =
      .ok {q with stack := stack}) ∧
      Concluded w zone m q p items.groups items.declarations items.opens items.rows := by
  obtain ⟨st,get,order,_⟩ := h.activeTable
  obtain ⟨q,run,ok⟩ := finishGroups h.toWork live fit items get
    (k := 0#usize) (by simpa using order)
  refine ⟨q,?_,ok⟩
  intro stack
  have finished := run stack
  unfold finishing doneWith at finished
  simp [Parser.complete_groups,Zone.frame,tableGet get,finished]

theorem classBody (z : Zone) (os es : List Term) (ds : List Syntax.Declaration)
    (h : LinesAt z (z.activeMask []) t os es ds) :
    CompleteScope z.outer t z.body (.mk os ds es z.block) := by
  have sub : Preserves (z.activeMask []) t z.outer := fun _ _ yes => .inl yes
  obtain ⟨v,at',opens,rows,b,read⟩ := h.members.located
  have saved {idx : Usize} {es : List Term} (ok : WrittenItems (z.activeMask []) t idx es)
      (free : ¬z.outer (.items idx)) : Saved z.outer t (.bundle idx) (.rows es) := by
    obtain ⟨x,hit,rawAt⟩ := ok
    exact fun _ hold => .bundle (hold.bundles hit free)
      (rawAt.weaken (Holds.now _ _) sub hold)
  rw [←b]
  exact .closed at' z.parentFree.1
    (by rw [opens];exact saved h.opened z.parentFree.2.2)
    (read.weaken (Holds.now _ _) sub)
    (by rw [rows];exact saved h.written z.parentFree.2.1)

def finishedScope (z : Zone) (items : Items) : Syntax.Scope :=
  .mk items.opens (closedMembers items.declarations items.groups) items.rows z.block

structure ReturnedScope (w : SourceFile) (zone : Zone) (m : Parser) (p : Point)
    (items : Items) (q : Parser) (a : Point) (body : Syntax.Scope) : Prop
    extends Trip w zone.outer zone.parent p q a where
  result : CompleteScope zone.outer q.tree zone.body body
  block : braced body = zone.block
  ended : zone.place = .file → a.index = w.s.page.words.length
  paid : Paid m p q a (unitsFor items + 188) (scopeAmount body)

end

end RustM3.Driver
