import Proofs.Driver.TargetNames

/-! Count written rows in the enclosing scope and keep an unbraced holder for all targets. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.assignments

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v : Reader}

variable {b : Syntax.Arm} {m : Parser} {ds : List Syntax.Declaration} {zone : Zone}
  {items : Items} {xs : List Action}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {os es : List Term}

variable {loc : source.Span} {rows : raw.Bundle}

variable {k : raw.Patterns}

variable {n : Usize}

theorem lineCount (h : LinesAt zone r t os es ds) :
    ∃ scope n, raw.Tree.scope t zone.body = .ok scope ∧
      raw.Tree.size t scope.output = .ok n ∧ n.val = es.length := by
  obtain ⟨scope,get,_,row,_,_⟩ := h.members.located
  obtain ⟨xs,pos,values⟩ := h.written
  refine ⟨scope,Arena.fresh xs,Arena.scope get,by rw [row];exact sizeOfBundle pos,?_⟩
  rw [Arena.index]
  exact (Depth.nodePairs values.read).length_eq

/-- Deconstruction always retains an unbraced holder, including when
its only row is a block. -/
theorem assignmentBody (h : Live w r p m)
    (ready : Saved r m.tree (.bundle rows) (.rows es))
    (room : m.tree.bodies.val.length < Usize.max) (space : m.tree.bundles.val.length < Usize.max) :
    ∃ b t, raw.Tree.body m.tree rows false = .ok (b,t) ∧
      Live w r p {m with tree := t} ∧ Base m {m with tree := t} ∧
      Saved r t (.body b) (.scope (.mk [] [] es false)) ∧ bill {m with tree := t} p = bill m p+2 := by
  let t := Arena.addBody m.tree rows false room space
  have base : Extends m.tree t :=
    ⟨fun _ _ h => h,fun _ _ h => Arena.earlier h _ space,fun _ _ h => h,
      fun _ _ h => Arena.earlier h _ room,fun _ _ h => h,fun _ _ h => h⟩
  have loaded : ∀ k, r k → existsAt t k := by
    intro k hit
    have old := h.ownedSlots k hit
    cases k <;> simp [existsAt,t,Arena.addBody,Arena.list] at old ⊢ <;> omega
  have live := h.transport (supports base _) (Preserves.refl _ _) rfl loaded
  refine ⟨_,_,Arena.body _ _ _ room space,live,⟨base,fun _ _ h => h,fun _ _ h => h⟩,?_,?_⟩
  · have free : ¬r (.body (Arena.fresh m.tree.bodies)) :=
      freshOutside h (by simp [existsAt,Arena.index])
    have vacant : ¬r (.items (Arena.fresh m.tree.bundles)) :=
      freshOutside h (by simp [existsAt,Arena.index])
    exact (CompleteScope.closed (v := Arena.vacant rows (Arena.fresh m.tree.bundles) false)
      (Arena.newest _ _ room) free (fun _ keep => .bundle (keep.bundles (Arena.newest _ _ space) vacant) .rows_nil)
      (fun _ _ => .decls_nil) (ready.grow base)).saved
  simp [bill,Arena.addBody,Arena.list]
  omega

theorem afterDeclared {x' : raw.Declaration}
    (loc : Members zone r t ds) (room : declaredUnits ds < Usize.max)
    (recorded : raw.Tree.declare t zone.body x' = .ok u) :
    Holds t (onlySlot (.body zone.body)) u := by
  obtain ⟨v,get,_,_,_,read⟩ := loc.located
  have cap : v.declarations.val.length < Usize.max := by
    rw [declsCount read.read];exact (declaredCount _).trans_lt room
  rw [Arena.declare get x' cap] at recorded
  have same : {t with bodies := write t.bodies zone.body {v with declarations := Arena.snoc v.declarations x' cap}} = u := by simpa using recorded
  rw [←same]
  exact heldBody _ _ _

end

/-! Each assignment receives a serial after all assignments inside the right-hand side. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point}

variable {ps : List Pat}

variable {ids : List raw.Group} {names : ByName} {b : Syntax.Arm} {m q : Parser} {zone : Zone}
  {items : Items}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {es : List Term}

variable {rows : raw.Bundle}

variable {bs : List raw.Binding} {k : raw.Patterns}

def numbered (m : Parser) : Parser :=
  {m with declarations := {m.declarations with assignments := Layout.inc m.declarations.assignments}}

def declaredAt (p : Point) := {p with assignments := p.assignments+1}

theorem countAssigned (h : Live w r p m)
    (room : m.declarations.assignments.val < Usize.max) :
    Live w r (declaredAt p) (numbered m) ∧ bill (numbered m) (declaredAt p) = bill m p+1 := by
  refine ⟨⟨⟨{h.toCursor with },{h.toJournal with },h.live⟩,h.numbers,h.holes,?_,h.groups,
    h.cert,h.ownedSlots⟩,?_⟩
  · exact (Layout.inc_val _ room).trans (congrArg (· + 1) h.assignments)
  simp [numbered,declaredAt,bill];omega

def assignedItem (items : Items) (serial : Nat) (ps : List Pat) (es : List Term) :=
  {items with declarations := items.declarations ++
    [Syntax.Declaration.assignment serial items.rows.length ps (.mk [] [] es false)]}

def writeAssignment (zone : Zone) (k : raw.Patterns) (rows : raw.Bundle) (m : Parser) :
    Result Parser := do
  let scope ← raw.Tree.scope m.tree zone.body
  let written ← raw.Tree.size m.tree scope.output
  let (b,t) ← raw.Tree.body m.tree rows false
  let u ← raw.Tree.declare t zone.body (.Assignment m.declarations.assignments written k b)
  .ok (numbered {m with tree := u})

structure WithAssignment (w : SourceFile) (zone : Zone) (m : Parser) (p : Point)
    (items : Items) (ids : List raw.Group) (names : ByName) (k : raw.Patterns) (rows : raw.Bundle)
    (bs : List raw.Binding) (es : List Term) (q : Parser) : Prop where
  live : Live w (zone.activeMask ids) (declaredAt p) q
  state : State w zone q (assignedItem items p.assignments (bs.map assignmentPat) es) ids names
  run : ∀ stack, writeAssignment zone k rows {m with stack := stack} = .ok {q with stack := stack}
  stored : NamesAt q.tree k bs
  content : Saved (zone.activeMask ids) q.tree (.bundle rows) (.rows es)
  bill : Driver.bill q (declaredAt p) = Driver.bill m p+3

theorem assignedPrice (items : Items) (serial : Nat) (ps : List Pat) (es : List Term) :
    unitsFor (assignedItem items serial ps es) =
      unitsFor items + 2 + ps.length + amounts es := by
  simp only [unitsFor,assignedItem,declaredMore,declUnits,plainScopeAmount]
  omega

end

/-! Store the common holder, source row and target roles before computing advisory warnings. -/

section

variable {w : SourceFile} {t u : raw.Tree} {p : Point}

variable {s : Source} {more : List Group} {ids : List raw.Group} {names : ByName}
  {b : Syntax.Arm} {m q : Parser} {zone : Zone} {items : Items}

variable {next : Items} {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {es : List Term}

variable {loc : source.Span} {rows : raw.Bundle}

variable {bs : List raw.Binding} {k : raw.Patterns}

set_option maxHeartbeats 1300000 in
theorem publishTargets
    (live : Live w (zone.activeMask ids) p m)
    (active : Awaiting w zone m items ids names (immediateNames w.s (bs.map assignmentPat)))
    (stored : NamesAt m.tree k bs) (free : ¬zone.activeMask ids (.patterns k))
    (content : Saved (zone.activeMask ids) m.tree (.bundle rows) (.rows es))
    (space : Slack w m p (unitsFor items+4)) :
    ∃ q, WithAssignment w zone m p items ids names k rows bs es q := by
  have room : m.tree.bodies.val.length < Usize.max ∧ m.tree.bundles.val.length < Usize.max ∧
      declaredUnits items.declarations < Usize.max ∧ m.declarations.assignments.val < Usize.max := by
    have := live.assignments
    unfold Slack unitsFor bill at space;omega
  obtain ⟨scope,slot,get,size,len⟩ := lineCount active.toLinesAt
  obtain ⟨b,t,make,ok,big,right,diff⟩ := assignmentBody live content room.1 room.2.1
  let node := raw.Declaration.Assignment m.declarations.assignments slot k b
  let decl := Syntax.Declaration.assignment p.assignments items.rows.length (bs.map assignmentPat)
    (.mk [] [] es false)
  have names' := stored.more big.toExtends
  have read : Saved (zone.activeMask ids) t (.declaration node) (.declaration decl) := by
    unfold decl
    rw [←live.assignments,←len]
    exact fun _ keep => .assignment (names'.sealed free keep) (right keep)
  have small : (immediateNames w.s (bs.map assignmentPat)).length ≤ declUnits decl := by
    have := List.length_filterMap_le patternName (bs.map assignmentPat)
    simp only [decl,declUnits,immediateNames,List.length_map] at this ⊢
    omega
  have held := active.grow big
  obtain ⟨u,put,after,state,bill'⟩ := held.commit ok room.2.2.1 read rfl small
  have away := afterDeclared held.members room.2.2.1 put
  have keep := HeldAt away (show zone.activeMask ids (.body zone.body) from .inr (.inl rfl))
  obtain ⟨next,cost⟩ := countAssigned after room.2.2.2
  refine ⟨_,next,state.grow {(Base.refl _) with },?_,?_,(content.grow big.toExtends).after keep,?_⟩
  · intro stack
    change raw.Tree.declare t zone.body node = .ok u at put
    unfold node at put
    simp [writeAssignment,get,size,make,put,numbered]
  · obtain ⟨vs,loc,match'⟩ := names'
    exact ⟨vs,away.patterns loc (by simp [onlySlot]),match'⟩
  rw [cost,bill',diff]

end

end RustM3.Driver
