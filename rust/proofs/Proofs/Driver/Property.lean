import Proofs.Driver.Bodies

/-! Each target is registered before its right hand side is attached. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {t : raw.Tree} {p a : Point}

variable {x : Pat} {i : Nat}

variable {s : Source} {gs : List Group} {ids : List raw.Group} {names : ByName} {m q : Parser}
  {ds : List Syntax.Declaration} {zone : Zone} {items : Items}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {os es : List Term}

variable {rows : raw.Bundle}

variable {st : Table} {d : Declarations} {late : List Word}

theorem Work.table (h : Work w zone m ids gs os es ds)
    (changed : TableWrite m.declarations zone.table d) :
    Work w zone {m with declarations := d} ids gs os es ds := by
  refine ⟨changed.base h.toBase (by simp [Zone.table,Arena.index]),h.toLinesAt,h.fresh,
    h.distinct,h.pending.retain (Holds.now _ _) (Preserves.refl _ _) (fun _ _ _ a => a) ?_⟩
  intro i _ x pos
  simp only [changed.families]
  exact pos

/-- While parsing a right hand side the name is present in the
scope table but does not yet have a corresponding declaration. -/
structure Awaiting (w : SourceFile) (zone : Zone) (m : Parser)
    (items : Items) (ids : List raw.Group) (names : ByName) (late : List Word) : Prop
    extends Work w zone m ids items.groups items.opens items.rows items.declarations where
  aligned : Lineup w.s ids items.groups names
  active : ∃ st, m.declarations.tables.val[zone.table.val]? = some st ∧ st.order.val = ids ∧
    Registry st (properties w.s items.declarations ++ late) names
      (limitFor items.declarations items.groups + late.length)

theorem Awaiting.grow (h : Awaiting w zone m items ids names late) (base : Base m q) :
    Awaiting w zone q items ids names late := by
  obtain ⟨st,pos,order,reg⟩ := h.active
  exact ⟨h.toWork.grow base,h.aligned,st,base.tables pos,order,reg⟩

theorem State.awaiting (h : State w zone m items ids names) :
    Awaiting w zone m items ids names [] := by
  obtain ⟨st,pos,order,reg⟩ := h.activeTable
  exact ⟨h.toWork,h.aligned,st,pos,order,by simpa using reg⟩

theorem Awaiting.commit (h : Awaiting w zone m items ids names late)
    (live : Live w (zone.activeMask ids) p m)
    (room : declaredUnits items.declarations < Usize.max)
    {x : raw.Declaration} {decl : Syntax.Declaration}
    (read : Saved (zone.activeMask ids) m.tree (.declaration x) (.declaration decl))
    (ok : published w.s decl = late) (bound : late.length ≤ declUnits decl) :
    ∃ t, raw.Tree.declare m.tree zone.body x = .ok t ∧
      Live w (zone.activeMask ids) p {m with tree := t} ∧
      State w zone {m with tree := t} {items with declarations := items.declarations++[decl]} ids names ∧
      bill {m with tree := t} p = bill m p := by
  obtain ⟨t,run,after,work,bill⟩ := h.toWork.add live room read
  obtain ⟨st,pos,order,reg⟩ := h.active
  refine ⟨t,run,after,⟨work,h.aligned,st,pos,order,?_⟩,bill⟩
  simp only [moreProperties,ok]
  apply reg.enlarge
  unfold limitFor
  rw [declaredMore]
  omega

end

/-! End a property by preserving the block or using every written output row. -/

section

variable {w : SourceFile} {t : raw.Tree} {p a : Point} {z : Reader}

variable {x : Pat}

variable {s : Source} {ids : List raw.Group} {names : ByName} {b : Syntax.Arm} {m q y : Parser}
  {zone : Zone} {items : Items} {xs : List Action}

variable {next : Items} {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {es : List Term}

variable {id : source.Span} {pub : Bool} {rows : raw.Bundle}

def publishing (w : SourceFile) (zone : Zone) (m : Parser)
    (id : source.Span) (pub : Bool) (marker : Option source.Span) (rows : raw.Bundle) :
    Result Parser := do
  let (body,next) ← Parser.output_body m rows
  let (x,tag) ← markerOf w next body id marker
  let t ← raw.Tree.declare x.tree zone.body (.Property id body pub tag)
  .ok {x with tree := t}

theorem propertyStep (w : SourceFile) (zone : Zone) (m : Parser) (id : source.Span)
    (pub : Bool) (marker : Option source.Span) (rows : raw.Bundle) :
    dispatch w.text m (.Body (.Property zone.body id pub marker rows)) =
      publishing w zone m id pub marker rows := by
  cases marker <;>
    simp only [dispatch,Parser.parse_body,Parser.property,publishing,markerOf,verifyMark,
      rejectMark,Aeneas.Std.bind_assoc,bind_ok]
  rfl

structure Published (w : SourceFile) (zone : Zone) (m : Parser) (p : Point) (items : Items)
    (q : Parser) (a : Point) (result : Items) : Prop where
  ready : OnRow w zone q a result
  same : rowAt zone items = rowAt zone result
  move : Motion p a 1
  price : bill q a ≤ bill m p + 3

def adding (items : Items) (id : source.Span) (pub : Bool) (rows : List Term)
    (tag : Option source.Span) :=
  {items with declarations := items.declarations ++ [Syntax.Declaration.single id (bodyFor rows) pub tag]}

theorem finishProperty (live : Live w (zone.activeMask ids) p m)
    (state : Awaiting w zone m items ids names [w.s.spelling id])
    (read : Saved (zone.activeMask ids) m.tree (.bundle rows) (.rows es))
    (fit : Allows w m p xs (unitsFor items+4))
    (pub : Bool) (marker : Option source.Span) :
    ∃ q a tag, Steps w.text m (.Body (.Property zone.body id pub marker rows)::xs) q xs ∧
      Read w (acceptedMark w.s id (bodyFor es) marker) p a tag ∧
      Published w zone m p items q a (adding items id pub es tag) ∧
      unitsFor (adding items id pub es tag) ≤ unitsFor items + amounts es + 2 := by
  have space : m.tree.bodies.val.length < Usize.max ∧ m.tree.bundles.val.length < Usize.max ∧
      declaredUnits items.declarations < Usize.max := by unfold Allows bill unitsFor at fit;omega
  obtain ⟨b,y,right⟩ := placeBody live read space.1 space.2.1
  obtain ⟨z,a,tag,check,seen,ok,move⟩ := decideMarker right.toLive right.body.read
    (fit.space (by omega)) id marker
  have active := right.toLive.reading ok move.holes move.assignments
  have kept : Awaiting w zone {y with input := z} items ids names [w.s.spelling id] :=
    state.grow {right.base with }
  have property : Saved (zone.activeMask ids) y.tree
      (.declaration (.Property id b pub tag)) (.declaration (.single id (bodyFor es) pub tag)) :=
    fun _ hold => .property (right.body hold)
  obtain ⟨t,put,after,next,cost⟩ := kept.commit active space.2.2 property rfl (by simp [declUnits];omega)
  refine ⟨_,a,tag,?_,seen,⟨⟨ids,names,next,after⟩,rfl,move,?_⟩,?_⟩
  · apply Steps.keep live.live
    intro stack _
    change raw.Tree.declare y.tree zone.body (.Property id b pub tag) = .ok t at put
    simp [propertyStep,publishing,right.run,check,put]
  · rw [cost]
    have := right.cost
    have := move.bill y
    change bill y a ≤ _
    omega
  have := right.size
  simp only [unitsFor,adding,declaredMore,declUnits]
  omega

end

/-! A named declaration actually has an identifier and the required same-line terminator. -/

section

variable {w : SourceFile} {a : Point}

variable {x : Pat} {i j : Nat}

variable {s : Source} {word : Word} {b : Syntax.Arm} {y : Parser}

open Machine (Steps dispatch)

open Layout (Role)

theorem takenStars (s : Source) (i j : Nat) (room : j ≤ s.page.words.length)
    (lo : i ≤ j) (yes : ∀ k, i ≤ k → k < j → (s.word k).kind = .Star)
    (stop : (s.word j).kind ≠ .Star) : i + starCount s i = j := by
  by_cases lt : i < j
  · have first : isStar s i = true := by simp [isStar,yes i le_rfl lt]
    have after := takenStars s (i+1) j room lt
      (fun k a b => yes k (by omega) b) stop
    rw [starCount,runMore (lt.trans_le room) first]
    unfold starCount at after;omega
  have eq := Nat.le_antisymm lo (Nat.le_of_not_gt lt)
  subst i
  have false' : isStar s j = false := by simp [isStar,stop]
  rw [starCount,runStop false',Nat.add_zero]
termination_by j-i
decreasing_by omega

def NameUse (s : Source) (i : Nat) : Option Usize → Prop
  | none => (s.word (i+1+starCount s (i+1))).kind = .Equals
  | some stop => Layout.Clause s.page i stop.val

theorem calledName {i : Nat} {h : layout.Head} {last : Option Usize}
    (role : Role w.s.page i h) (label : h = nameLabel false last) :
    (w.s.word i).kind = .Identifier ∧ NameUse w.s i last := by
  cases role with
  | @identifier k j suffix close named after _ opt =>
    have cases' : (w.s.page.word k.val).kind = .Identifier ∨
        Layout.boolean (w.s.page.word k.val).kind = true := by
      rcases named with x|x|x <;> simp [x,Layout.boolean]
    unfold Layout.nameRole at label
    split at label
    · rename_i eq
      split at label
      · cases last <;> contradiction
      rename_i not'
      have word := cases'.resolve_right not'
      cases last with
      | some _ => contradiction
      | none =>
        have end' : (w.s.word j).kind = .Equals := eq.1
        have run := takenStars w.s (k.val+1) j after.2.1 after.1
          (fun n lo lt => (after.2.2.1 n lo lt).1) (by simp [end'])
        exact ⟨word,by simp [NameUse,run,end']⟩
    split at label
    · cases last <;> contradiction
    cases close with
    | none => cases last <;> contradiction
    | some x =>
      simp only [Layout.clauseLabel] at label
      split at label
      · cases last <;> contradiction
      rename_i not'
      cases last with
      | none => contradiction
      | some y =>
        have eq : x = y := by simpa [nameLabel] using label
        exact ⟨cases'.resolve_right not',opt.1 y (by rw [eq])⟩
  | @exposed i suffix _ _ =>
    cases last <;> cases suffix <;> simp [nameLabel,Layout.published] at label <;>
      split_ifs at label
  | grace _ _ | collector _ _ => split at label <;> cases last <;> contradiction
  | _ => cases last <;> contradiction

theorem publicName {i : Nat} {h : layout.Head} {last : Option Usize}
    (role : Role w.s.page i h) (label : h = nameLabel true last) :
    (w.s.word i).kind = .KeywordPublic ∧ w.s.label (i+1) = nameLabel false last := by
  cases role with
  | @exposed i suffix token role =>
    refine ⟨token,?_⟩
    rw [←Grammar.labelUnique role (roleAt w _) rfl]
    cases last <;> cases suffix <;> simp [nameLabel,Layout.published] at label ⊢ <;>
      split_ifs at label
    simpa using label
  | @identifier k j suffix close _ _ _ _ =>
    cases last <;> cases close <;>
      simp only [Layout.nameRole,Layout.clauseLabel,nameLabel] at label <;>
      split_ifs at label
  | grace _ _ | collector _ _ => split at label <;> cases last <;> contradiction
  | _ => cases last <;> contradiction

end

end RustM3.Driver
