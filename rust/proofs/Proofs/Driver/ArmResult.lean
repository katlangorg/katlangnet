import Proofs.Driver.PatternSite
import Proofs.Driver.Duplicate

/-! The warning uses the physical line of the precise earlier declaration. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar parser signatures

variable {w : SourceFile}

variable {x : Pat} {i j : Nat}

theorem lineFor (w : SourceFile) {i : Nat} (lt : i < w.s.page.words.length) :
    (w.s.word i).line.val = lineOf w.s (w.s.word i).span := by
  have atWord : ∀ j (h : j < w.s.page.words.length), w.s.page.words[j] = w.s.word j := by
    intro j h
    simp [Source.word,Layout.Page.word,List.getElem?_eq_getElem h]
  have first : w.s.page.words.find? (fun x => x.span.start == (w.s.word i).span.start) =
      some (w.s.word i) := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨by simp,i,lt,atWord i lt,?_⟩
    intro j before
    rw [atWord j (before.trans lt)]
    have ne : (w.s.word j).kind ≠ .EndOfFile :=
      fun bad => (Nat.not_le_of_lt (before.trans lt)) ((w.s.page.final j).mp bad)
    have diff : offset w j < offset w i :=
      (wordWidth w ne).trans_le (endBefore w before lt.le)
    have off : (w.s.word j).span.start ≠ (w.s.word i).span.start :=
      fun same => (Nat.ne_of_lt diff) (congrArg (fun x : Usize => x.val) same)
    simp [off]
  simp [lineOf,first]

end

/-! The new head and body acquire one branch and one entry of facts in parallel. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {a : Point}

variable {ps : List Pat}

variable {s : Source} {g : Group} {idx : Usize} {ids : List raw.Group} {names : ByName}
  {word : Word} {m : Parser} {zone : Zone} {items : Items}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {inner : raw.Body}

variable {last : Option Usize} {first : Usize}
variable {st : HeadStart} {fact : signatures.Facts}
variable {cs : raw.Clauses} {f : Family} {old : Option Group} {bad fresh : Bool}

variable {c : raw.Clause}

variable {line : Usize}

def newClause (st : HeadStart) (body : raw.Body) (h : Syntax.Head) : raw.Clause :=
  ⟨h.nameSpan,h.headSpan,h.whole,st.parameters,body,h.isPublic,h.marked,h.recovered⟩

def addClause (cs : raw.Clauses) (c : raw.Clause)
    (room : cs.branches.val.length < Usize.max) : raw.Clauses :=
  {cs with
    marker := cs.marker.or c.marker
    branches := Arena.snoc cs.branches c room}

def addFacts (f : Family) (fact : signatures.Facts)
    (room : f.facts.val.length < Usize.max) : Family :=
  {f with facts := Arena.snoc f.facts fact room}

theorem firstArmAt (old : Option Group) (head : Syntax.Head) (body : Syntax.Scope) :
    ∃ a, (allArms (oldArms old) head body)[0]? = some a ∧
      (Grammar.armHead a).nameSpan = firstSite old head := by
  cases old with
  | none => exact ⟨.mk head body,rfl,rfl⟩
  | some g => exact ⟨g.first,rfl,rfl⟩

theorem growArm (h : ReservedArm w zone m items ids names idx st ps fact bad fresh)
    (get : m.tree.groups.val[idx.val]? = some cs)
    (keyed : Keyed w.s (zone.activeMask ids) m.tree cs f (initialArms w st items)
      (initialPublic w st items) ps bad fresh)
    (content : Saved (zone.activeMask ids) m.tree (.body inner) (.scope body))
    (marker : Option source.Span) (last : Token) (room space) :
    let head := writtenHead w.s st ps marker bad last
    let clause := newClause st inner head
    Growing w (zone.activeMask ids) m idx (addClause cs clause room) (addFacts f fact space)
      (initialArms w st items) (initialPublic w st items) clause fact head body
      (w.s.word st.first.val).line (firstSite (familyFor w.s items (familyId w st)) head) := by
  let head := writtenHead w.s st ps marker bad last
  have fld : Field w.s (zone.activeMask ids) m.tree (newClause st inner head) fact (.mk head body) :=
    ⟨rfl,h.params,content,h.summary⟩
  refine ⟨zone.inScope h.own,Arena.written get _,firstArmAt _ _ _,fld,lineFor w h.bound,keyed.written,
    keyed.kind,?_,?_,keyed.keys.2 _ _ rfl rfl,keyed.leader⟩
  · rw [allArms,tagMore,←keyed.marker];rfl
  simp only [addClause,addFacts,Arena.list]
  exact keyed.stored.snoc fld

end

/-! The production close path reads both extents and commits the same raw branch. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {r : Mask} {p : Point} {v : Reader}

variable {ps : List Pat}

variable {s : Source} {idx : Usize} {word : Word} {m q : Parser}

open Machine (Steps dispatch)

variable {es : List Term}

variable {loc : source.Span} {inner : raw.Body} {rows : raw.Bundle}

variable {first : Usize}
variable {st : HeadStart} {fact : signatures.Facts}
variable {cs : raw.Clauses} {f : Family} {bad fresh : Bool} {previous : catalog.Catalog}

variable {c : raw.Clause} {token : Token}

variable {line : Usize}

def armSteps (st : HeadStart) (idx : raw.Group) (rows : raw.Bundle)
    (marker : Option source.Span) (bad fresh : Bool) (fact : signatures.Facts) (m : Parser) :=
  Parser.finish_clause m ⟨st,marker,idx,bad,fresh,fact,rows⟩

set_option maxHeartbeats 1400000 in
theorem armStep (before : Live w r p m) (placed : Placed w r m p rows es inner q)
    (loc : q.tree.groups.val[idx.val]? = some cs)
    (get : q.declarations.families.val[idx.val]? = some f)
    (issue : (if cs.public != st.public then
        Reader.error q.input (.Visibility (familyId w st)) (familyId w st) else .ok q.input) = .ok v)
    (marker : Option source.Span) (ps : List Pat) (fact : signatures.Facts)
    (bad fresh : Bool) (room space) (stack : Stack) :
    let head := writtenHead w.s st ps marker bad (w.s.previous p.index)
    let c := newClause st inner head
    armSteps st idx rows marker bad fresh fact {m with stack := stack} =
      commitArm {q with stack := stack} idx (addClause cs c room) (addFacts f fact space) v
        c fact (w.s.word st.first.val).line (Arena.fresh cs.branches) fresh := by
  let head := writtenHead w.s st ps marker bad (w.s.previous p.index)
  let c := newClause st inner head
  have ends : reader.through (familyId w st) (w.s.word st.close.val).span = .ok head.headSpan := by
    simp [reader.through,head,writtenHead,across,familyId]
  have add := Arena.append cs.branches c room
  have push := Arena.append f.facts fact space
  unfold familyId at issue ends
  dsimp only [c,head,newClause,writtenHead] at add ends
  simp at issue
  simp [armSteps,Parser.finish_clause,before.token,placed.run,placed.before,placed.token,ends,
    Fragment.clausesAt loc,issue,Fragment.writableGroup loc,Fragment.lookupFamily get,
    push,add]
  cases has : cs.marker <;> simp [addClause,addFacts,has,commitArm,arityCheck,reachCheck,
    newClause,writtenHead,Arena.fresh,installArm,patchGroup] <;>
    rcases f.catch with _|⟨params,ln⟩ <;> rfl

end

/-! Finishing either kind of insertion restores the row invariant. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {p a : Point} {v : Reader}

variable {s : Source} {idx : Usize} {ids : List raw.Group} {names : ByName} {b : Syntax.Arm}
  {m q : Parser} {zone : Zone} {items : Items}

open Machine (Steps dispatch)

variable {act : Judgement Items}

variable {id loc : source.Span}

variable {cs : raw.Clauses} {f : Family}

theorem finishInsertion
    (home : Home w zone m items ids names idx id)
    (h : Live w (zone.activeMask ids) p m)
    (at' : At w (zone.activeMask ids) m.tree a v) (move : Motion p a 2)
    {cs' : raw.Clauses} {f' : Family}
    (loc : m.tree.groups.val[idx.val]? = some cs')
    (get : m.declarations.families.val[idx.val]? = some f')
    (same : (Grammar.armHead b).nameSpan = id)
    (summary : Assembled w.s (zone.activeMask ids) m.tree cs f
      (oldArms (familyFor w.s items id) ++ [b])
      (oldPublic (Grammar.armHead b).isPublic (familyFor w.s items id))) :
    OnRow w zone (installArm m idx cs f v) a (insertArm w.s items b) ∧
    unitsFor (insertArm w.s items b) = unitsFor items + armUnits b ∧
    bill (installArm m idx cs f v) a ≤ bill m p+2 := by
  have act := zone.inScope home.own
  have live := patchLive (h.reading at' move.holes move.assignments) act loc summary.kind f
  have after := (home.grow (q := {m with input := v}) {(Base.refl m) with }).patch cs f
  have keep := alteredGroup m.tree idx cs act
  obtain ⟨state,cost⟩ := after.filled same
    ⟨cs,f,Arena.written loc _,Arena.written get _,summary.weaken keep (Preserves.refl _ _)⟩
  refine ⟨⟨ids,names,state,live⟩,cost,?_⟩
  rw [installArm,patchBill]
  exact move.bill m

structure Registered (w : SourceFile) (zone : Zone) (m : Parser) (p : Point) (items : Items)
    (b : Syntax.Arm) (q : Parser) (a : Point) : Prop where
  row : OnRow w zone q a (insertArm w.s items b)
  delta : unitsFor (insertArm w.s items b) = unitsFor items + armUnits b
  cost : bill q a ≤ bill m p+2
  motion : Motion p a 2

end

/-! Grouping preserves the first head, order, and both diagnostic decisions. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {p a : Point} {v z : Reader}

variable {ps : List Pat}

variable {s : Source} {more : List Group} {idx : Usize} {ids : List raw.Group} {names : ByName}
  {word : Word} {b : Syntax.Arm} {m q y : Parser} {zone : Zone} {items : Items}
  {xs : List Action}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

variable {es : List Term}

variable {loc : source.Span} {inner : raw.Body} {rows : raw.Bundle}

variable {first : Usize}
variable {st : HeadStart} {fact : signatures.Facts}
variable {cs : raw.Clauses} {f : Family} {old : Option Group} {bad fresh : Bool}
  {previous : catalog.Catalog}

variable {c : raw.Clause}

variable {line count : Usize}

set_option maxHeartbeats 1500000 in
theorem checkInsertion (before : Live w (zone.activeMask ids) p m)
    (placed : Placed w (zone.activeMask ids) m p rows es inner q)
    (h : ReservedArm w zone q items ids names idx st ps fact bad fresh)
    (space : Space w p 2) (room : familyUnits items.groups < Usize.max)
    (marker : Option source.Span) (xs : List Action) :
    let head := writtenHead w.s st ps marker bad (w.s.previous p.index)
    ∃ y a, Steps w.text m (.Body (clauseOp st marker idx bad fresh fact rows)::xs) y xs ∧
      Read w (priorChecks w.s (familyFor w.s items (familyId w st)) head) p a () ∧
      Registered w zone q p items (.mk head (bodyFor es)) y a := by
  let head := writtenHead w.s st ps marker bad (w.s.previous p.index)
  let c := newClause st inner head
  let old := familyFor w.s items (familyId w st)
  obtain ⟨cs,f,loc,get,keyed⟩ := h.found
  have fit : (initialArms w st items).length < Usize.max := h.armLimit.trans_lt room
  have room' := keyed.stored.length.1.trans_lt fit
  have space' := keyed.stored.length.2.trans_lt fit
  let more := addClause cs c room'
  let added := addFacts f fact space'
  let line := (w.s.word st.first.val).line
  obtain ⟨v,a,vis,read,active,move,_⟩ := placed.whenTrue (by unfold Space at space ⊢;omega)
    (cs.public != st.public) (.Visibility (familyId w st)) (familyId w st)
  have built := growArm h loc keyed placed.body marker (w.s.previous p.index) room' space'
  have count : (Arena.fresh cs.branches).val = (initialArms w st items).length :=
    (Arena.index _).trans keyed.stored.length.1
  obtain ⟨after,z,b,run,proof,ok,cost,summary⟩ :=
    commitKnown built active (move.space space (by decide)) keyed.reference keyed.keys.1 count
  have full : Motion p b 2 := move.trans cost
  obtain ⟨state,delta,price⟩ :=
    finishInsertion (b := .mk head (bodyFor es)) h.toHome placed.toLive ok full loc get rfl summary
  refine ⟨installArm q idx more after z,b,?_,?_,state,delta,price,full⟩
  · apply Steps.keep before.live
    intro stack _
    exact (armStep before placed loc get vis marker ps fact bad fresh room' space' stack).trans (run stack)
  rw [acrossGroup]
  rw [keyed.written] at read
  exact read.seq proof

end

/-! Register an entire family branch including its actual right hand side. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {u : raw.Tree} {p a : Point} {z : Reader}

variable {ps : List Pat} {i : Nat}

variable {s : Source} {more : List Group} {idx : Usize} {ids : List raw.Group} {names : ByName}
  {word : Word} {b : Syntax.Arm} {m q y : Parser} {zone : Zone} {items : Items}
  {xs : List Action}

open Machine (Steps dispatch)

variable {frame : Action} {es : List Term} {start : Parser}

variable {inner : raw.Body} {rows : raw.Bundle}

variable {last : Option Usize} {first : Usize} {d : Declarations}
variable {st : HeadStart} {k : catalog.Key} {fact : signatures.Facts}
variable {bad fresh : Bool} {previous : catalog.Catalog}

def registeredRule (w : SourceFile) (items : Items) (st : HeadStart) (ps : List Pat)
    (marker : Option source.Span) (bad : Bool) (es : List Term) (last : Token) : Judgement Items := do
  let h := writtenHead w.s st ps marker bad last
  priorChecks w.s (familyFor w.s items (familyId w st)) h
  pure (insertArm w.s items (.mk h (bodyFor es)))

theorem finishSplit (w : SourceFile) (items : Items) (st : HeadStart) (ps : List Pat)
    (marker : Option source.Span) (bad : Bool) :
    clauseFinish w.s items st ps marker bad = (do
      let es ← part (.slots .one)
      let last ← preceding w.s
      registeredRule w items st ps marker bad es last) := by
  unfold clauseFinish
  apply congrArg
  funext es
  apply congrArg
  funext last
  unfold registeredRule priorChecks familyFor familyId
  dsimp only [writtenHead]
  cases items.groups.find? (sameGroup w.s (w.s.word st.first.val).span) <;> rfl

theorem clauseLast
    (fit : Allows w m p xs (unitsFor items+pieces ps+360))
    (reserved : ReservedArm w zone q items ids names idx st ps fact bad fresh)
    (cost : bill q p ≤ bill m p+1)
    (done : RightHand w (zone.activeMask ids) q p rows y a es)
    (marker : Option source.Span) :
    Runs w y a (.Body (clauseOp st marker idx bad fresh fact rows)::rowAt zone items::xs)
      (registeredRule w items st ps marker bad es (w.s.previous a.index))
      (rowAt zone items::xs) (Appended w zone m p items ps) := by
  have move : Paid m p y a 98 (amounts es) := by
    have d := done.paid
    unfold Paid at d ⊢
    omega
  have budget : Allows w y a xs (unitsFor items+4) :=
    fit.after move done.forward done.limit (by omega)
  obtain ⟨inner,u,put⟩ := placeBody done.toLive done.rows
    (by unfold Allows bill at budget;omega) (by unfold Allows bill at budget;omega)
  have last := reserved.grow (done.toBase.trans put.base)
  obtain ⟨z,b,step,proof,got⟩ := checkInsertion done.toLive put last (budget.space (by omega))
    (by unfold Allows unitsFor at budget;omega) marker (rowAt zone items::xs)
  apply Runs.earlier _ step
  unfold registeredRule
  apply follows proof
  apply pureRun
  have end' := got.motion
  refine ⟨got.row,rfl,done.progress.trans end'.progress,done.filled.trans end'.filled,
    end'.opens.trans done.opensBack,end'.level.trans done.depthBack,?_⟩
  have more := end'.forward
  have price := got.cost
  have bc := put.cost
  have size := put.size
  have delta : unitsFor _ = unitsFor items + (6+(6+pieces ps+scopeAmount (bodyFor es))) := got.delta
  unfold Paid at move ⊢
  rw [delta]
  omega

theorem joinClause (slots : SlotLists w i) : JoinClause w i := by
  intro zone m items ids names p xs st ps k fact bad marker start frame lo header fit live call
  obtain ⟨q,idx,js,after,fresh,held,h,cost,eq⟩ := reserveArm header fit marker
  have budget : Allows w q p (rowAt zone items::xs) 99 := by
    unfold Allows at fit ⊢
    rw [List.length_cons];omega
  have step := oneRow slots lo h budget live (call.change eq)
  rw [finishSplit]
  apply step.seq
  intro y a es done
  apply follows (lastWord _ _)
  exact clauseLast fit held cost done marker

end

end RustM3.Driver
