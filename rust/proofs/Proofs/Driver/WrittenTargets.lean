import Proofs.Driver.TargetRepair

/-! An assignment warning requires a whole line with no syntax repair. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.assignments

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v : Reader}

variable {x : Pat}

variable {s : Source} {word : Word} {m y : Parser} {ds : List Syntax.Declaration}

open Machine (Steps dispatch)

variable {start : Parser}

variable {op : Assignment}

variable {n count : Usize}

def startOfLine (s : Source) (p : Point) :=
  p.index == 0 || !s.same p.index || (s.previous p.index).kind == .LBrace

def atBreak (v : Reader) : Result Bool := do
  if v.at = 0#usize then .ok true
  else
    let same ← Reader.same_line v
    if same then
      let prev ← Reader.prev v
      Token.is prev .LBrace
    else .ok true

theorem Cursor.atBreak (h : Cursor w p v) :
    Driver.atBreak v = .ok (startOfLine w.s p) := by
  by_cases zero : p.index = 0
  · simp [Driver.atBreak,startOfLine,eqval,h.clock,zero]
  cases same : w.s.same p.index <;>
    simp [Driver.atBreak,startOfLine,h.clock,zero,h.line,same,h.previous,Layout.sameKind]
  exact Bool.eq_iff_iff.mpr (by simp [zero])

structure OnAssignment (w : SourceFile) (op : Assignment) (p : Point) (before : Nat) : Prop where
  begins : op.begins = startOfLine w.s p
  code : op.errors.val = w.ds.countP errorBit + p.errors
  used : op.fill = p.used
  number : op.literals.val = before

theorem sameFill (x y : Option source.Offset) : same_fill x y = .ok (x == y) := by
  cases x <;> cases y <;> simp [same_fill]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem checkWritten {before : Nat} (h : At w r m.tree a m.input)
    (start : OnAssignment w op p before) :
    Parser.as_written m op = .ok (original w.s p a before) := by
  obtain ⟨n,step,eq⟩ := h.recovery
  have visible : op.errors = n ↔ p.errors = a.errors := by simp [eqval,start.code,eq]
  have lit : op.literals = m.input.recovered_literals ↔ a.literals = before := by
    simp [eqval,h.literal,start.number,eq_comm]
  rw [Parser.as_written,h.current,bind_ok]
  simp only [original,show (p.index == 0 || !w.s.same p.index || (w.s.previous p.index).kind == .LBrace) = startOfLine w.s p from rfl,←start.begins]
  cases begin' : op.begins
  · simp
  by_cases same : p.errors = a.errors
  · by_cases filled : p.used = a.used
    · by_cases count : a.literals = before
      · cases sameLine : w.s.same a.index <;>
          by_cases eof : (w.s.word a.index).kind = .EndOfFile <;>
          simp [step,visible,same,start.used,h.standIn,sameFill,filled,lit,count,
            Layout.sameKind,eof,h.line,sameLine,h.owes]
      simp [step,same,start.used,h.standIn,sameFill,filled,lit,count]
    simp [step,same,start.used,h.standIn,sameFill,filled]
  simp [step,visible,same]

end

/-! A duplicate report tests all earlier targets at the same scope. -/

section

variable {w : SourceFile}

variable {x : Pat} {i : Nat}

variable {s : Source} {g : Group} {b : Syntax.Arm} {items : Items}

open Machine (Steps dispatch)

variable {start : Parser}

variable {id loc : source.Span}

variable {bs cs : List raw.Binding} {e : Point}

variable {prior : List raw.Binding}

def writtenNames (bs : List raw.Binding) := bs.map raw.Binding.name
def assignedWords (s : Source) (bs : List raw.Binding) := (writtenNames bs).map s.spelling

theorem assignmentNames (bs : List raw.Binding) :
    (bs.map assignmentPat).filterMap patternName = writtenNames bs := by
  induction bs <;> simp [writtenNames,assignmentPat,patternName, *]

theorem assignedAppend (s : Source) (bs cs : List raw.Binding) :
    assignedWords s (bs++cs) = assignedWords s bs ++ assignedWords s cs := by
  simp [assignedWords,writtenNames]

theorem assignedSize (s : Source) (bs : List raw.Binding) :
    (assignedWords s bs).length = bs.length := by simp [assignedWords,writtenNames]

theorem adjustedNames (s : Source) (bs : List raw.Binding) :
    immediateNames s (repair false false (bs.map assignmentPat)) = assignedWords s bs := by
  rw [←fixedTargets,immediateNames,assignmentNames,writtenNames,fixedNames]
  rfl

theorem allAdjusted (h : ∀ b ∈ bs, insideText w b) :
    ∀ b ∈ fixBindings false bs, insideText w b := by
  intro b mem
  have item := List.mem_map_of_mem (f := raw.Binding.name) mem
  rw [fixedNames] at item
  obtain ⟨x,yes,e⟩ := List.mem_map.mp item
  unfold insideText
  rw [←e]
  exact h x yes

def already (s : Source) (items : Items) (late : List Word) (id : source.Span) : Bool :=
  declared s items.declarations id || items.groups.any (sameGroup s id) ||
    decide (s.spelling id ∈ late)

def targetClash (s : Source) (items : Items) (late : List Word) (id : source.Span) :=
  if already s items late id then [Grammar.report (.Duplicate id) id] else []

def moreClashes (s : Source) (items : Items) (prior bs : List raw.Binding) :=
  ((writtenNames bs).zipIdx prior.length).filterMap fun (id,i) =>
    if declared s items.declarations id || items.groups.any (sameGroup s id) ||
        ((writtenNames (prior++bs)).take i).any (fun loc => decide (s.spelling id = s.spelling loc)) then
      some (Grammar.report (.Duplicate id) id)
    else none

theorem clashCons (s : Source) (items : Items) (prior bs : List raw.Binding) (b : raw.Binding) :
    moreClashes s items prior (b::bs) =
      targetClash s items (assignedWords s prior) b.name ++ moreClashes s items (prior++[b]) bs := by
  have start : (writtenNames (prior++b::bs)).take prior.length = writtenNames prior := by
    unfold writtenNames
    rw [←List.map_take,List.take_left]
  have earlier : (writtenNames prior).any (fun loc => decide (s.spelling b.name = s.spelling loc)) =
      decide (s.spelling b.name ∈ assignedWords s prior) := by
    apply Bool.eq_iff_iff.mpr
    simp only [assignedWords,List.any_eq_true,decide_eq_true_iff,List.mem_map]
    exact ⟨fun ⟨x,h,g⟩ => ⟨x,h,g.symm⟩,fun ⟨x,h,g⟩ => ⟨x,h,g.symm⟩⟩
  unfold moreClashes
  rw [show writtenNames (b::bs) = b.name::writtenNames bs from rfl,
    List.zipIdx_cons,List.filterMap_cons]
  simp only [targetClash,already,start,earlier,List.length_append,List.length_singleton,
    List.append_assoc,List.singleton_append]
  by_cases hit : already s items (assignedWords s prior) b.name = true <;>
    unfold already at hit <;> simp only [hit,↓reduceIte] <;> rfl

theorem clashBound (s : Source) (items : Items) (prior bs : List raw.Binding) :
    (moreClashes s items prior bs).length ≤ bs.length :=
  (List.length_filterMap_le _ _).trans (by simp [writtenNames])

end

/-! Name uniqueness in an assignment is independent of name conflicts with the enclosing declarations. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v z : Reader}

variable {x : Pat} {i : Nat}

variable {s : Source} {ids : List raw.Group} {names : ByName} {word : Word} {items : Items}

variable {next : Items}

open Machine (Steps dispatch)

variable {start : Parser}

variable {id : source.Span}

variable {k : raw.Patterns} {c : Point}

variable {seen : Bool}

variable {catalogue : catalog.Catalog} {late : List Word}

def KnownNames (catalogue : catalog.Catalog) (late : List Word) : Prop :=
  ∃ ns, Named catalogue ns ∧ ns.length ≤ late.length ∧ ∀ x, x ∈ ns ↔ x ∈ late

def uniqueNames (late : List Word) := decide late.Nodup

theorem KnownNames.put {key : catalog.Key}
    (h : KnownNames catalogue late) (keyed : catalog.Key.name w.text id = .ok key)
    (ord : id.start.val ≤ id.end.val) (cap : id.end.val ≤ w.text.val.length)
    (room : late.length < Usize.max) :
    let word := w.s.spelling id
    ∃ uid c fresh,
      catalog.Catalog.intern catalogue key = .ok ((uid,fresh),c) ∧
      (uniqueNames late && fresh) = uniqueNames (late++[word]) ∧ KnownNames c (late++[word]) := by
  obtain ⟨ns,ok,bound,mem⟩ := h
  obtain ⟨k,i,c,get,step,_,next⟩ := ok.register w ord cap (bound.trans_lt room)
  rw [keyed] at get
  have same : key = k := by simpa using get
  subst k
  let word := w.s.spelling id
  refine ⟨_,_,_,step,?_,_,next,?_,?_⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [uniqueNames,Bool.and_eq_true,decide_eq_true_iff,mem]
    constructor
    · exact fun ⟨good,fresh⟩ => appendNew good fresh
    intro good
    have facts := List.nodup_append.mp good
    exact ⟨facts.1,fun present => facts.2.2 _ present _ (by simp) rfl⟩
  · unfold introduce
    split <;> simp <;> omega
  intro x
  unfold introduce
  split
  · rename_i seen
    simp only [mem,List.mem_append,List.mem_singleton]
    exact ⟨Or.inl,fun h => h.elim (fun h => h) (by rintro rfl;exact (mem _).mp seen)⟩
  simp [mem]

theorem pendingConflict (aligned : Lineup s ids items.groups names)
    (late : List Word) (id : source.Span) :
    let sym := slotFor (properties s items.declarations ++ late) names (s.spelling id)
    (sym.property || sym.group.isSome) = already s items late id := by
  simp [slotFor,already,declaresName,aligned.present,Bool.or_left_comm,Bool.or_comm]

theorem inputConflict (h : At w r t p v) (room : Space w p) (late : List Word)
    (items : Items) (id : source.Span) :
    ∃ z, (if already w.s items late id then Reader.error v (.Duplicate id) id else .ok v) =
        Result.ok z ∧ At w r t (logged p (targetClash w.s items late id)) z := by
  unfold targetClash
  split
  · obtain ⟨_,step,after⟩ := h.issue room (.Duplicate id) id
    exact ⟨_,step,after⟩
  exact ⟨v,rfl,by simpa [logged]⟩

end

/-! One target reserves one property slot with its exact duplicate diagnostic. -/

section

variable {w : SourceFile} {v : Reader}

variable {s : Source} {ids : List raw.Group} {names : ByName} {m : Parser}
  {ds : List Syntax.Declaration} {zone : Zone} {items : Items}

open Machine (Steps dispatch)

variable {id : source.Span}

variable {a' : raw.Binding} {k : raw.Patterns}

variable {n count : Usize} {prior : List raw.Binding}

variable {st : Table} {key : catalog.Key} {addr uid : Usize} {d' : Declarations}
  {back : Symbol → Declarations} {late : List Word} {cat cat' : catalog.Catalog}

def addTo (w : SourceFile) (zone : Zone) (k : raw.Patterns) (m : Parser)
    (cat : catalog.Catalog) (late : List Word) (n : Usize) :=
  Parser.add_targets_loop m w.text zone.table k cat (uniqueNames late) n

def filledSymbol (s : Source) (ds : List Syntax.Declaration) (late : List Word)
    (names : ByName) (id : source.Span) :=
  {slotFor (properties s ds ++ late) names (s.spelling id) with property := true}

set_option maxHeartbeats 1300000 in
theorem updateTarget
    (live : Awaiting w zone m items ids names late)
    (checked : CheckedSlot w m.declarations zone.table st (properties w.s items.declarations ++ late)
      names (limitFor items.declarations items.groups + late.length) a'.name key addr d' back)
    (stored : raw.Tree.arity m.tree k = .ok count)
    (target : Tree.binding_at m.tree k n = .ok a') (lt : n.val < count.val)
    {fresh : Bool}
    (enter : catalog.Catalog.intern cat key = .ok ((uid,fresh),cat'))
    (result : (uniqueNames late && fresh) = uniqueNames (late++[w.s.spelling a'.name]))
    (report : (if already w.s items late a'.name then Reader.error m.input (.Duplicate a'.name) a'.name
      else .ok m.input) = .ok v)
    (stack : Stack) :
    addTo w zone k {m with stack := stack} cat late n =
      addTo w zone k {m with
        input := v
        declarations := back (filledSymbol w.s items.declarations late names a'.name),stack := stack}
        cat' (late++[w.s.spelling a'.name]) (Layout.inc n) := by
  let slot := slotFor (properties w.s items.declarations ++ late) names (w.s.spelling a'.name)
  rw [←pendingConflict live.aligned] at report
  change (if slot.property || slot.group.isSome then Reader.error m.input (.Duplicate a'.name) a'.name else .ok m.input) = .ok v at report
  have get : Declarations.slot d' zone.table addr = .ok (slot,back) := checked.get
  unfold addTo
  rw [Parser.add_targets_loop]
  simp [stored,lt,target,checked.key,enter,checked.run,get]
  change _ = Parser.add_targets_loop {m with input := v, declarations := back {slot with property := true}, stack := stack} _ _ _ _ _ _
  cases here : slot.property <;> cases prior : slot.group <;>
    simp [here,prior] at report ⊢ <;>
    simp [report,lift,Layout.inc,result]

end

end RustM3.Driver
