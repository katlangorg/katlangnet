import Proofs.Driver.ScopeState
import Proofs.Driver.Simulation
import Proofs.Driver.RowEnd

/-! Live readers can allocate the two bundles, body and declaration table. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {r : Mask} {p : Point}

variable {x : Pat} {j : Nat}

variable {m : Parser} {items : Items}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

open Machine (inside container)

def isBlock (loc : Grammar.Place) := loc matches .braces

def emptyZone (h : Live w r p m) (room : Machine.Space m) (loc : Grammar.Place) : Zone :=
  ⟨r,m,loc,Arena.fresh (Machine.items m room).bundles,h.ownedSlots,h.groups,
    by simp [Machine.items,Arena.index,Arena.list]⟩

theorem baseInside (m : Parser) (room : Machine.Space m) (block : Bool) :
    Base m (inside m m.input block room) := by
  refine ⟨⟨fun _ _ h => h,?_,fun _ _ h => h,?_,fun _ _ h => h,fun _ _ h => h⟩,?_,fun _ _ h => h⟩
  · intro j x h
    have small := (List.getElem?_eq_some_iff.mp h).choose
    simp only [inside,container,Arena.addBody,Machine.items,Arena.list]
    rw [List.getElem?_append_left (by simp;omega),List.getElem?_append_left small,h]
  · intro j x h
    exact Arena.earlier h _ room.scope
  intro j x h
  exact Arena.earlier h _ room.table

theorem Live.insideZone (h : Live w r p m) (room : Machine.Space m) (loc : Grammar.Place) :
    Live w ((emptyZone h room loc).activeMask []) p
      (inside m m.input (isBlock loc) room) := by
  have preserve : Preserves r m.tree ((emptyZone h room loc).activeMask []) := by
    rintro k old (prior|rfl|rfl|rfl|⟨_,mem,_⟩)
    · exact prior
    all_goals first | contradiction | simp [existsAt,Zone.body,Zone.rows,emptyZone,Arena.index,Machine.items,Arena.list] at old
  suffices bound : ∀ k, (emptyZone h room loc).activeMask [] k →
      existsAt (container m room (isBlock loc)) k by
    have after := h.transport (supports (baseInside m room (isBlock loc)).toExtends r)
      preserve rfl bound
    exact ⟨after.toAt,h.numbers,h.holes,h.assignments,h.groups,after.cert,bound⟩
  rintro k (prior|rfl|rfl|rfl|⟨_,mem,_⟩)
  · have old := h.ownedSlots k prior
    cases k <;> simp [existsAt,container,Arena.addBody,Machine.items,Arena.list] at old ⊢ <;> omega
  all_goals first | contradiction | simp [existsAt,Zone.body,Zone.rows,emptyZone,Arena.index,container,
    Arena.addBody,Machine.items,Arena.list]

end

/-! The new table and both bundles start empty and consume four arena entries. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {r : Mask} {p : Point}

variable {m : Parser} {items : Items} {xs : List Action}

open Machine (Steps dispatch)

open Machine (inside container)

theorem initialState (h : Live w r p m) (room : Machine.Space m) (loc : Grammar.Place) :
    State w (emptyZone h room loc) (inside m m.input (isBlock loc) room)
      {} [] (fun _ => none) := by
  have small := room.bundles
  have second : (Machine.items m room).bundles.val.length < Usize.max := by
    simp [Machine.items,Arena.list];omega
  refine ⟨⟨baseInside m room (isBlock loc),⟨⟨?_⟩,?_,?_⟩,by simp [Zone.localGroups],.nil,.nil⟩,
    noLineup _,Machine.table,Arena.newest _ _ room.table,rfl,firstTable⟩
  · exact ⟨_,Arena.newest m.tree.bodies
      (Arena.vacant (Arena.fresh m.tree.bundles)
        (Arena.fresh (Machine.items m room).bundles) (isBlock loc)) room.scope,
        rfl,rfl,rfl,fun _ _ => .decls_nil⟩
  · exact ⟨_,Arena.newest _ (alloc.vec.Vec.new raw.Node) second,fun _ _ => .rows_nil⟩
  exact ⟨_,Arena.earlier (Arena.newest m.tree.bundles (alloc.vec.Vec.new raw.Node) (by omega))
    _ second,fun _ _ => .rows_nil⟩

theorem startingRow (h : Live w r p m) (room : Machine.Space m) (loc : Grammar.Place) :
    OnRow w (emptyZone h room loc) (inside m m.input (isBlock loc) room) p {} :=
  ⟨_,_,initialState h room loc,h.insideZone room loc⟩

theorem entryPrice (room : Machine.Space m) (block : Bool) :
    bill (inside m m.input block room) p = bill m p + 4 := by
  simp [inside,container,Arena.addBody,Machine.items,Machine.extend,Arena.list,bill]
  omega

theorem firstAllows {fee : Nat} (budget : Allows w m p xs fee) (ok : 192 ≤ fee)
    (room : Machine.Space m) (block : Bool) :
    Allows w (inside m m.input block room) p xs (unitsFor {} + 188) := by
  unfold Allows at budget ⊢
  rw [entryPrice]
  rw [show unitsFor {} = 0 from rfl]
  omega

end

/-! All grammar obligations reduce to the derivation for the initial live frame. Every preflight hypothesis follows from its result and the checked platform bound. -/

section

open diagnostics lexer reader Grammar

variable {w : SourceFile} {r : Mask} {a : Point}

open Machine

def rootMask (k : Slot) : Prop :=
  k = .body 0#usize ∨ k = .items 0#usize ∨ k = .items 1#usize

theorem started (w : SourceFile) : Live w rootMask {} w.initial := by
  refine ⟨entry w _,rfl,?_,?_,?_,?_,?_⟩
  all_goals rw [w.start.allocated]
  · rfl
  · rfl
  · rfl
  · intro i g pos
    simp [Machine.root,setup,rootTree,Machine.output,Arena.addBody,blank] at pos
  rintro k (rfl|rfl|rfl) <;>
    simp [existsAt,Machine.root,setup,rootTree,Machine.output,Arena.addBody,Arena.list,blank]

structure CompleteFile (w : SourceFile) (q : Parser) (a : Point) (root : Syntax.Scope) : Prop where
  endOfFile : a.index = w.s.page.words.length
  closed : a.expected = []
  level : a.nesting = 0
  active : Live w (fun _ => False) a q
  tree : Reads q.tree (.body 0#usize) (.scope root)
  work : Paid w.initial {} q a 1000 (1 + scopeAmount root)

def Program (w : SourceFile) :=
  Runs w w.initial {} [Machine.start] (syntaxRules w.s (.scope .file {})) [] (CompleteFile w)

theorem document (w : SourceFile) (h : Program w) :
    Depth.FileResult w.s w.initial w.ds w.cap w.text := by
  cases h with
  | @halt q a xs r run proof bad nums =>
    obtain ⟨st,_,drive⟩ := run.stopped w.start.frames bad.dead
    obtain ⟨log,reports,held⟩ := bad.history
    refine ⟨stopped a,Depth.make q q.input.notes none,?_,⟨_,proof,rfl,bad.bad⟩,
      congrArg layout.Tape.tokens bad.tape,nums,trivial,bad.first,rfl,log,reports.get,held⟩
    simp [Parser.complete,drive,bad.dead,core.option.Option.is_some,Depth.make]
  | @done q a root run proof e =>
    obtain ⟨log,reports,held⟩ := e.active.history
    apply Depth.completed proof e.endOfFile e.closed e.level
      ⟨e.active.tape,e.active.numbers,e.active.first,reports.get,held,e.active.real,e.active.clock⟩
      e.active.live w.start.frames run e.tree e.active.cert.anchors
    have budget := initialBudget w
    have used := e.work
    have n := e.endOfFile
    have bound := mark_bound a
    unfold Allows at budget
    unfold Paid at used
    simp only [scopeAmount,bill,List.length_nil,Nat.sub_zero,n,positionOf,show mark none = 0 from rfl, Nat.add_zero] at used budget
    rw [List.length_append,reports.get.length_eq,weightedPaths,branch,route,List.length_cons,countRoutes]
    omega

theorem whole (h : ∀ w : SourceFile, Program w) : Total language :=
  allFiles fun text cap policy s m ds ready =>
    document ⟨text,cap,policy,s,m,ds,ready⟩ (h _)

end

/-! The initial reader and empty file are an instance of ordinary scope allocation. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile}

variable {i : Nat}

variable {g : Group}

open Machine (Steps dispatch)

open Machine (inside blank noneDeclared)

def beforeFile (w : SourceFile) :=
  {w.initial with tree := blank,declarations := noneDeclared}

theorem beforeFileLive (w : SourceFile) :
    Live w (fun _ => False) {} (beforeFile w) := by
  have h := started w
  refine ⟨⟨h.toCursor,⟨?_,h.first,h.count⟩,h.live⟩,rfl,rfl,rfl,rfl,?_,fun _ impossible => impossible.elim⟩
  · obtain ⟨log,msgs,ret⟩ := h.history
    have empty : log = [] := List.eq_nil_of_length_eq_zero msgs.get.length_eq
    subst log
    exact ⟨[],fun _ _ => .nil,ret⟩
  intro i g get
  simp [beforeFile,blank] at get

theorem beforeFileRoom (w : SourceFile) : Machine.Space (beforeFile w) := by
  have enough := platform
  constructor <;> simp [beforeFile,blank,noneDeclared] <;> omega

theorem fileInside (w : SourceFile) :
    inside (beforeFile w) (beforeFile w).input false (beforeFileRoom w) = w.initial := by
  let zero : noneDeclared.tables.val.length < Usize.max := (beforeFileRoom w).table
  change {w.initial with tree := Machine.rootTree,declarations := Machine.extend noneDeclared zero} =
    w.initial
  rw [w.start.allocated]
  rfl

def fileZone (w : SourceFile) := emptyZone (beforeFileLive w) (beforeFileRoom w) .file

theorem fileState (w : SourceFile) : OnRow w (fileZone w) w.initial {} {} := by
  have h : OnRow w (fileZone w)
      (inside (beforeFile w) (beforeFile w).input false (beforeFileRoom w)) {} {} :=
    startingRow (beforeFileLive w) (beforeFileRoom w) .file
  rw [fileInside] at h
  exact h

end

/-! Reduce parsing at the root and inside delimiters to the common row rule. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {i : Nat}

variable {s : Source} {m q : Parser} {xs : List Action}

variable {body : Syntax.Scope}

open Machine (Steps dispatch)

open Machine (inside localScope)

theorem scopesRule (rows : Rows w i) : Scopes w i := by
  intro r p m xs block lo h budget room
  have move := rows lo (startingRow h room (place block))
    (firstAllows budget (by decide) room _)
  have combined : Runs w (inside m m.input (isBlock (place block)) room) p
      (rowAt (emptyZone h room (place block)) {}::xs)
      (Grammar.scope w.s (place block) {}) xs (Scoped w r m p block) := by
    apply move.map
    intro q a body done
    refine ⟨done.toTrip,done.result,done.block.trans ?_,?_⟩
    · cases block <;> rfl
    have paid := done.paid
    unfold Paid at paid ⊢
    rw [entryPrice] at paid
    have cost : unitsFor {} = 0 := rfl
    rw [cost] at paid
    omega
  apply Runs.child
  cases block <;> exact combined

theorem programOf (rows : Rows w 0) : Program w := by
  have allows : Allows w w.initial {} [] (unitsFor {} + 188) :=
    (initialBudget w).small (by have eq : unitsFor {} = 0 := rfl;rw [eq];simp)
  have move := rows (Nat.zero_le _) (fileState w) allows
  apply move.map
  intro q a body done
  refine ⟨done.ended rfl,done.opensBack,done.depthBack,done.toLive,done.result.saved.read,?_⟩
  have paid := done.paid
  unfold Paid at paid ⊢
  have cost : unitsFor {} = 0 := rfl
  rw [cost] at paid
  omega

end

end RustM3.Driver
