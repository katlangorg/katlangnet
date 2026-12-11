import KatLangArityLaws.AliasBindingCellStateTransport
import KatLangArityLaws.RuntimeAliasGuards

open KatLang

/-!
# Typed alias binding-cell keys: executable checks (ledger E-36)

Concrete evidence for `AliasBindingCellKeyCorrespondence.lean` and `AliasBindingCellStateTransport.lean`:

1. keys of identified and declaration-less aliases, exported and local-only, under host, component and
   activated levels, in several access contexts and states: the typed key writes the frozen key, and the
   two make the same equality decision for every pair;
2. former strings: malformed texts stay raw, valid texts read back as structured keys, every string
   round-trips;
3. former tables with duplicate and malformed rows: order, addresses and the first match;
4. the frozen installation over concrete former states — a hit behind a malformed row and a duplicate, a
   miss beside malformed rows, the value view and a parameter row — against the current definitions
   through the translation;
5. a detached reader of a recorded cell, refused or admitted through the former table;
6. whole programs: every row production records is structured and unique, and reads back as its text.
-/

namespace KatLang.AliasBindingCellKeyCorrespondenceGuards

open KatLang.AliasBindingCellKeyCorrespondence
open KatLang.AliasBindingCellStateTransport
open KatLang.AlgorithmProjectionGuards (callN)

/-! ## 1. Keys -/

def isRaw : AliasBindingCellKey → Bool
  | .raw .. => true
  | .key _ => false

def target : Expr := KatLang.AlgorithmProjectionGuards.algorithm KatLang.AlgorithmProjectionGuards.R

/-- An identified alias (declaration `shared 7`) under the given level. -/
def identifiedUnder (level : ScopeCtx) : Algorithm :=
  ((KatLang.RuntimeAliasGuards.alias target).withDeclarationId (some (.shared 7))).withParent (some level)

/-- A declaration-less (host-built) alias with the given row under the given level. -/
def anonymousUnder (row : Expr) (level : ScopeCtx) : Algorithm :=
  (KatLang.RuntimeAliasGuards.alias row).withParent (some level)

def hostLevel (token : Nat) : ScopeCtx :=
  .mk none ["p"] [] [KatLang.RuntimeAliasGuards.keyedProp .exported] [] [] none (some (.host token))
def componentLevel (component : Nat) : ScopeCtx :=
  .mk none ["p"] [] [KatLang.RuntimeAliasGuards.keyedProp .exported] [] [] none (some (.sharedView 5 component))
def nestedUnder (parent : ScopeCtx) : ScopeCtx :=
  .mk (some parent) [] [] [KatLang.RuntimeAliasGuards.keyedProp .exported] [] [] none none

def sampleAliases : List Algorithm :=
  [KatLang.RuntimeAliasGuards.keyedAlias .exported none,
   KatLang.RuntimeAliasGuards.keyedAlias .exported (some 0),
   KatLang.RuntimeAliasGuards.keyedAlias .exported (some 1),
   KatLang.RuntimeAliasGuards.keyedAlias (.localCapturedAncestorParams ["p"]) none,
   KatLang.RuntimeAliasGuards.keyedAlias (.localCapturedAncestorParams ["p"]) (some 0),
   KatLang.RuntimeAliasGuards.keyedAlias (.localCapturedAncestorParams ["p"]) (some 1),
   (KatLang.RuntimeAliasGuards.keyedAlias .exported none).withParent (some (KatLang.RuntimeAliasGuards.keyedOwner 20)),
   identifiedUnder (hostLevel 1), identifiedUnder (hostLevel 2),
   identifiedUnder (nestedUnder (hostLevel 1)), identifiedUnder (nestedUnder (hostLevel 2)),
   identifiedUnder (componentLevel 1), identifiedUnder (componentLevel 2),
   identifiedUnder (nestedUnder (componentLevel 1)), identifiedUnder (nestedUnder (componentLevel 2)),
   anonymousUnder target (hostLevel 1), anonymousUnder (.param "p") (hostLevel 1),
   anonymousUnder target (nestedUnder (componentLevel 1))]

def sampleStates : List EvalState :=
  [EvalState.empty, KatLang.RuntimeAliasGuards.twoContexts, KatLang.RuntimeAliasGuards.twoCalls]

def sampleContexts : List EvalCtx := [KatLang.RuntimeAliasGuards.accessCtx 1, KatLang.RuntimeAliasGuards.accessCtx 2]

/-- Every sample use: alias, access context and state. -/
def sampleUses : List (Algorithm × EvalCtx × EvalState) :=
  sampleAliases.flatMap fun a => sampleContexts.flatMap fun c => sampleStates.map fun s => (a, c, s)

def typedKey (u : Algorithm × EvalCtx × EvalState) : AliasBindingCellKey := aliasBindingCellKey u.1 u.2.1 u.2.2
def legacyKey (u : Algorithm × EvalCtx × EvalState) : String := legacyAliasBindingCellKey u.1 u.2.1 u.2.2

#guard sampleUses.length == 108
-- The typed key writes the frozen key and reads back from it; production keys are structured.
#guard sampleUses.all fun u => keyText (typedKey u) == legacyKey u && fromText (legacyKey u) == typedKey u
#guard sampleUses.all fun u => !isRaw (typedKey u)
-- THE SAME DECISION FOR EVERY PAIR (11,664 pairs), in both directions.
#guard sampleUses.all fun u => sampleUses.all fun v => (typedKey u == typedKey v) == (legacyKey u == legacyKey v)
-- The two encodings count the same number of distinct cells, fewer than the uses: the samples identify
-- some uses (one cell for several contexts, states or wirings) and separate others. Two views of one
-- declaration are one cell (`componentLevel 1` and `componentLevel 2`, directly and nested: the one
-- declaration rule, 2026-12-10; formerly 20 cells).
#guard (sampleUses.map typedKey).eraseDups.length == (sampleUses.map legacyKey).eraseDups.length
#guard (sampleUses.map typedKey).eraseDups.length == 18

-- IDENTIFIED REUSE: one declaration under a level and under that level with an activation has one key.
example : aliasBindingCellScopeKey (identifiedUnder ((hostLevel 1).withActivation 4)) =
    aliasBindingCellScopeKey (identifiedUnder (hostLevel 1)) :=
  KatLang.RuntimeAliasLaws.aliasBindingCellScopeKey_withActivation (hostLevel 1) 4 [] [] target (some (.shared 7)) true

-- ANONYMOUS REUSE: two declaration-less aliases with different rows under one level share ONE cell key,
-- in both encodings, while their chase visits differ (the chase key carries the anonymous shape).
example : aliasBindingCellKey (anonymousUnder target (hostLevel 1)) (KatLang.RuntimeAliasGuards.accessCtx 1) {} =
    aliasBindingCellKey (anonymousUnder (.param "p") (hostLevel 1)) (KatLang.RuntimeAliasGuards.accessCtx 1) {} := rfl
example : legacyAliasBindingCellKey (anonymousUnder target (hostLevel 1)) (KatLang.RuntimeAliasGuards.accessCtx 1) {} =
    legacyAliasBindingCellKey (anonymousUnder (.param "p") (hostLevel 1)) (KatLang.RuntimeAliasGuards.accessCtx 1) {} := rfl
#guard aliasChaseKey (anonymousUnder target (hostLevel 1)) != aliasChaseKey (anonymousUnder (.param "p") (hostLevel 1))

-- VALUE-VIEW IDENTITY: the value view is keyed as its alias, in both encodings.
#guard sampleUses.all fun u => match u.1 with
  | .alias p op pr row id reference =>
      aliasBindingCellKey (Algorithm.alias p op pr row id reference).aliasPropertyView u.2.1 u.2.2 == typedKey u &&
        legacyAliasBindingCellKey (Algorithm.alias p op pr row id reference).aliasPropertyView u.2.1 u.2.2 == legacyKey u
  | _ => false

-- The host and component marks are the key's own fields.
#guard match aliasBindingCellKey (identifiedUnder (nestedUnder (hostLevel 2))) (KatLang.RuntimeAliasGuards.accessCtx 1) {} with
  | .key fields => fields.hostMarks == [(1, 2)] && fields.componentMarks == []
  | .raw .. => false
#guard match aliasBindingCellKey (identifiedUnder (componentLevel 2)) (KatLang.RuntimeAliasGuards.accessCtx 1) {} with
  | .key fields => fields.hostMarks == [] && fields.componentMarks == [(0, 11)]
  | .raw .. => false

-- Two calls of one owner: the printed owning invocations differ, the premise of
-- `aliasBindingCellKey_exported_calls_differ` (ledger E-18.13 printing boundary, executed).
#guard reprStr (propertyOwnerInvocation (KatLang.RuntimeAliasGuards.keyedAlias .exported (some 0)).parent
    KatLang.RuntimeAliasGuards.twoCalls) !=
  reprStr (propertyOwnerInvocation (KatLang.RuntimeAliasGuards.keyedAlias .exported (some 1)).parent
    KatLang.RuntimeAliasGuards.twoCalls)

/-! ## 2. Former strings -/

def oddTexts : List String :=
  ["", "@", "@@", "@@x", "h@@", "hz@@", "hzz@@", "hzz@@x", "hzz@huzz@rest#shape", "z@@", "@h@", "@@@@",
   "garbage", "u@@", "hzzhzz@@@@", "@@" ++ reprStr (some 3)]

-- Every string round-trips.
#guard oddTexts.all fun s => keyText (fromText s) == s
-- Malformed prefixes stay raw; well-formed ones are structured keys, whatever their remainder holds.
#guard oddTexts.map (isRaw ∘ fromText) ==
  [true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false]
#guard fromText "@@x" == .key { hostMarks := [], componentMarks := [], remainder := "x" }
#guard fromText "hzz@huzz@rest#shape" ==
  .key { hostMarks := [(0, 0)], componentMarks := [(1, 0)], remainder := "rest#shape" }
#guard fromText "@@@@" == .key { hostMarks := [], componentMarks := [], remainder := "@@" }
-- The kernel decides the decoder on a malformed string.
example : decodeCellKey "garbage" = none := by decide

/-! ## 3. Former tables -/

def sampleUse : Algorithm × EvalCtx × EvalState :=
  (KatLang.RuntimeAliasGuards.keyedAlias .exported none, KatLang.RuntimeAliasGuards.accessCtx 1, EvalState.empty)

/-- A former table: a malformed row, a valid text no builder wrote, the sample key TWICE at two
    addresses, another malformed row. -/
def formerTable : List (String × Nat) :=
  [("garbage", 9), ("@@x", 8), (legacyKey sampleUse, 1), (legacyKey sampleUse, 2), ("h@@", 7)]

#guard textsOf (cellsOf formerTable) == formerTable
#guard (cellsOf formerTable).map Prod.snd == [9, 8, 1, 2, 7]
#guard (cellsOf formerTable).map (isRaw ·.1) == [true, false, false, false, true]
-- First match, for the production key and for every former key and absent string.
#guard lookupAliasCell (typedKey sampleUse) (cellsOf formerTable) == some 1
#guard lookupAssoc (legacyKey sampleUse) formerTable == some 1
#guard (["garbage", "@@x", "h@@", "absent", ""] ++ [legacyKey sampleUse]).all fun k =>
  lookupAliasCell (fromText k) (cellsOf formerTable) == lookupAssoc k formerTable
#guard lookupAliasCell (.key { hostMarks := [], componentMarks := [], remainder := "x" }) (cellsOf formerTable) == some 8
-- Every sample use looks up as its former key.
#guard sampleUses.all fun u => lookupAliasCell (typedKey u) (cellsOf formerTable) == lookupAssoc (legacyKey u) formerTable

/-! ## 4. The frozen installation over concrete former states -/

def anyCell : NeedCell := { suspension := .expression (.num 0) { callStack := [] } [] }

/-- A run's observation: the address, the heap size and the former table. -/
def observe (r : Except Error Nat × FormerEvalState) : Option Nat × Nat × List (String × Nat) :=
  (match r.1 with | .ok a => some a | .error _ => none, r.2.needs.size, r.2.aliasCells)

def observeView (r : Except Error (Option Nat) × FormerEvalState) : Option (Option Nat) × List (String × Nat) :=
  (match r.1 with | .ok a => some a | .error _ => none, r.2.aliasCells)

def hitState : FormerEvalState := { needs := #[anyCell, anyCell, anyCell], aliasCells := formerTable }
def missState : FormerEvalState := { aliasCells := [("garbage", 0), ("@@x", 0)] }

-- A HIT behind a malformed row and before a duplicate: the first matching address, nothing written.
#guard observe ((formerAliasBindingCellRecorded sampleUse.1 target sampleUse.2.1).runState hitState) ==
  (some 1, 3, formerTable)
#guard observe ((formerAliasBindingCellRecorded sampleUse.1 target sampleUse.2.1).runState hitState) ==
  observe ((lift (aliasBindingCellRecorded sampleUse.1 target sampleUse.2.1)).runState hitState)
-- A MISS beside malformed rows: one new cell, the former key in front of the kept rows.
#guard observe ((formerAliasBindingCellRecorded sampleUse.1 target sampleUse.2.1).runState missState) ==
  (some 0, 1, (legacyKey sampleUse, 0) :: [("garbage", 0), ("@@x", 0)])
#guard observe ((formerAliasBindingCellRecorded sampleUse.1 target sampleUse.2.1).runState missState) ==
  observe ((lift (aliasBindingCellRecorded sampleUse.1 target sampleUse.2.1)).runState missState)
-- The established cell is read back by the next use.
#guard match (formerAliasBindingCellRecorded sampleUse.1 target sampleUse.2.1).runState missState with
  | (.ok a, t) => observe ((formerAliasBindingCell sampleUse.1 target sampleUse.2.1).runState t) == (some a, 1, t.aliasCells)
  | _ => false
-- The value view reads its alias's first row.
#guard observeView ((formerValueViewCell? sampleUse.1.aliasPropertyView sampleUse.2.1).runState hitState) ==
  (some (some 1), formerTable)
#guard observeView ((formerValueViewCell? sampleUse.1.aliasPropertyView sampleUse.2.1).runState hitState) ==
  observeView ((lift (valueViewCell? sampleUse.1.aliasPropertyView sampleUse.2.1)).runState hitState)
-- A parameter row records nothing (here an unbound parameter: the same refusal through both).
#guard observe ((formerAliasBindingCell sampleUse.1 (.param "p") sampleUse.2.1).runState hitState) ==
  observe ((lift (aliasBindingCell sampleUse.1 (.param "p") sampleUse.2.1)).runState hitState)

/-! ## 5. A detached reader, through the former table -/

/-- The cell at address 0 read the activation 3 under watermark 4; the table holds the sample key there,
    behind a malformed row, and a later duplicate. -/
def readState : FormerEvalState :=
  { needs := #[anyCell],
    aliasCells := [("garbage", 9), (legacyKey sampleUse, 0), (legacyKey sampleUse, 5)],
    cellInputs := { records := [(0, { watermark := 4, refusal := aliasReuseRefusal sampleUse.1, reads := [3] })] } }

def reader (owners : List Nat) : EvalCtx :=
  { KatLang.RuntimeAliasGuards.accessCtx 1 with detachedBefore := 4, detachedOwners := owners }

def readThrough (owners : List Nat) : FormerEvalM Nat :=
  formerAliasBindingCell sampleUse.1 target (reader owners) >>= fun a =>
    lift (reuseRetainedCell a (reader owners) (pure 7 : EvalM Nat))

def readCurrent (owners : List Nat) : EvalM Nat :=
  aliasBindingCell sampleUse.1 target (reader owners) >>= fun a =>
    reuseRetainedCell a (reader owners) (pure 7 : EvalM Nat)

def outcome {α : Type} [ToString α] (r : Except Error α × FormerEvalState) : String :=
  match r.1 with | .ok a => toString a | .error e => reprStr e

-- A reader that detaches the read input is refused with the alias's refusal, the channel never runs …
#guard outcome ((readThrough [3]).runState readState) == reprStr (aliasReuseRefusal sampleUse.1)
-- … another reader is admitted and reads the channel.
#guard outcome ((readThrough [2]).runState readState) == "7"
-- Both, and every other owner set, exactly as the current definitions on the translated state.
#guard [[], [2], [3], [2, 3]].all fun owners =>
  outcome ((readThrough owners).runState readState) == outcome ((lift (readCurrent owners)).runState readState)

/-! ## 6. Whole programs -/

/-- Every recorded row of a final state is structured, no key is recorded twice, and every row reads back
    as its text. -/
def tableWellFormed (s : EvalState) : Bool :=
  s.aliasCells.all (fun p => !isRaw p.1 && fromText (keyText p.1) == p.1) &&
    (s.aliasCells.map Prod.fst).eraseDups.length == s.aliasCells.length &&
    cellsOf (textsOf s.aliasCells) == s.aliasCells

def finalState (decls : List (Ident × Algorithm)) (rows : List Expr) : EvalState :=
  (KatLang.RuntimeAliasGuards.publicationState4 decls rows).2

-- The property-read / explicit-call lifetime programs and the exported-alias programs of
-- `RuntimeAliasGuards`, whose values and cell counts are pinned there.
#guard tableWellFormed (finalState (KatLang.RuntimeAliasGuards.localDecls
  [KatLang.RuntimeAliasGuards.readB, KatLang.RuntimeAliasGuards.readB, KatLang.RuntimeAliasGuards.memberA,
   KatLang.RuntimeAliasGuards.memberA, callN "B" [], KatLang.RuntimeAliasGuards.memberA]) [callN "FL" [.num 5]])
#guard (finalState (KatLang.RuntimeAliasGuards.localDecls
  [KatLang.RuntimeAliasGuards.readB, callN "B" []]) [callN "FL" [.num 5]]).aliasCells.length == 2
#guard tableWellFormed (finalState KatLang.RuntimeAliasGuards.exportedDecls
  [callN "FE3" [.num 0], callN "FE2" [.num 1], callN "FE3" [.num 2]])
#guard (finalState KatLang.RuntimeAliasGuards.exportedDecls
  [callN "FE3" [.num 0], callN "FE2" [.num 1], callN "FE3" [.num 2]]).aliasCells.length == 6
#guard tableWellFormed (finalState KatLang.RuntimeAliasGuards.exportedDecls
  [.call (.dotCall (.resolve "OuterP") "A" none) [], callN "OuterP" [.num 0],
   .call (.dotCall (.resolve "OuterP") "A" none) []])

end KatLang.AliasBindingCellKeyCorrespondenceGuards
