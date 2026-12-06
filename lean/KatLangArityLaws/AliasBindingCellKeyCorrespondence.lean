import KatLangArityLaws.AliasChaseKeyCorrespondence

open KatLang

/-!
# Typed alias binding-cell keys: the former textual key, frozen and related (ledger E-36, December 2026)

Until December 2026 (HEAD `ad394a6f`) a runtime-target alias's binding cell was recorded under ONE text
(`aliasBindingCellKey : Algorithm → EvalCtx → EvalState → String`): the host marks and the owned
component marks of the alias's declaring chain, each written as the unary prefix code closed by `@`
(`hostKeyPrefix`, now defined with its laws in `HostScopeIdentity.lean`), in front of the printed
declaration, `@`, the printed declaring owner, `@` and the printed binding-context component. The run's table `EvalState.aliasCells` was a list of
`String × Nat` rows read by `lookupAssoc`, whose first matching row wins. The cell is now recorded under
a nominal `AliasBindingCellKey`. The production builder supplies the two ordered mark lists and the
opaque remainder (`aliasBindingCellScopeKey`, `AliasBindingCellFields.withContext`), the table holds
`AliasBindingCellKey × Nat` rows read by `lookupAliasCell`, and an unencodable former string has its own
raw constructor.

1. § 1 freezes the two former key builders.
2. § 2 proves that the old and new builders make the same equality decision, in both directions, for
   every pair of aliases, access contexts and states, declaration-less aliases included.
3. § 3 gives both inverses between every former string and the actual production key type.
4. § 4 translates a table row by row. Order, duplicates, malformed rows and addresses are kept, and the
   first-match lookup of every key in every table is the former one.

State transport (`NavKept`, installation, canonicality, publication and the retraction of the frozen R-1
layer) is `AliasBindingCellStateTransport.lean`. Concrete keys, tables and runs are in
`AliasBindingCellKeyCorrespondenceGuards.lean`.
-/

namespace KatLang.AliasBindingCellKeyCorrespondence

open KatLang.AliasChaseKeyCorrespondence (hostMarksPrefix_append_inj decodeKey decodeKey_fieldsText)

/-! ## 1. The former encoder, frozen verbatim (HEAD `ad394a6f`)

The two definitions as they stood, under a `legacy` prefix. The former key took the former `EvalState`,
whose alias table held texts. It reads a state only through `aliasCellBindingContext`, that is, through
the activation array (`aliasCellBindingContext_activations`), so the copy takes the current state. -/

/-- `aliasBindingCellScopeKey` at HEAD `ad394a6f`: the host prefix, the component prefix, the printed
    declaration and declaring owner. -/
def legacyAliasBindingCellScopeKey (wired : Algorithm) : String :=
  hostKeyPrefix (ScopeCtx.hostChainOf wired.parent) ++
    (hostKeyPrefix (ScopeCtx.componentChainOf wired.parent) ++
      (reprStr (PropertyIdentity.callableDeclaration wired.declarationId) ++ "@"
        ++ reprStr (aliasBindingCellScopeOwnerKey wired)))

/-- `aliasBindingCellKey` at HEAD `ad394a6f`: the former key of a binding cell. -/
def legacyAliasBindingCellKey (wired : Algorithm) (ctx : EvalCtx) (state : EvalState) : String :=
  legacyAliasBindingCellScopeKey wired ++ "@" ++ reprStr (aliasCellBindingContext wired ctx state)

/-- The owner-context search reads the activation array and nothing else of a state. -/
theorem propertyOwnerBindingContext_activations : ∀ (chain : Option ScopeCtx) {s t : EvalState},
    s.lexicalActivations = t.lexicalActivations →
    propertyOwnerBindingContext chain s = propertyOwnerBindingContext chain t
  | none, _, _, _ => by simp only [propertyOwnerBindingContext]
  | some (.mk parent _ _ _ _ _ activation _), s, t, h => by
      have ih := propertyOwnerBindingContext_activations parent h
      simp only [propertyOwnerBindingContext, h, ih]

/-- The binding-context component of a cell key reads the activation array and nothing else of a state:
    no alias table, cache, heap or counter. -/
theorem aliasCellBindingContext_activations (wired : Algorithm) (ctx : EvalCtx) {s t : EvalState}
    (h : s.lexicalActivations = t.lexicalActivations) :
    aliasCellBindingContext wired ctx s = aliasCellBindingContext wired ctx t := by
  simp only [aliasCellBindingContext, propertyOwnerInvocation,
    propertyOwnerBindingContext_activations wired.parent h, h]

theorem aliasBindingCellKey_activations (wired : Algorithm) (ctx : EvalCtx) {s t : EvalState}
    (h : s.lexicalActivations = t.lexicalActivations) :
    aliasBindingCellKey wired ctx s = aliasBindingCellKey wired ctx t := by
  simp only [aliasBindingCellKey, aliasCellBindingContext_activations wired ctx h]

theorem legacyAliasBindingCellKey_activations (wired : Algorithm) (ctx : EvalCtx) {s t : EvalState}
    (h : s.lexicalActivations = t.lexicalActivations) :
    legacyAliasBindingCellKey wired ctx s = legacyAliasBindingCellKey wired ctx t := by
  simp only [legacyAliasBindingCellKey, aliasCellBindingContext_activations wired ctx h]

/-! ## 2. Typed keys and their former text -/

/-- Re-encode a production key as the text the former table held. -/
def keyText : AliasBindingCellKey → String
  | .key fields => fields.legacyText
  | .raw text _ => text

/-- The structural part writes the former scope key. -/
theorem scopeText_aliasBindingCellScopeKey (wired : Algorithm) :
    (aliasBindingCellScopeKey wired).legacyText = legacyAliasBindingCellScopeKey wired := rfl

/-- A scope under a binding-context component writes the former scope text, `@` and the printed component. -/
theorem keyText_withContext (scope : AliasBindingCellFields) (context : Option Nat) :
    keyText (scope.withContext context) = scope.legacyText ++ "@" ++ reprStr context := by
  simp only [keyText, AliasBindingCellFields.withContext, AliasBindingCellFields.legacyText, String.append_assoc]

/-- THE PRODUCTION KEY WRITES THE FORMER KEY, for every alias, access context and state. -/
theorem keyText_aliasBindingCellKey (wired : Algorithm) (ctx : EvalCtx) (state : EvalState) :
    keyText (aliasBindingCellKey wired ctx state) = legacyAliasBindingCellKey wired ctx state := by
  rw [aliasBindingCellKey, keyText_withContext, scopeText_aliasBindingCellScopeKey]
  rfl

/-- THE FORMER TEXT IS INJECTIVE on every structured key: every pair of mark lists and every
    remainder, an `@`, a `#` or a code character in it included. -/
theorem fieldsText_inj {k l : AliasBindingCellFields} (h : k.legacyText = l.legacyText) : k = l := by
  obtain ⟨hk, ck, rk⟩ := k
  obtain ⟨hl, cl, rl⟩ := l
  obtain ⟨rfl, h'⟩ := hostMarksPrefix_append_inj _ _ _ _ h
  obtain ⟨rfl, rfl⟩ := hostMarksPrefix_append_inj _ _ _ _ h'
  rfl

theorem keyText_inj {k l : AliasBindingCellKey} (h : keyText k = keyText l) : k = l := by
  cases k with
  | key a =>
    cases l with
    | key b => exact congrArg AliasBindingCellKey.key (fieldsText_inj h)
    | raw _ outside => exact absurd h (outside a)
  | raw a outside =>
    cases l with
    | key b => exact absurd h.symm (outside b)
    | raw b _ => cases (show a = b from h); rfl

theorem keyText_eq_iff (k l : AliasBindingCellKey) : keyText k = keyText l ↔ k = l :=
  ⟨keyText_inj, congrArg keyText⟩

/-- OLD EQUALITY IFF NEW EQUALITY, in both directions, for every input of the production builder: two
    uses — any aliases, any access contexts, any states — name one cell under the typed key exactly when
    they named one under the former text. -/
theorem aliasBindingCellKey_eq_iff (a b : Algorithm) (ctx ctx' : EvalCtx) (s s' : EvalState) :
    aliasBindingCellKey a ctx s = aliasBindingCellKey b ctx' s' ↔
      legacyAliasBindingCellKey a ctx s = legacyAliasBindingCellKey b ctx' s' := by
  rw [← keyText_aliasBindingCellKey, ← keyText_aliasBindingCellKey, keyText_eq_iff]

/-- … the former equality implies the typed one … -/
theorem aliasBindingCellKey_eq_of_legacy {a b : Algorithm} {ctx ctx' : EvalCtx} {s s' : EvalState}
    (h : legacyAliasBindingCellKey a ctx s = legacyAliasBindingCellKey b ctx' s') :
    aliasBindingCellKey a ctx s = aliasBindingCellKey b ctx' s' :=
  (aliasBindingCellKey_eq_iff a b ctx ctx' s s').mpr h

/-- … and the typed equality implies the former one. -/
theorem legacy_eq_of_aliasBindingCellKey {a b : Algorithm} {ctx ctx' : EvalCtx} {s s' : EvalState}
    (h : aliasBindingCellKey a ctx s = aliasBindingCellKey b ctx' s') :
    legacyAliasBindingCellKey a ctx s = legacyAliasBindingCellKey b ctx' s' :=
  (aliasBindingCellKey_eq_iff a b ctx ctx' s s').mp h

/-- The structural part decides as the former scope key did, for every pair of aliases. -/
theorem aliasBindingCellScopeKey_eq_iff (a b : Algorithm) :
    aliasBindingCellScopeKey a = aliasBindingCellScopeKey b ↔
      legacyAliasBindingCellScopeKey a = legacyAliasBindingCellScopeKey b := by
  rw [← scopeText_aliasBindingCellScopeKey, ← scopeText_aliasBindingCellScopeKey]
  exact ⟨congrArg AliasBindingCellFields.legacyText, fieldsText_inj⟩

/-- The Boolean comparison is the former one. -/
theorem aliasBindingCellKey_beq (a b : Algorithm) (ctx ctx' : EvalCtx) (s s' : EvalState) :
    (aliasBindingCellKey a ctx s == aliasBindingCellKey b ctx' s') =
      (legacyAliasBindingCellKey a ctx s == legacyAliasBindingCellKey b ctx' s') := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact aliasBindingCellKey_eq_iff a b ctx ctx' s s'

/-- A production key is always structured: its fields are the scope's with the printed context closing
    the remainder. -/
theorem aliasBindingCellKey_fields (wired : Algorithm) (ctx : EvalCtx) (state : EvalState) :
    aliasBindingCellKey wired ctx state = .key
      { hostMarks := hostMarks 0 (ScopeCtx.hostChainOf wired.parent)
        componentMarks := hostMarks 0 (ScopeCtx.componentChainOf wired.parent)
        remainder := (aliasBindingCellScopeKey wired).remainder ++ "@"
          ++ reprStr (aliasCellBindingContext wired ctx state) } := rfl

/-! ## 3. Former strings

A former table could hold any string: the laws quantified over every table. A string is the text of at
most one structured key. The decoder of the chase visits recovers its fields (both keys share the
prefix code), and `fromText` keeps every other string verbatim as a raw key. -/

/-- The fields of a chase visit with the same layout. -/
def toChaseFields (k : AliasBindingCellFields) : AliasChaseFields :=
  { hostMarks := k.hostMarks, componentMarks := k.componentMarks, remainder := k.remainder }

/-- The fields of a binding cell with the same layout. -/
def ofChaseFields (k : AliasChaseFields) : AliasBindingCellFields :=
  { hostMarks := k.hostMarks, componentMarks := k.componentMarks, remainder := k.remainder }

theorem legacyText_toChaseFields (k : AliasBindingCellFields) : (toChaseFields k).legacyText = k.legacyText := rfl

theorem ofChaseFields_toChaseFields (k : AliasBindingCellFields) : ofChaseFields (toChaseFields k) = k := rfl

/-- THE DECODER: the structured key a string is the text of, if any. Total, and evaluated by the kernel. -/
def decodeCellKey (s : String) : Option AliasBindingCellFields :=
  (decodeKey s).map ofChaseFields

theorem decodeCellKey_fieldsText (k : AliasBindingCellFields) : decodeCellKey k.legacyText = some k := by
  unfold decodeCellKey
  rw [← legacyText_toChaseFields, decodeKey_fieldsText]
  rfl

/-- The key a former string is: decoded, and kept as the structured key only when that key is written as
    the string. -/
def fromText (s : String) : AliasBindingCellKey :=
  match h : decodeCellKey s with
  | some k =>
      if hk : k.legacyText = s then .key k
      else .raw s (fun k' hk' => hk (by
        subst hk'
        rw [decodeCellKey_fieldsText] at h
        cases h
        rfl))
  | none => .raw s (fun k' hk' => by
      subst hk'
      rw [decodeCellKey_fieldsText] at h
      cases h)

/-- EVERY string round-trips through the production key type. -/
theorem text_fromText (s : String) : keyText (fromText s) = s := by
  unfold fromText
  split
  · split
    · next hk => exact hk
    · rfl
  · rfl

/-- Every production key, a raw one included, also round-trips. -/
theorem fromText_keyText (k : AliasBindingCellKey) : fromText (keyText k) = k :=
  keyText_inj (text_fromText _)

theorem fromText_eq_iff (x y : String) : fromText x = fromText y ↔ x = y := by
  constructor
  · intro h
    rw [← text_fromText x, ← text_fromText y, h]
  · exact congrArg fromText

/-- A former string that is the text of a structured key reads back as that key. -/
theorem fromText_fieldsText (k : AliasBindingCellFields) : fromText k.legacyText = .key k :=
  fromText_keyText (.key k)

/-- The former key of every production use reads back as the production key. -/
theorem fromText_legacyAliasBindingCellKey (wired : Algorithm) (ctx : EvalCtx) (state : EvalState) :
    fromText (legacyAliasBindingCellKey wired ctx state) = aliasBindingCellKey wired ctx state := by
  rw [← keyText_aliasBindingCellKey, fromText_keyText]

/-! ## 4. Tables, row by row -/

/-- A former table as a production table: each key translated in place, each address kept. -/
def cellsOf (t : List (String × Nat)) : List (AliasBindingCellKey × Nat) :=
  t.map fun p => (fromText p.1, p.2)

/-- A production table as the former table: each key written as its text, each address kept. -/
def textsOf (t : List (AliasBindingCellKey × Nat)) : List (String × Nat) :=
  t.map fun p => (keyText p.1, p.2)

@[simp] theorem cellsOf_nil : cellsOf [] = [] := rfl

@[simp] theorem cellsOf_cons (k : String) (a : Nat) (t : List (String × Nat)) :
    cellsOf ((k, a) :: t) = (fromText k, a) :: cellsOf t := rfl

@[simp] theorem textsOf_nil : textsOf [] = [] := rfl

@[simp] theorem textsOf_cons (k : AliasBindingCellKey) (a : Nat) (t : List (AliasBindingCellKey × Nat)) :
    textsOf ((k, a) :: t) = (keyText k, a) :: textsOf t := rfl

/-- Every former table round-trips, duplicate and malformed rows included. -/
theorem textsOf_cellsOf (t : List (String × Nat)) : textsOf (cellsOf t) = t := by
  induction t with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, a⟩ := p
    simp only [cellsOf_cons, textsOf_cons, text_fromText, ih]

/-- Every production table round-trips, raw rows included. -/
theorem cellsOf_textsOf (t : List (AliasBindingCellKey × Nat)) : cellsOf (textsOf t) = t := by
  induction t with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, a⟩ := p
    simp only [textsOf_cons, cellsOf_cons, fromText_keyText, ih]

theorem cellsOf_injective {t u : List (String × Nat)} (h : cellsOf t = cellsOf u) : t = u := by
  rw [← textsOf_cellsOf t, h, textsOf_cellsOf]

theorem textsOf_injective {t u : List (AliasBindingCellKey × Nat)} (h : textsOf t = textsOf u) : t = u := by
  rw [← cellsOf_textsOf t, h, cellsOf_textsOf]

/-- The record a production use installs is the former record, translated. -/
theorem cellsOf_install (wired : Algorithm) (ctx : EvalCtx) (state : EvalState) (address : Nat)
    (t : List (String × Nat)) :
    cellsOf ((legacyAliasBindingCellKey wired ctx state, address) :: t) =
      (aliasBindingCellKey wired ctx state, address) :: cellsOf t := by
  rw [cellsOf_cons, fromText_legacyAliasBindingCellKey]

theorem textsOf_install (wired : Algorithm) (ctx : EvalCtx) (state : EvalState) (address : Nat)
    (t : List (AliasBindingCellKey × Nat)) :
    textsOf ((aliasBindingCellKey wired ctx state, address) :: t) =
      (legacyAliasBindingCellKey wired ctx state, address) :: textsOf t := by
  rw [textsOf_cons, keyText_aliasBindingCellKey]

theorem cellsOf_append (t u : List (String × Nat)) : cellsOf (t ++ u) = cellsOf t ++ cellsOf u :=
  List.map_append

/-- ORDER: the row at every position is the former row at that position, translated. -/
theorem getElem?_cellsOf (t : List (String × Nat)) (i : Nat) :
    (cellsOf t)[i]? = t[i]?.map fun p => (fromText p.1, p.2) := by
  simp [cellsOf]

theorem length_cellsOf (t : List (String × Nat)) : (cellsOf t).length = t.length := by
  simp [cellsOf]

/-- ADDRESSES: the table's addresses, in order and with repetitions, are the former ones. -/
theorem addresses_cellsOf (t : List (String × Nat)) : (cellsOf t).map Prod.snd = t.map Prod.snd := by
  simp [cellsOf, List.map_map, Function.comp_def]

theorem addresses_textsOf (t : List (AliasBindingCellKey × Nat)) : (textsOf t).map Prod.snd = t.map Prod.snd := by
  simp [textsOf, List.map_map, Function.comp_def]

/-- MEMBERSHIP, row for row: a production row is in the translated table exactly when its text row is in
    the former one. -/
theorem mem_cellsOf (t : List (String × Nat)) (k : AliasBindingCellKey) (a : Nat) :
    (k, a) ∈ cellsOf t ↔ (keyText k, a) ∈ t := by
  simp only [cellsOf, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k', a'⟩, hm, hk, rfl⟩
    rw [← hk, text_fromText]
    exact hm
  · intro h
    exact ⟨(keyText k, a), h, fromText_keyText k, rfl⟩

/-- Translating keys commutes with every map of the addresses alone (the heap-insertion shift,
    `HeapInsertion.embed`). -/
theorem cellsOf_mapAddresses (f : Nat → Nat) (t : List (String × Nat)) :
    cellsOf (t.map fun p => (p.1, f p.2)) = (cellsOf t).map fun p => (p.1, f p.2) := by
  simp [cellsOf, List.map_map, Function.comp_def]

theorem textsOf_mapAddresses (f : Nat → Nat) (t : List (AliasBindingCellKey × Nat)) :
    textsOf (t.map fun p => (p.1, f p.2)) = (textsOf t).map fun p => (p.1, f p.2) := by
  simp [textsOf, List.map_map, Function.comp_def]

/-- THE FIRST MATCH, for EVERY former key in EVERY former table — duplicate keys at different addresses
    and strings no builder writes included: the translated key finds, in the translated table, exactly
    the address the former lookup found. -/
theorem lookup_cellsOf (k : String) : ∀ t : List (String × Nat),
    lookupAliasCell (fromText k) (cellsOf t) = lookupAssoc k t
  | [] => rfl
  | (k', a) :: rest => by
    rw [cellsOf_cons]
    simp only [lookupAliasCell, lookupAssoc, fromText_eq_iff, lookup_cellsOf k rest]

/-- … and for every production key in every production table, read back as text. -/
theorem lookup_textsOf (k : AliasBindingCellKey) (t : List (AliasBindingCellKey × Nat)) :
    lookupAssoc (keyText k) (textsOf t) = lookupAliasCell k t := by
  rw [← lookup_cellsOf, fromText_keyText, cellsOf_textsOf]

/-- The production lookup of a production use in a former table is the former lookup of its former key. -/
theorem lookup_aliasBindingCellKey (wired : Algorithm) (ctx : EvalCtx) (state : EvalState)
    (t : List (String × Nat)) :
    lookupAliasCell (aliasBindingCellKey wired ctx state) (cellsOf t) =
      lookupAssoc (legacyAliasBindingCellKey wired ctx state) t := by
  rw [← fromText_legacyAliasBindingCellKey, lookup_cellsOf]

/-- A miss is a former miss (`EvaluatorCacheLaws.WriteFrame.aliasAfter`'s freshness premise). -/
theorem lookup_none_iff (k : AliasBindingCellKey) (t : List (String × Nat)) :
    lookupAliasCell k (cellsOf t) = none ↔ lookupAssoc (keyText k) t = none := by
  rw [← lookup_cellsOf, fromText_keyText]

/-- The typed table lookup agrees with the former one through the inverse translation too. -/
theorem lookupAliasCell_eq_iff (k : AliasBindingCellKey) (t : List (AliasBindingCellKey × Nat)) (a : Option Nat) :
    lookupAliasCell k t = a ↔ lookupAssoc (keyText k) (textsOf t) = a := by
  rw [lookup_textsOf]

end KatLang.AliasBindingCellKeyCorrespondence
