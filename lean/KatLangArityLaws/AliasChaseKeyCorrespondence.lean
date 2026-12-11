import KatLangArityLaws.HostScopeIdentity

open KatLang

/-!
# Typed alias chase visits: the former textual key, frozen and related (ledger E-18.13, December 2026)

Until December 2026 (HEAD `6b494372`) the alias chase (`EvalBody.resolveAliasChase`) recorded every
binding it passed as ONE text (`aliasChaseKey : Algorithm → String`): the host marks and the owned
component marks of the alias's declaring chain, each written as the unary prefix code closed by `@`
(`hostKeyPrefix`, now defined with its laws in `HostScopeIdentity.lean`), in front of the printed rest of
its binding identity (`aliasCellShapeKey` and, for an alias without a declaration identity, `#` and its
printed shape). Its visited lists, and the two requests
that carry them (`EvalCall.aliasStepIsRuntime`, `EvalCall.resolveAliasChase`), were lists of texts. The
chase now records a nominal `AliasChaseKey`. The production builder supplies its ordered mark lists
and opaque remainder. An unencodable old string has its own raw constructor. Binding cells kept the
former prefix encoder until they became nominal too (`AliasBindingCellKey`, ledger E-36,
`AliasBindingCellKeyCorrespondence.lean`).

1. Section 1 freezes the two former key builders.
2. Section 2 proves equality of the old and new builder decisions, including declaration-less aliases.
3. Section 3 gives both inverses between every old string and the actual production visit type.
   The pointwise list translation preserves order, duplicates and membership for every entry.
4. Section 4 freezes the former chase bodies over their textual oracle.
5. Section 5 equates each body in both directions for every oracle, initial visited list and state.
   A recursive oracle can inspect even the position and spelling of a malformed entry.
6. THE FORMER EVALUATOR (§ 6): the evaluator whose chase steps are the frozen bodies on TEXTUAL visited
   lists, passed from step to step as texts, and whose every other step is `evalStep` (`formerFuel`), IS
   the production evaluator at every fuel (`formerFuel_eq`): the same answers, the same first alias
   cycle and the same states for every call; its own chase over any former list is the production chase
   over the list's keys (`formerFuel_chase`).

That the other bodies of the former evaluator are HEAD's is source evidence: the change to `KatLang.lean`
factors the mark-prefix encoder and changes the key definitions, the two request constructors, their `EvalRec` wrappers and monotonicity
lemmas, `aliasStructureContext`, the two bodies' signatures and the two production wrappers only.
Concrete keys, decodings and runs are in `AliasChaseKeyCorrespondenceGuards.lean`.
-/

namespace KatLang.AliasChaseKeyCorrespondence

open KatLang.HostScopeIdentity (hostMarksKeyChars_append_inj)

/-! ## 1. The former encoder, frozen verbatim (HEAD `6b494372`)

The two definitions as they stood, under a `legacy` prefix. -/

/-- `aliasCellKey` at HEAD `6b494372`: the host prefix, the component prefix, the structural part. -/
def legacyAliasCellKey (wired : Algorithm) : String :=
  hostKeyPrefix (ScopeCtx.hostChainOf wired.parent) ++
    (hostKeyPrefix (ScopeCtx.componentChainOf wired.parent) ++ aliasCellShapeKey wired)

/-- `aliasChaseKey` at HEAD `6b494372`: the former visited key of an alias chase. -/
def legacyAliasChaseKey (a : Algorithm) : String :=
  legacyAliasCellKey a ++ (match a.declarationId with
    | some _ => ""
    | none => "#" ++ reprStr (cacheAlgorithmShape a))

/-- On a host-token-free chain the former key opens with the constant `"@"` (the former statement of
    `HostScopeIdentity.aliasCellKey_tokenFree`). -/
theorem legacyAliasCellKey_tokenFree (a : Algorithm) (h : ∀ x ∈ ScopeCtx.hostChainOf a.parent, x = none) :
    legacyAliasCellKey a = "@" ++ hostKeyPrefix (ScopeCtx.componentChainOf a.parent) ++ aliasCellShapeKey a := by
  unfold legacyAliasCellKey hostKeyPrefix
  rw [HostScopeIdentity.hostMarks_tokenFree 0 _ h]
  rfl

/-! ## 2. Typed keys and their former text -/

/-- Re-encode the entry visible to the evaluator's recursive oracle. -/
def keyText : AliasChaseKey → String
  | .key fields => fields.legacyText
  | .raw text _ => text

/-- Factoring out the mark prefix preserves the encoder of the frozen keys (chase visits and binding cells). -/
theorem hostKeyPrefix_legacy (c : List (Option Nat)) :
    hostKeyPrefix c = String.ofList (hostMarksKeyChars (hostMarks 0 c)) ++ "@" := rfl

theorem fieldsText_aliasCellKey (a : Algorithm) : (aliasCellKey a).legacyText = legacyAliasCellKey a := rfl

theorem keyText_aliasChaseKey (a : Algorithm) : keyText (aliasChaseKey a) = legacyAliasChaseKey a := by
  unfold legacyAliasChaseKey
  rw [← fieldsText_aliasCellKey]
  simp only [aliasChaseKey, keyText, aliasChaseFields, AliasChaseFields.legacyText, String.append_assoc]
  rfl

/-- A marked text splits at the end of its prefix code: equal marked texts have equal marks and equal
    rests, whatever the rests hold. -/
theorem hostMarksPrefix_append_inj (m n : List (Nat × Nat)) (s t : String) (h : hostMarksPrefix m ++ s = hostMarksPrefix n ++ t) :
    m = n ∧ s = t := by
  have hl := congrArg String.toList h
  simp only [hostMarksPrefix, String.toList_append, String.toList_ofList, List.append_assoc] at hl
  have hat : "@".toList = ['@'] := rfl
  rw [hat] at hl
  simp only [List.singleton_append] at hl
  obtain ⟨hm, hs⟩ := hostMarksKeyChars_append_inj _ _ _ _ hl
  exact ⟨hm, String.toList_inj.mp hs⟩

/-- THE FORMER TEXT IS INJECTIVE on every typed key — every pair of mark lists and every remainder,
    an `@`, a `#` or a code character in it included. -/
theorem fieldsText_inj {k l : AliasChaseFields} (h : k.legacyText = l.legacyText) : k = l := by
  obtain ⟨hk, ck, rk⟩ := k
  obtain ⟨hl, cl, rl⟩ := l
  obtain ⟨rfl, h'⟩ := hostMarksPrefix_append_inj _ _ _ _ h
  obtain ⟨rfl, rfl⟩ := hostMarksPrefix_append_inj _ _ _ _ h'
  rfl

theorem keyText_inj {k l : AliasChaseKey} (h : keyText k = keyText l) : k = l := by
  cases k with
  | key a =>
    cases l with
    | key b => exact congrArg AliasChaseKey.key (fieldsText_inj h)
    | raw _ outside => exact absurd h (outside a)
  | raw a outside =>
    cases l with
    | key b => exact absurd h.symm (outside b)
    | raw b _ => cases (show a = b from h); rfl

theorem keyText_eq_iff (k l : AliasChaseKey) : keyText k = keyText l ↔ k = l :=
  ⟨keyText_inj, congrArg keyText⟩

/-- OLD EQUALITY IFF NEW EQUALITY for every input of the production builder: two aliases are one chase
    step under the typed key exactly when they were one under the former text. -/
theorem aliasChaseKey_eq_iff (a b : Algorithm) :
    aliasChaseKey a = aliasChaseKey b ↔ legacyAliasChaseKey a = legacyAliasChaseKey b := by
  rw [← keyText_aliasChaseKey, ← keyText_aliasChaseKey, keyText_eq_iff]

/-- … and the binding identity the key extends (`aliasCellKey`). -/
theorem aliasCellKey_eq_iff (a b : Algorithm) :
    aliasCellKey a = aliasCellKey b ↔ legacyAliasCellKey a = legacyAliasCellKey b := by
  rw [← fieldsText_aliasCellKey, ← fieldsText_aliasCellKey]
  exact ⟨congrArg AliasChaseFields.legacyText, fieldsText_inj⟩

/-- The Boolean comparison the chase makes is the former one. -/
theorem aliasChaseKey_beq (a b : Algorithm) :
    (aliasChaseKey a == aliasChaseKey b) = (legacyAliasChaseKey a == legacyAliasChaseKey b) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact aliasChaseKey_eq_iff a b

/-- An alias WITH a declaration identity is keyed by its binding identity alone. -/
theorem aliasChaseKey_of_declaration (a : Algorithm) (d : PropertyIdentity) (h : a.declarationId = some d) :
    aliasChaseKey a = .key (aliasCellKey a) := by
  unfold aliasChaseKey aliasChaseFields
  rw [h]
  simp only [String.append_empty]

/-- A declaration-less (host-built) alias keeps its printed shape after `#`, as the former key did. -/
theorem aliasChaseKey_anonymous (a : Algorithm) (h : a.declarationId = none) :
    aliasChaseKey a = .key
      { hostMarks := (aliasCellKey a).hostMarks
        componentMarks := (aliasCellKey a).componentMarks
        remainder := aliasCellShapeKey a ++ ("#" ++ reprStr (cacheAlgorithmShape a)) } := by
  unfold aliasChaseKey aliasChaseFields
  rw [h]
  rfl

/-! ## 3. Former visited strings

A former visited list could hold any string: the laws quantify over every list. A string is the text
of at most one structured key. The decoder recovers its fields and `fromText` preserves every other
string verbatim as a production visit. -/

/-- Reads one unary numeral `u…uz` (`unaryKeyChars`) from the front of a character list. -/
def decodeUnary : List Char → Option (Nat × List Char)
  | 'z' :: rest => some (0, rest)
  | 'u' :: rest => (decodeUnary rest).map fun p => (p.1 + 1, p.2)
  | _ => none

theorem decodeUnary_unaryKeyChars : ∀ (n : Nat) (x : List Char), decodeUnary (unaryKeyChars n ++ x) = some (n, x)
  | 0, x => by simp [unaryKeyChars, decodeUnary]
  | Nat.succ n, x => by simp [unaryKeyChars, decodeUnary, decodeUnary_unaryKeyChars n x]

/-- Reads at most `fuel` marks, closed by `@` (`hostMarksKeyChars`), from the front of a character list. -/
def decodeMarksWithin : Nat → List Char → Option (List (Nat × Nat) × List Char)
  | 0, _ => none
  | Nat.succ _, '@' :: rest => some ([], rest)
  | Nat.succ fuel, 'h' :: rest =>
      match decodeUnary rest with
      | none => none
      | some (depth, afterDepth) =>
          match decodeUnary afterDepth with
          | none => none
          | some (token, afterToken) =>
              (decodeMarksWithin fuel afterToken).map fun p => ((depth, token) :: p.1, p.2)
  | Nat.succ _, _ => none

/-- Reads the marks of a prefix code: every mark takes a character, so the length bounds them. -/
def decodeMarks (l : List Char) : Option (List (Nat × Nat) × List Char) :=
  decodeMarksWithin (l.length + 1) l

theorem decodeMarksWithin_hostMarksKeyChars : ∀ (m : List (Nat × Nat)) (fuel : Nat) (x : List Char),
    m.length < fuel → decodeMarksWithin fuel (hostMarksKeyChars m ++ '@' :: x) = some (m, x)
  | [], Nat.succ _, x, _ => by simp [hostMarksKeyChars, decodeMarksWithin]
  | (depth, token) :: rest, Nat.succ fuel, x, h => by
      have hr : rest.length < fuel := by simp at h; omega
      have hchars : hostMarksKeyChars ((depth, token) :: rest) ++ '@' :: x =
          'h' :: (unaryKeyChars depth ++ (unaryKeyChars token ++ (hostMarksKeyChars rest ++ '@' :: x))) := by
        simp [hostMarksKeyChars, List.append_assoc]
      rw [hchars]
      simp [decodeMarksWithin, decodeUnary_unaryKeyChars, decodeMarksWithin_hostMarksKeyChars rest fuel x hr]

theorem length_le_hostMarksKeyChars : ∀ (m : List (Nat × Nat)), m.length ≤ (hostMarksKeyChars m).length
  | [] => Nat.le_refl _
  | (_, _) :: rest => by
      have := length_le_hostMarksKeyChars rest
      simp [hostMarksKeyChars]
      omega

theorem decodeMarks_hostMarksKeyChars (m : List (Nat × Nat)) (x : List Char) :
    decodeMarks (hostMarksKeyChars m ++ '@' :: x) = some (m, x) := by
  unfold decodeMarks
  apply decodeMarksWithin_hostMarksKeyChars
  have := length_le_hostMarksKeyChars m
  simp
  omega

/-- THE DECODER: the typed key a string is the text of, if any. Total, and evaluated by the kernel. -/
def decodeKey (s : String) : Option AliasChaseFields :=
  match decodeMarks s.toList with
  | none => none
  | some (host, afterHost) =>
      match decodeMarks afterHost with
      | none => none
      | some (component, rest) => some { hostMarks := host, componentMarks := component, remainder := String.ofList rest }

theorem decodeKey_fieldsText (k : AliasChaseFields) : decodeKey k.legacyText = some k := by
  obtain ⟨h, c, r⟩ := k
  have hchars : (AliasChaseFields.legacyText ⟨h, c, r⟩).toList = hostMarksKeyChars h ++ '@' :: (hostMarksKeyChars c ++ '@' :: r.toList) := by
    simp [AliasChaseFields.legacyText, hostMarksPrefix, String.toList_append, String.toList_ofList, List.append_assoc]
  simp [decodeKey, hchars, decodeMarks_hostMarksKeyChars, String.ofList_toList]

/-- The entry a former string is: decoded, and kept as the key only when the key is written as it. -/
def fromText (s : String) : AliasChaseKey :=
  match h : decodeKey s with
  | some k =>
      if hk : k.legacyText = s then .key k
      else .raw s (fun k' hk' => hk (by
        subst hk'
        rw [decodeKey_fieldsText] at h
        cases h
        rfl))
  | none => .raw s (fun k' hk' => by
      subst hk'
      rw [decodeKey_fieldsText] at h
      cases h)

/-- EVERY string round-trips through the production visit type. -/
theorem text_fromText (s : String) : keyText (fromText s) = s := by
  unfold fromText
  split
  · split
    · next hk => exact hk
    · rfl
  · rfl

/-- Every production visit, including a raw one, also round-trips. -/
theorem fromText_keyText (k : AliasChaseKey) : fromText (keyText k) = k :=
  keyText_inj (text_fromText _)

theorem fromText_eq_iff (x y : String) : fromText x = fromText y ↔ x = y := by
  constructor
  · intro h
    rw [← text_fromText x, ← text_fromText y, h]
  · exact congrArg fromText

/-- Translate each visit in place, including every malformed entry and duplicate. -/
def keysOf (xs : List String) : List AliasChaseKey := xs.map fromText

theorem map_keyText_keysOf (xs : List String) : (keysOf xs).map keyText = xs := by
  simp [keysOf, List.map_map, Function.comp_def, text_fromText]

theorem keysOf_map_keyText (vs : List AliasChaseKey) : keysOf (vs.map keyText) = vs := by
  simp [keysOf, List.map_map, Function.comp_def, fromText_keyText]

theorem keysOf_cons_keyText (k : AliasChaseKey) (xs : List String) : keysOf (keyText k :: xs) = k :: keysOf xs := by
  simp [keysOf, fromText_keyText]

theorem contains_keysOf (xs : List String) (k : AliasChaseKey) : (keysOf xs).contains k = xs.contains (keyText k) := by
  rw [Bool.eq_iff_iff]
  simp only [keysOf, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [text_fromText]
  · intro h
    exact ⟨keyText k, h, fromText_keyText k⟩

theorem contains_map_keyText (vs : List AliasChaseKey) (k : AliasChaseKey) :
    (vs.map keyText).contains (keyText k) = vs.contains k := by
  rw [← contains_keysOf, keysOf_map_keyText]

/-- THE CYCLE DECISION: a step is a revisit of a former list exactly when it is one of its keys. -/
theorem cycle_decision (xs : List String) (a : Algorithm) :
    (keysOf xs).contains (aliasChaseKey a) = xs.contains (legacyAliasChaseKey a) := by
  rw [contains_keysOf, keyText_aliasChaseKey]

/-! ## 4. The former chase bodies, frozen verbatim (HEAD `6b494372`)

`aliasStructureContext`, `EvalBody.aliasStepIsRuntime` and `EvalBody.resolveAliasChase` as they stood,
the route decision restated for owner decision C2-1 (2026-12-10: the member's name is no test, and a
receiver is read through its static structure); the correspondence is about the keys only.
The copies differ from HEAD's text only in their names (a `legacy` prefix), in the former key
(`legacyAliasChaseKey`), and in their two requests over texts: the former oracle answered
`EvalCall.aliasStepIsRuntime` and `EvalCall.resolveAliasChase` with visited lists of texts, so the frozen
bodies ask a former oracle (`lo.stepIsRuntime`, `lo.chase`) for them, and every other request, whose
call is unchanged, the current oracle `rec`. -/

/-- The former oracle of the chase's two requests over textual visited lists. -/
structure LegacyChaseOracle where
  stepIsRuntime : Algorithm → Expr → EvalCtx → List String → EvalM Bool
  chase : Bool → Bool → Algorithm → EvalCtx → List String → Option (Algorithm × PropDef) → EvalM AliasChaseEnd

def legacyAliasStructureContext (followCarriers : Bool) (key : String) (visited : List String) : List String :=
  if followCarriers then [] else key :: visited

def legacyAliasStepIsRuntime (lo : LegacyChaseOracle) (rec : EvalRec) (step : Algorithm) (target : Expr) (ctx : EvalCtx) (visited : List String) : EvalM Bool := do
  if !target.isRuntimeAliasRow then return false
  match target with
  | .dotMember receiver member _ none =>
      if receiver.isParamHeaded then return true
      if !receiver.isStaticAliasPath && !(DotMiss.ofName member == .algorithm) then return false
      -- A static receiver path's STRUCTURE is read through the STATIC structure chase within the ASKING
      -- chase's STRUCTURE context `visited` (ALIAS-UNIFY-1; `resolveAliasChase`): a path leading back
      -- into a structure computation in progress (`A = A.Algorithm`; `A = B.Algorithm` with `B = A`) is a
      -- cycle inside this decision, hence a route failure — for a link a runtime step, whose projection
      -- then re-enters its own flight (`demandCycle`, NEED-09) — never an unbounded re-entry of the
      -- decision; and a receiver whose static structure ends at a runtime-target alias is known only at
      -- run time, which nothing here projects. A computed receiver reads no alias structure.
      let structureOf : Algorithm → EvalCtx → EvalM (Option Algorithm) := fun a c => do
        match <- lo.chase false false a c visited none with
        | .identity found _ => pure (some found)
        | _ => .error (Error.illegalInEval aliasRuntimeReceiverMessage)
      match <- evalAttempt (if receiver.isStaticAliasPath then aliasRouteIsIntrinsicWith structureOf receiver member (ctx.push step)
          else rec.algorithmIntrinsicRoute receiver (ctx.push step)) with
      | .ok intrinsic => pure intrinsic
      | .error err => pure (aliasRouteFailureIsRuntime member err)
  | _ => pure true

def legacyResolveAliasChase (lo : LegacyChaseOracle) (rec : EvalRec) (followCarriers projectRuntime : Bool) (a : Algorithm) (ctx : EvalCtx) (visited : List String) (last : Option (Algorithm × PropDef)) : EvalM AliasChaseEnd :=
  match a with
  | .alias _ _ _ target _ reference =>
      if !followCarriers && !reference then pure (.identity a last)
      else do
        let key := legacyAliasChaseKey a
        if visited.contains key then
          .error (Error.illegalInEval aliasCycleMessage)
        else if (<- lo.stepIsRuntime a target ctx (legacyAliasStructureContext followCarriers key visited)) then
          if !projectRuntime then pure (.runtime a)
          else
            match <- runtimeAliasStepWith rec.projectNeedCallable a target ctx with
            | .terminal => pure (.valueView a)
            | .continue identity => lo.chase followCarriers projectRuntime identity ctx (key :: visited) none
        else do
          let staticStructure : Algorithm → EvalCtx → EvalM (Option Algorithm) := fun receiver stepCtx => do
            match <- lo.chase false false receiver stepCtx (legacyAliasStructureContext followCarriers key visited) none with
            | .identity found _ => pure (some found)
            | _ => pure none
          let next <- resolveAliasStepWith staticStructure a target ctx
          lo.chase followCarriers projectRuntime next.alg ctx (key :: visited) (some (next.owner, next.binding))
  | other => pure (.identity other last)

/-! ## 5. The bodies correspond -/

/-- The former oracle a CURRENT oracle answers with: a former visited list is read as its typed keys. -/
def LegacyChaseOracle.ofCurrent (rec : EvalRec) : LegacyChaseOracle where
  stepIsRuntime step target ctx xs := rec.aliasStepIsRuntime step target ctx (keysOf xs)
  chase followCarriers projectRuntime a ctx xs last := rec.resolveAliasChase followCarriers projectRuntime a ctx (keysOf xs) last

/-- The current oracle a FORMER oracle answers with: a typed visited list is passed as its texts; every
    other request goes to `rec`. -/
def LegacyChaseOracle.toCurrent (lo : LegacyChaseOracle) (rec : EvalRec) : EvalRec := fun c =>
  match c with
  | .aliasStepIsRuntime step target ctx vs => lo.stepIsRuntime step target ctx (vs.map keyText)
  | .resolveAliasChase followCarriers projectRuntime a ctx vs last =>
      lo.chase followCarriers projectRuntime a ctx (vs.map keyText) last
  | c => rec c

theorem keysOf_structureContext (followCarriers : Bool) (k : AliasChaseKey) (xs : List String) :
    keysOf (legacyAliasStructureContext followCarriers (keyText k) xs) = aliasStructureContext followCarriers k (keysOf xs) := by
  cases followCarriers
  · exact keysOf_cons_keyText k xs
  · rfl

theorem map_structureContext (followCarriers : Bool) (k : AliasChaseKey) (vs : List AliasChaseKey) :
    (aliasStructureContext followCarriers k vs).map keyText = legacyAliasStructureContext followCarriers (keyText k) (vs.map keyText) := by
  cases followCarriers <;> rfl

/-- The former route decision over a current oracle's answers is the current one on the keys, for
    EVERY former visited list. -/
theorem legacyAliasStepIsRuntime_ofCurrent (rec : EvalRec) (step : Algorithm) (target : Expr) (ctx : EvalCtx) (xs : List String) :
    legacyAliasStepIsRuntime (.ofCurrent rec) rec step target ctx xs = EvalBody.aliasStepIsRuntime rec step target ctx (keysOf xs) :=
  rfl

/-- THE FORMER CHASE STEP over a current oracle's answers IS the current step on the keys, for EVERY
    current oracle and EVERY former visited list (malformed and duplicate entries included): the same
    cycle decision, route decision, projection and next request, so the same outcome, error and state. -/
theorem legacyResolveAliasChase_ofCurrent (rec : EvalRec) (followCarriers projectRuntime : Bool) (a : Algorithm) (ctx : EvalCtx)
    (xs : List String) (last : Option (Algorithm × PropDef)) :
    legacyResolveAliasChase (.ofCurrent rec) rec followCarriers projectRuntime a ctx xs last =
      EvalBody.resolveAliasChase rec followCarriers projectRuntime a ctx (keysOf xs) last := by
  cases a with
  | alias p o pr target d reference =>
    unfold legacyResolveAliasChase EvalBody.resolveAliasChase
    simp only [← keyText_aliasChaseKey, ← contains_keysOf, LegacyChaseOracle.ofCurrent, keysOf_structureContext,
      keysOf_cons_keyText]
    rfl
  | mk => rfl
  | conditional => rfl
  | builtin => rfl

/-- … stated on the run from any state. -/
theorem legacyResolveAliasChase_ofCurrent_runState (rec : EvalRec) (followCarriers projectRuntime : Bool) (a : Algorithm)
    (ctx : EvalCtx) (xs : List String) (last : Option (Algorithm × PropDef)) (s : EvalState) :
    (legacyResolveAliasChase (.ofCurrent rec) rec followCarriers projectRuntime a ctx xs last).runState s =
      (EvalBody.resolveAliasChase rec followCarriers projectRuntime a ctx (keysOf xs) last).runState s := by
  rw [legacyResolveAliasChase_ofCurrent]

/-- The current route decision over a former oracle's translation is the former one on the texts. -/
theorem aliasStepIsRuntime_toCurrent (lo : LegacyChaseOracle) (rec : EvalRec) (step : Algorithm) (target : Expr) (ctx : EvalCtx)
    (vs : List AliasChaseKey) :
    EvalBody.aliasStepIsRuntime (lo.toCurrent rec) step target ctx vs = legacyAliasStepIsRuntime lo rec step target ctx (vs.map keyText) :=
  rfl

/-- THE CURRENT CHASE STEP over a FORMER oracle's translation IS the former step on the texts, for EVERY
    former oracle and every typed visited list. -/
theorem resolveAliasChase_toCurrent (lo : LegacyChaseOracle) (rec : EvalRec) (followCarriers projectRuntime : Bool) (a : Algorithm)
    (ctx : EvalCtx) (vs : List AliasChaseKey) (last : Option (Algorithm × PropDef)) :
    EvalBody.resolveAliasChase (lo.toCurrent rec) followCarriers projectRuntime a ctx vs last =
      legacyResolveAliasChase lo rec followCarriers projectRuntime a ctx (vs.map keyText) last := by
  cases a with
  | alias p o pr target d reference =>
    unfold legacyResolveAliasChase EvalBody.resolveAliasChase
    simp only [← keyText_aliasChaseKey, contains_map_keyText, ← map_structureContext, ← List.map_cons]
    rfl
  | mk => rfl
  | conditional => rfl
  | builtin => rfl

/-- Every former route oracle sees its original list, including raw entries, after translation. -/
theorem legacyAliasStepIsRuntime_toCurrent (lo : LegacyChaseOracle) (rec : EvalRec)
    (step : Algorithm) (target : Expr) (ctx : EvalCtx) (xs : List String) :
    legacyAliasStepIsRuntime lo rec step target ctx xs =
      EvalBody.aliasStepIsRuntime (lo.toCurrent rec) step target ctx (keysOf xs) := by
  rw [aliasStepIsRuntime_toCurrent, map_keyText_keysOf]

/-- Every former chase oracle sees its original list in each recursive request. Equality in
    `EvalM` includes the state on success, error and incompleteness. -/
theorem legacyResolveAliasChase_toCurrent (lo : LegacyChaseOracle) (rec : EvalRec)
    (followCarriers projectRuntime : Bool) (a : Algorithm) (ctx : EvalCtx) (xs : List String)
    (last : Option (Algorithm × PropDef)) :
    legacyResolveAliasChase lo rec followCarriers projectRuntime a ctx xs last =
      EvalBody.resolveAliasChase (lo.toCurrent rec) followCarriers projectRuntime a ctx (keysOf xs) last := by
  rw [resolveAliasChase_toCurrent, map_keyText_keysOf]

/-! ## 6. The former evaluator

The evaluator whose chase steps are the frozen former bodies, with visited lists passed from step to step
as TEXTS (its former oracle at each fuel is its own former chase at the fuel below), and whose every other
step is the current `evalStep`. A chase request a current body makes (`resolveAliasTarget` and the other
entries start from `[]`) reaches the former bodies as the texts of its list. -/

/-- One step of the former evaluator over its former oracle `lo` and its answers `rec`. -/
def formerStep (lo : LegacyChaseOracle) (rec : EvalRec) : EvalRec := fun c =>
  match c with
  | .aliasStepIsRuntime step target ctx vs => legacyAliasStepIsRuntime lo rec step target ctx (vs.map keyText)
  | .resolveAliasChase followCarriers projectRuntime a ctx vs last =>
      legacyResolveAliasChase lo rec followCarriers projectRuntime a ctx (vs.map keyText) last
  | c => evalStep rec c

/-- THE FORMER EVALUATOR at a fuel: its answers to calls, and its own former chase over textual lists. -/
def formerFuel : Nat → EvalRec × LegacyChaseOracle
  | 0 => (fun _ => EvalM.incomplete, ⟨fun _ _ _ _ => EvalM.incomplete, fun _ _ _ _ _ _ => EvalM.incomplete⟩)
  | Nat.succ n =>
      (fun c => (formerStep (formerFuel n).2 (formerFuel n).1 c).normalizeIncomplete,
       ⟨fun step target ctx xs =>
          (legacyAliasStepIsRuntime (formerFuel n).2 (formerFuel n).1 step target ctx xs).normalizeIncomplete,
        fun followCarriers projectRuntime a ctx xs last =>
          (legacyResolveAliasChase (formerFuel n).2 (formerFuel n).1 followCarriers projectRuntime a ctx xs last).normalizeIncomplete⟩)

/-- The former step over a current oracle's former oracle is `evalStep`. -/
theorem formerStep_ofCurrent (rec : EvalRec) : formerStep (.ofCurrent rec) rec = evalStep rec := by
  funext c
  cases c
  case aliasStepIsRuntime step target ctx vs =>
    show legacyAliasStepIsRuntime _ _ _ _ _ _ = EvalBody.aliasStepIsRuntime _ _ _ _ _
    rw [legacyAliasStepIsRuntime_ofCurrent, keysOf_map_keyText]
  case resolveAliasChase followCarriers projectRuntime a ctx vs last =>
    show legacyResolveAliasChase _ _ _ _ _ _ _ _ = EvalBody.resolveAliasChase _ _ _ _ _ _ _
    rw [legacyResolveAliasChase_ofCurrent, keysOf_map_keyText]
  all_goals rfl

/-- THE FORMER EVALUATOR IS THE PRODUCTION EVALUATOR, at every fuel: the same answer to every call —
    outcome, error and state alike, so the same first alias cycle — and its own former chase over any
    textual list is the production chase over the list's keys. -/
theorem formerFuel_eq : ∀ n, formerFuel n = (evalFuel n, LegacyChaseOracle.ofCurrent (evalFuel n))
  | 0 => rfl
  | Nat.succ n => by
    have ih := formerFuel_eq n
    simp only [formerFuel, ih, formerStep_ofCurrent, legacyAliasStepIsRuntime_ofCurrent, legacyResolveAliasChase_ofCurrent]
    rfl

theorem formerFuel_call (n : Nat) (c : EvalCall) : (formerFuel n).1 c = evalFuel n c := by
  rw [formerFuel_eq]

theorem formerFuel_chase (n : Nat) (followCarriers projectRuntime : Bool) (a : Algorithm) (ctx : EvalCtx) (xs : List String)
    (last : Option (Algorithm × PropDef)) :
    (formerFuel n).2.chase followCarriers projectRuntime a ctx xs last =
      evalFuel n (.resolveAliasChase followCarriers projectRuntime a ctx (keysOf xs) last) := by
  rw [formerFuel_eq]
  rfl

end KatLang.AliasChaseKeyCorrespondence
