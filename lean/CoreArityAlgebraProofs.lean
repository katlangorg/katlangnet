/-
Proofs and executable checks for CoreArityAlgebra.

The definitions live in CoreArityAlgebra.lean. This file contains the
small laws, edge-case checks, and binding examples used by the paper and by
reviewers to validate the algebra.
-/

import CoreArityAlgebra

namespace CoreArityAlgebra

mutual
  def Val.decEq : (a b : Val) -> Decidable (a = b)
    | .atom m, .atom n =>
        if h : m = n then .isTrue (by rw [h]) else .isFalse (by intro he; cases he; exact h rfl)
    | .seq xs, .seq ys =>
        match Val.decEqList xs ys with
        | .isTrue h => .isTrue (by rw [h])
        | .isFalse h => .isFalse (by intro he; cases he; exact h rfl)
    | .list xs, .list ys =>
        match Val.decEqList xs ys with
        | .isTrue h => .isTrue (by rw [h])
        | .isFalse h => .isFalse (by intro he; cases he; exact h rfl)
    | .atom _, .seq _ => .isFalse (by intro he; cases he)
    | .atom _, .list _ => .isFalse (by intro he; cases he)
    | .seq _, .atom _ => .isFalse (by intro he; cases he)
    | .seq _, .list _ => .isFalse (by intro he; cases he)
    | .list _, .atom _ => .isFalse (by intro he; cases he)
    | .list _, .seq _ => .isFalse (by intro he; cases he)

  def Val.decEqList : (xs ys : List Val) -> Decidable (xs = ys)
    | [], [] => .isTrue rfl
    | [], _ :: _ => .isFalse (by intro he; cases he)
    | _ :: _, [] => .isFalse (by intro he; cases he)
    | x :: xs, y :: ys =>
        match Val.decEq x y, Val.decEqList xs ys with
        | .isTrue hx, .isTrue ht => .isTrue (by rw [hx, ht])
        | .isFalse hx, _ => .isFalse (by intro he; cases he; exact hx rfl)
        | _, .isFalse ht => .isFalse (by intro he; cases he; exact ht rfl)
end

instance : DecidableEq Val := Val.decEq

theorem sequenceItems?_seq (xs : Supply) : sequenceItems? (Val.seq xs) = some xs := rfl

theorem listItems?_list (xs : Supply) : listItems? (Val.list xs) = some xs := rfl

/-! ## Shared openable-structure projection (`structureItems?`)

`structureItems?` unifies the openable halves of `sequenceItems?` and
`listItems?`: both collection kinds project to their immediate items, and an
atom is not an openable structure. It mirrors, by construction (no Lean theorem relates the
algebra's `Val` to `Result`), the full model's `Result.structureItems?`, whose total extension
`Result.spreadItems` is the opening the unpacking receiver applies (`bindNeedOne`'s `.unpack`
arm). The parallel `Result`-side laws are `structureItems_listValue` /
`structureItems_sequenceValue` / `structureItems_atom` / `spreadItems_extends_structureItems`
(`KatLangArityLaws.lean`).
-/

theorem structureItems?_seq (xs : Supply) :
    structureItems? (Val.seq xs) = some xs := rfl

theorem structureItems?_list (xs : Supply) :
    structureItems? (Val.list xs) = some xs := rfl

theorem structureItems?_atom (n : Int) :
    structureItems? (Val.atom n) = none := rfl

/-- On sequence values the shared projection agrees with the kind-specific
one. -/
theorem structureItems?_eq_sequenceItems?_on_seq (xs : Supply) :
    structureItems? (Val.seq xs) = sequenceItems? (Val.seq xs) := rfl

/-- On list values the shared projection agrees with the kind-specific one. -/
theorem structureItems?_eq_listItems?_on_list (xs : Supply) :
    structureItems? (Val.list xs) = listItems? (Val.list xs) := rfl

/-- The structural projection with a one-item fallback is exactly the total
item view: `open` treats a non-structure as one item, and `openLoneStructure`
opens a single received value through this same expression. -/
theorem structureItems?_getD_eq_items (v : Val) :
    (structureItems? v).getD [v] = items v := by
  cases v <;> rfl

theorem items_seq (xs : Supply) : items (Val.seq xs) = xs := rfl

/-- Spread opens one LIST boundary exactly like one sequence boundary
(`[1, 2, 3]*` supplies the items). -/
theorem items_list (xs : Supply) : items (Val.list xs) = xs := rfl

/-- Spreading the empty sequence contributes no items. -/
theorem items_empty :
    items (Val.seq []) = [] := rfl

/-- Spreading the empty list contributes no items either. -/
theorem items_empty_list :
    items (Val.list []) = [] := rfl

/-- The two empty structures are exactly the zero-item spreads: `()` and `[]`
are the only values whose spread contributes nothing. -/
theorem items_eq_nil_iff (v : Val) :
    items v = [] ↔ v = Val.seq [] ∨ v = Val.list [] := by
  cases v with
  | atom n => simp [items]
  | seq xs => simp [items]
  | list xs => simp [items]

/-- Generic zero-item-spread neutrality at the supply level: a spread that
contributes no items leaves the surrounding item supply unchanged. -/
theorem open_zero_items_neutral {v : Val} (h : items v = [])
    (before after : Supply) :
    before ++ items v ++ after = before ++ after := by
  rw [h]; simp

/-- An empty spread contributes nothing to a surrounding item supply. -/
theorem spread_empty_neutral (before after : Supply) :
    before ++ items (Val.seq []) ++ after = before ++ after :=
  open_zero_items_neutral items_empty before after

/-- The list twin: `[]*` contributes nothing to a surrounding item supply. -/
theorem spread_empty_list_neutral (before after : Supply) :
    before ++ items (Val.list []) ++ after = before ++ after :=
  open_zero_items_neutral items_empty_list before after

theorem seq_items_seq (xs : Supply) : Val.seq (items (Val.seq xs)) = Val.seq xs := rfl

theorem seq_items_atom (n : Int) : Val.seq (items (Val.atom n)) = Val.seq [Val.atom n] := rfl

example : Val.seq (items (Val.atom 7)) ≠ Val.atom 7 := by decide

example : (Val.seq [Val.atom 1, Val.atom 2]) = (Val.seq [Val.atom 1, Val.atom 2]) := rfl

theorem nesting_matters :
    Val.seq [Val.atom 1, Val.seq [Val.atom 2, Val.atom 3]]
      ≠ Val.seq [Val.seq [Val.atom 1, Val.atom 2], Val.atom 3] := by
  decide

/-- A list value never equals the sequence value with the same elements: the
two collection kinds stay distinct. -/
theorem list_ne_seq (xs : Supply) : Val.list xs ≠ Val.seq xs := by
  intro he; cases he

theorem normalize_atom (n : Int) : normalize (Val.atom n) = Val.atom n := rfl

theorem normalize_empty : normalize (Val.seq []) = Val.seq [] := rfl

theorem normalize_singleton (v : Val) : normalize (Val.seq [v]) = normalize v := rfl

theorem normalize_nested_empty_collapses :
    normalize (Val.seq [Val.seq []]) = Val.seq [] := rfl

theorem normalize_deep_nested_empty_collapses :
  normalize (Val.seq [Val.seq [Val.seq []]]) = Val.seq [] := rfl

theorem normalize_keeps_pair (a b : Val) :
    normalize (Val.seq [a, b]) = Val.seq [normalize a, normalize b] := rfl

/-- List normalization is element-wise only: the boundary never collapses,
so `[7]` stays `[7]` and `[]` stays `[]`. -/
theorem normalize_list_exact (xs : Supply) :
    normalize (Val.list xs) = Val.list (normalizeList xs) := rfl

theorem normalize_singleton_list_kept (v : Val) :
    normalize (Val.list [v]) = Val.list [normalize v] := rfl

theorem capture_eq_normalize_seq (xs : Supply) :
    capture xs = normalize (Val.seq xs) := rfl

theorem capture_empty : capture [] = Val.seq [] := rfl

theorem capture_singleton (v : Val) : capture [v] = normalize v := rfl

theorem capture_singleton_empty : capture [Val.seq []] = Val.seq [] := rfl

theorem capture_singleton_atom (n : Int) : capture [Val.atom n] = Val.atom n := rfl

theorem capture_pair (a b : Val) :
    capture [a, b] = Val.seq [normalize a, normalize b] := rfl

/-- For EVERY atom, the singleton capture is the atom itself, never a one-item sequence
(generalized from the atom `1`, R8/X-13). -/
theorem capture_singleton_atom_ne_seq (n : Int) :
    capture [Val.atom n] ≠ Val.seq [Val.atom n] := by
  rw [capture_singleton_atom]
  intro h
  cases h

/-- For EVERY pair, the sequence view of its capture is the pair of normalized items
(generalized from the atoms `1, 2`, R8/X-13). -/
theorem sequenceItems?_capture_pair (a b : Val) :
    sequenceItems? (capture [a, b]) = some [normalize a, normalize b] := rfl

/-- For EVERY atom, the singleton capture has no sequence view (generalized from the atom `1`,
R8/X-13). -/
theorem sequenceItems?_capture_singleton_atom (n : Int) :
    sequenceItems? (capture [Val.atom n]) = none := rfl

/-! ## Zero-item-spread neutrality (`()*` and `[]*`)

`Val.seq []` is the empty sequence value `()` and `Val.list []` is the empty
list value `[]`; their item views are the supplies of the explicit spreads
`()*` and `[]*`, and both contribute zero items (`items_empty`,
`items_empty_list` — by `items_eq_nil_iff` they are the only such values).
The theorems below lift that neutrality to the two receiver-purpose
materializations: `capture`, the canonical written-construction boundary, and
`collect`, the collecting-binding boundary. The core model does not model root
output, so the claims here are about item supplies and materialized values,
not output emission.
-/

/-- Generic neutral open at the capture boundary: any zero-item spread leaves
the captured value unchanged wherever it is inserted. -/
theorem capture_zero_item_spread_neutral {v : Val} (h : items v = [])
    (before after : Supply) :
    capture (before ++ items v ++ after) = capture (before ++ after) :=
  congrArg capture (open_zero_items_neutral h before after)

/-- Generic neutral open at the segment-collection boundary: any zero-item
spread leaves the collected list unchanged wherever it is inserted
(`first, *rest = 1, 2, ()*` collects `rest = [2]`). -/
theorem collect_zero_item_spread_neutral {v : Val} (h : items v = [])
    (before after : Supply) :
    collect (before ++ items v ++ after) = collect (before ++ after) :=
  congrArg collect (open_zero_items_neutral h before after)

/-- An empty spread is neutral at a canonical capture or written-construction
boundary: `()*` contributes no items to the surrounding supply, so the
captured value is unchanged wherever the empty spread is inserted. -/
theorem capture_empty_spread_neutral
    (before after : Supply) :
    capture (before ++ items (Val.seq []) ++ after) =
      capture (before ++ after) :=
  capture_zero_item_spread_neutral items_empty before after

/-- The list twin: the empty-list spread `[]*` is equally neutral at the
capture boundary. -/
theorem capture_empty_list_spread_neutral
    (before after : Supply) :
    capture (before ++ items (Val.list []) ++ after) =
      capture (before ++ after) :=
  capture_zero_item_spread_neutral items_empty_list before after

/-- `(n, ()*) == n`. `Val.seq []` is the empty sequence value `()`,
`items (Val.seq [])` is its explicit spread `()*`, and the surrounding
`capture` is the canonical written-construction boundary. The spread
contributes zero items, so the boundary captures the one-item supply
`[Val.atom n]`, and singleton normalization returns the number itself
(`capture_singleton_atom`). The claim would not hold for the raw constructor:
`Val.seq [Val.atom n]` is deliberately distinct from `Val.atom n` before
normalization (`capture_singleton_atom_ne_seq`). -/
theorem capture_atom_empty_spread (n : Int) :
    capture ([Val.atom n] ++ items (Val.seq [])) = Val.atom n := by
  calc
    capture ([Val.atom n] ++ items (Val.seq []))
        = capture [Val.atom n] := by
          simpa using capture_empty_spread_neutral [Val.atom n] []
    _ = Val.atom n := capture_singleton_atom n

/-- `(n, []*) == n`: the list twin of `capture_atom_empty_spread` — the
empty-list spread is just as invisible to the captured value, even though the
unspread `[]` itself is a visible one-item value. -/
theorem capture_atom_empty_list_spread (n : Int) :
    capture ([Val.atom n] ++ items (Val.list [])) = Val.atom n := by
  calc
    capture ([Val.atom n] ++ items (Val.list []))
        = capture [Val.atom n] := by
          simpa using capture_empty_list_spread_neutral [Val.atom n] []
    _ = Val.atom n := capture_singleton_atom n

/-- `openLoneStructure` on a single-value supply is definitionally the shared
structural projection with a one-item fallback — the full model's deconstruction
receiver opens through `Result.spreadItems value`, which is
`(Result.structureItems? value).getD [value]` (`spreadItems_extends_structureItems`). -/
theorem openLoneStructure_single_eq_structureItems?_getD (v : Val) :
    openLoneStructure [v] = (structureItems? v).getD [v] := rfl

theorem openLoneStructure_empty : openLoneStructure [] = [] := rfl

theorem openLoneStructure_singleSeq (xs : Supply) :
    openLoneStructure [Val.seq xs] = xs := rfl

/-- Deconstruction opens a lone LIST exactly like a lone sequence value. -/
theorem openLoneStructure_singleList (xs : Supply) :
    openLoneStructure [Val.list xs] = xs := rfl

theorem openLoneStructure_singleAtom (n : Int) :
    openLoneStructure [Val.atom n] = [Val.atom n] := rfl

theorem openLoneStructure_multi (a b : Val) (rest : Supply) :
    openLoneStructure (a :: b :: rest) = a :: b :: rest := rfl

/-- The shared-projection implementation is extensionally identical to the
previous explicit sequence/list case split, for every possible supply. -/
theorem openLoneStructure_eq_explicit (xs : Supply) :
    openLoneStructure xs =
      match xs with
      | [Val.seq ys] => ys
      | [Val.list ys] => ys
      | other => other := by
  cases xs with
  | nil => rfl
  | cons v tail =>
      cases tail with
      | nil => cases v <;> rfl
      | cons w rest => simp [openLoneStructure]

theorem openLoneStructure_nested_empty_opens_one_boundary :
    openLoneStructure [Val.seq [Val.seq []]] = [Val.seq []] := rfl

/-! ## Lone-structure characterization (`loneStructure`)

`loneStructure` picks out exactly the supplies `openLoneStructure` rewrites —
a single sequence value or a single exact list value. The receiver theorems
later in this file split the whole receiver story on this predicate: outside
lone structures the call and deconstruction receivers agree; on lone
structures they never share a successful binding.
-/

theorem loneStructure_lone_seq (xs : Supply) :
    loneStructure [Val.seq xs] = true := rfl

theorem loneStructure_lone_list (xs : Supply) :
    loneStructure [Val.list xs] = true := rfl

theorem loneStructure_nil : loneStructure [] = false := rfl

theorem loneStructure_lone_atom (n : Int) :
    loneStructure [Val.atom n] = false := rfl

theorem loneStructure_multi (a b : Val) (rest : Supply) :
    loneStructure (a :: b :: rest) = false := rfl

/-- On single-value supplies the predicate is exactly "the value is an
openable structure". -/
theorem loneStructure_singleton (v : Val) :
    loneStructure [v] = (structureItems? v).isSome := rfl

/-- Specification: `loneStructure` holds exactly on `[Val.seq ys]` and
`[Val.list ys]` supplies. -/
theorem loneStructure_eq_true_iff (xs : Supply) :
    loneStructure xs = true ↔
      (∃ ys, xs = [Val.seq ys]) ∨ (∃ ys, xs = [Val.list ys]) := by
  constructor
  · intro h
    cases xs with
    | nil => exact Bool.noConfusion h
    | cons a t =>
      cases t with
      | cons b t2 => exact Bool.noConfusion h
      | nil =>
        cases a with
        | atom n => exact Bool.noConfusion h
        | seq ys => exact Or.inl ⟨ys, rfl⟩
        | list ys => exact Or.inr ⟨ys, rfl⟩
  · rintro (⟨ys, rfl⟩ | ⟨ys, rfl⟩) <;> rfl

/-- Outside the lone-structure shape, deconstruction's supply preparation is
the identity: nothing but a lone structure is ever opened. -/
theorem openLoneStructure_of_not_loneStructure {xs : Supply}
    (h : loneStructure xs = false) :
    openLoneStructure xs = xs := by
  cases xs with
  | nil => rfl
  | cons a t =>
    cases t with
    | cons b t2 => rfl
    | nil =>
      cases a with
      | atom n => rfl
      | seq ys => exact Bool.noConfusion h
      | list ys => exact Bool.noConfusion h

/-! ## Exact segment collection (`collect`)

`collect : Supply -> ListValue` is the collecting-binding operation.
The laws below establish the required exactness properties: stable result
kind, exact length and elements, singleton preservation, the open/collect
round trip, and provenance independence. They intentionally supersede the
pre-list `captureVariadic := capture` coincidence model.
-/

/-- Stable result kind + exact elements: `collect` always produces the exact
list of precisely the assigned items (`listItems?` is total on collect
results — a section law that `capture` deliberately fails on singletons). -/
theorem collect_is_list (xs : Supply) : listItems? (collect xs) = some xs := rfl

/-- Exact length: collecting never adds, drops, or merges items. -/
theorem collect_length (xs : Supply) : (items (collect xs)).length = xs.length := rfl

/-- Zero assigned items collect to the empty list `[]` — a visible exact
value, never the empty sequence value `()`. -/
theorem collect_empty : collect [] = Val.list [] := rfl

theorem collect_empty_ne_empty_seq : collect [] ≠ Val.seq [] := by decide

/-- Singleton preservation: one assigned item collects to the one-element
list `[v]`, for every value kind. -/
theorem collect_singleton (v : Val) : collect [v] = Val.list [v] := rfl

/-- Singleton preservation for a grouped sequence value of ANY payload:
`first, *rest = 1, (…)` collects `rest = [(…)]`. -/
theorem collect_singleton_seq (ys : Supply) :
    collect [Val.seq ys] = Val.list [Val.seq ys] := rfl

/-- Singleton preservation for an exact list value of ANY payload:
`first, *rest = 1, […]` collects `rest = [[…]]`. -/
theorem collect_singleton_list (ys : Supply) :
    collect [Val.list ys] = Val.list [Val.list ys] := rfl

example : collect [Val.atom 7] = Val.list [Val.atom 7] := rfl
example : collect [Val.seq []] = Val.list [Val.seq []] := rfl
example : collect [Val.list []] = Val.list [Val.list []] := rfl
example : collect [Val.seq [Val.atom 2, Val.atom 3]]
    = Val.list [Val.seq [Val.atom 2, Val.atom 3]] := rfl
example : collect [Val.list [Val.atom 2, Val.atom 3]]
    = Val.list [Val.list [Val.atom 2, Val.atom 3]] := rfl

/-- No value is an element of its own payload list: an element of `ys` is
structurally smaller than `Val.seq ys`. -/
theorem mem_ne_seq {w : Val} {ys : List Val} (h : w ∈ ys) : w ≠ Val.seq ys := by
  intro he
  have hlt : sizeOf w < sizeOf ys := List.sizeOf_lt_of_mem h
  have hsz : sizeOf (Val.seq ys) = 1 + sizeOf ys := by simp
  rw [he, hsz] at hlt
  omega

/-- The list twin of `mem_ne_seq`. -/
theorem mem_ne_list {w : Val} {ys : List Val} (h : w ∈ ys) : w ≠ Val.list ys := by
  intro he
  have hlt : sizeOf w < sizeOf ys := List.sizeOf_lt_of_mem h
  have hsz : sizeOf (Val.list ys) = 1 + sizeOf ys := by simp
  rw [he, hsz] at hlt
  omega

/-- A singleton collected segment is NEVER erased to its item: `collect [v] ≠ v`. This is
the load-bearing difference from canonical capture (`capture [v] = normalize v`),
and what keeps one remaining structured row distinct from the row's own
elements. -/
theorem collect_singleton_ne_item (v : Val) : collect [v] ≠ v := by
  intro he
  exact absurd he.symm (mem_ne_list List.mem_cons_self)

/-- `collect` and `capture` are different operations on the same supply. -/
theorem collect_singleton_atom_ne_capture (n : Int) :
    collect [Val.atom n] ≠ capture [Val.atom n] := by
  intro he
  rw [capture_singleton_atom] at he
  exact collect_singleton_ne_item (Val.atom n) he

/-! ### Round-trip laws

The three receiver-purpose operations compose as partial inverses, each on
its own domain:

* `spread ∘ collect = id` on supplies — `items_collect`;
* `collect ∘ open = id` on exact list values — `collect_items_list`;
* `capture ∘ open = id` on canonical non-list values —
  `capture_items_of_canonical_non_list` (later in this file; spreading a list and
  re-CAPTURING converts it to the sequence world, `capture_items_of_list`,
  so the unrestricted claim would be false).
-/

/-- Open/collect round trip: surface spread (`items`, the `open` operation)
re-supplies EXACTLY the collected items, so collecting-parameter forwarding
(`Forward(*items) = Target(items*)`) is ordinary list spread. -/
theorem items_collect (xs : Supply) : items (collect xs) = xs := rfl

/-- Collect/open round trip on the list side: re-collecting a spread list's
items reproduces the list exactly — `collect ∘ open = id` on exact list values (`collect` is a
left inverse of `open` there; the section property `open ∘ collect = id` is `items_collect`).
Definitionally trivial; in the algebra, a collector that re-collects a collected list's spread
observes the original list. -/
theorem collect_items_list (xs : Supply) :
    collect (items (Val.list xs)) = Val.list xs := rfl

/-- Collecting the concatenation of two spread supplies is exactly the list of those items —
the instance `xs := items a ++ items b` of `collect`'s definition. (Provenance independence needs
no theorem: `collect` takes a `Supply`, which records no provenance.) -/
theorem collect_spread_concat_exact (a b : Val) :
    collect (items a ++ items b) = Val.list (items a ++ items b) := rfl

/-- Congruence: equal supplies collect equal lists (`collect` is a function of its supply; a
`Supply` records no provenance). -/
theorem collect_congr {xs ys : Supply} (h : xs = ys) : collect xs = collect ys :=
  congrArg collect h

/-- Grouped and spread supplies collect DIFFERENT values: `collect` of one
grouped sequence value is the one-element list holding it, never the collect
of its stored items (unless the sequence were its own element, which the
structural order excludes). Supersedes the obsolete coincidence
`captureVariadic [Val.seq ys] = captureVariadic ys` of the pre-list model. -/
theorem collect_lone_seq_ne_collect_items (ys : Supply) :
    collect [Val.seq ys] ≠ collect (items (Val.seq ys)) := by
  intro he
  have hpay : [Val.seq ys] = ys := by
    simpa [collect, items] using he
  cases ys with
  | nil => cases hpay
  | cons w t =>
      have hw : Val.seq (w :: t) = w := by
        have := List.cons.inj hpay
        exact this.1
      have ht : t = [] := by
        have := List.cons.inj hpay
        simpa using this.2.symm
      subst ht
      exact absurd hw.symm (mem_ne_seq List.mem_cons_self)

/-- The list twin: a grouped list argument and its spread items collect
different values as well. -/
theorem collect_lone_list_ne_collect_items (ys : Supply) :
    collect [Val.list ys] ≠ collect (items (Val.list ys)) := by
  intro he
  have hpay : [Val.list ys] = ys := by
    simpa [collect, items] using he
  cases ys with
  | nil => cases hpay
  | cons w t =>
      have hw : Val.list (w :: t) = w := by
        have := List.cons.inj hpay
        exact this.1
      have ht : t = [] := by
        have := List.cons.inj hpay
        simpa using this.2.symm
      subst ht
      exact absurd hw.symm (mem_ne_list List.mem_cons_self)

/-! ## Binding checks

A call's supply is its argument items as they are: one item per non-spread
argument (`F(a, b, c)` supplies `[a, b, c]`) and the immediate items of each
explicitly spread operand (`F(A*)` supplies `items A`). -/

theorem collecting_tail :
    bindArgs [Pat.name "x", Pat.collecting "rest"] [Val.atom 1, Val.atom 2, Val.atom 3]
      = some [("x", Val.atom 1), ("rest", Val.list [Val.atom 2, Val.atom 3])] := by
  decide

theorem collecting_empty :
    bindArgs [Pat.name "x", Pat.collecting "rest"] [Val.atom 1]
      = some [("x", Val.atom 1), ("rest", Val.list [])] := by
  decide

theorem collecting_head :
    bindArgs [Pat.collecting "head", Pat.name "last"] [Val.atom 1, Val.atom 2, Val.atom 3]
      = some [("head", Val.list [Val.atom 1, Val.atom 2]), ("last", Val.atom 3)] := by
  decide

theorem collecting_middle :
    bindArgs [Pat.name "first", Pat.collecting "middle", Pat.name "last"]
        [Val.atom 1, Val.atom 2, Val.atom 3, Val.atom 4]
      = some [("first", Val.atom 1),
              ("middle", Val.list [Val.atom 2, Val.atom 3]),
              ("last", Val.atom 4)] := by
  decide

/-- A one-item collected segment stays a one-element list: no singleton collapse
(the pre-list model bound `rest = 2` here; exact collection binds `[2]`). -/
theorem collecting_singleton_collected :
    bindArgs [Pat.name "x", Pat.collecting "rest"] [Val.atom 1, Val.atom 2]
      = some [("x", Val.atom 1), ("rest", Val.list [Val.atom 2])] := by
  decide

/-! ### The exact collector law (September 2026): concrete checks

VALUES STAY VALUES. A collector collects exactly its allocated items and never
opens one: a non-spread argument is ONE item whatever its value — a sequence,
a list, or an empty value alike — and only explicit spread (`items`) supplies a
value's items. Fixed positions are allocated first and bind their items
unchanged. The theorems in this subsection are decided CHECKS of concrete shapes (the general
algebra forms are `bindArgs_lone_collecting`, `collector_lone_argument_is_one_item` and
`bindPats_collecting_split`); they are algebra theorems (`CoreArityAlgebra.*`), distinct from the
production allocation laws of `KatLangArityLaws.lean` (`lone_collector_collects_every_supplied_cell`). -/

/-- `Coll((1, 2))`: a lone sequence argument is ONE collected item. -/
theorem collector_lone_sequence_is_one_item :
    bindArgs [Pat.collecting "xs"] [Val.seq [Val.atom 1, Val.atom 2]]
      = some [("xs", Val.list [Val.seq [Val.atom 1, Val.atom 2]])] := by
  decide

/-- `Coll([1, 2])`: a lone list argument is ONE collected item, exactly like a
sequence. -/
theorem collector_lone_list_is_one_item :
    bindArgs [Pat.collecting "xs"] [Val.list [Val.atom 1, Val.atom 2]]
      = some [("xs", Val.list [Val.list [Val.atom 1, Val.atom 2]])] := by
  decide

/-- `Coll(())` / `Coll([])`: an empty value is still a value — one collected
item, never the zero-item supply of `Coll()`. -/
theorem collector_lone_empty_values_are_one_item :
    bindArgs [Pat.collecting "xs"] [Val.seq []]
      = some [("xs", Val.list [Val.seq []])]
    ∧ bindArgs [Pat.collecting "xs"] [Val.list []]
      = some [("xs", Val.list [Val.list []])]
    ∧ bindArgs [Pat.collecting "xs"] []
      = some [("xs", Val.list [])] := by
  decide

/-- `Coll((1, 2), 3)`: several supplied items are collected exactly. -/
theorem collector_many_items_are_exact :
    bindArgs [Pat.collecting "xs"] [Val.seq [Val.atom 1, Val.atom 2], Val.atom 3]
      = some [("xs", Val.list [Val.seq [Val.atom 1, Val.atom 2], Val.atom 3])] := by
  decide

/-- `Coll((1, 2)*)` / `Coll([1, 2]*)`: explicit spread supplies the items of a
sequence and a list alike, one level. -/
theorem collector_spread_supply_is_collected :
    bindArgs [Pat.collecting "xs"] (items (Val.seq [Val.atom 1, Val.atom 2]))
      = some [("xs", Val.list [Val.atom 1, Val.atom 2])]
    ∧ bindArgs [Pat.collecting "xs"] (items (Val.list [Val.atom 1, Val.atom 2]))
      = some [("xs", Val.list [Val.atom 1, Val.atom 2])] := by
  decide

/-- `Coll([(1, 2)]*)` / `Coll([()]*)` / `Coll(((1, 2), 3)*)`: spread opens exactly
one level and the collector collects the spread items as they are — a
spread-produced sequence item is never reopened. -/
theorem collector_spread_opening_is_one_level :
    bindArgs [Pat.collecting "xs"] (items (Val.list [Val.seq [Val.atom 1, Val.atom 2]]))
      = some [("xs", Val.list [Val.seq [Val.atom 1, Val.atom 2]])]
    ∧ bindArgs [Pat.collecting "xs"] (items (Val.list [Val.seq []]))
      = some [("xs", Val.list [Val.seq []])]
    ∧ bindArgs [Pat.collecting "xs"] (items (Val.seq [Val.seq [Val.atom 1, Val.atom 2], Val.atom 3]))
      = some [("xs", Val.list [Val.seq [Val.atom 1, Val.atom 2], Val.atom 3])] := by
  decide

/-- `F(*xs, z)` with `F((1, 2), 3)`: the suffix allocates first and the
collector's lone item is collected as it is — `xs = [(1, 2)]`, `z = 3`. -/
theorem collector_lone_segment_after_suffix_is_exact :
    bindArgs [Pat.collecting "xs", Pat.name "z"] [Val.seq [Val.atom 1, Val.atom 2], Val.atom 3]
      = some [("xs", Val.list [Val.seq [Val.atom 1, Val.atom 2]]), ("z", Val.atom 3)] := by
  decide

/-- `F(*xs, z)` with `F((1, 2), 3, 4)`: a two-item segment is collected exactly. -/
theorem collector_multi_item_segment_after_suffix_is_exact :
    bindArgs [Pat.collecting "xs", Pat.name "z"]
        [Val.seq [Val.atom 1, Val.atom 2], Val.atom 3, Val.atom 4]
      = some [("xs", Val.list [Val.seq [Val.atom 1, Val.atom 2], Val.atom 3]), ("z", Val.atom 4)] := by
  decide

/-- `F(x, *rest)` with `F(1, (2, 3))` and `F(1, [2, 3])`: after the prefix
allocates, the collector keeps its lone item — `rest = [(2, 3)]` and
`rest = [[2, 3]]`. -/
theorem collector_lone_segment_after_prefix_is_exact :
    bindArgs [Pat.name "x", Pat.collecting "rest"] [Val.atom 1, Val.seq [Val.atom 2, Val.atom 3]]
      = some [("x", Val.atom 1), ("rest", Val.list [Val.seq [Val.atom 2, Val.atom 3]])]
    ∧ bindArgs [Pat.name "x", Pat.collecting "rest"] [Val.atom 1, Val.list [Val.atom 2, Val.atom 3]]
      = some [("x", Val.atom 1), ("rest", Val.list [Val.list [Val.atom 2, Val.atom 3]])] := by
  decide

/-- `F(x, *middle, z)` with `F(0, (1, 2), 3)`: both ends allocate first and the
middle keeps its lone item — `middle = [(1, 2)]`; with the explicit spread
`F(0, (1, 2)*, 3)` the middle collects `[1, 2]`. -/
theorem collector_lone_middle_is_exact_and_spread_opens :
    bindArgs [Pat.name "x", Pat.collecting "middle", Pat.name "z"]
        [Val.atom 0, Val.seq [Val.atom 1, Val.atom 2], Val.atom 3]
      = some [("x", Val.atom 0), ("middle", Val.list [Val.seq [Val.atom 1, Val.atom 2]]), ("z", Val.atom 3)]
    ∧ bindArgs [Pat.name "x", Pat.collecting "middle", Pat.name "z"]
        ([Val.atom 0] ++ items (Val.seq [Val.atom 1, Val.atom 2]) ++ [Val.atom 3])
      = some [("x", Val.atom 0), ("middle", Val.list [Val.atom 1, Val.atom 2]), ("z", Val.atom 3)] := by
  decide

/-- `F(x, *rest)` with `F((1, 2, 3))`: the lone item is allocated to the FIXED
prefix, which binds it whole; the collector's segment is empty. -/
theorem call_fixed_prefix_takes_lone_sequence :
    bindArgs [Pat.name "x", Pat.collecting "rest"] [Val.seq [Val.atom 1, Val.atom 2, Val.atom 3]]
      = some [("x", Val.seq [Val.atom 1, Val.atom 2, Val.atom 3]), ("rest", Val.list [])] := by
  decide

-- Assignment deconstruction is an unpacking receiver: a single stored sequence
-- or list value is opened and matched element-by-element. Calls
-- (`bindArgs`) open nothing. These checks pin that contrast.

/-- `Add(A)` / call parameter binding: a single sequence-valued argument against
two fixed parameters is an arity error — the call binder does not open `A`. -/
theorem args_fixed_single_sequence_rejected :
    bindArgs [Pat.name "x", Pat.name "y"]
      [Val.seq [Val.atom 1, Val.atom 2]]
      = none := by
  decide

/-- The list twin: `Add(A)` with a stored list is an arity error too. -/
theorem args_fixed_single_list_rejected :
    bindArgs [Pat.name "x", Pat.name "y"]
      [Val.list [Val.atom 1, Val.atom 2]]
      = none := by
  decide

/-- `x, y = A`: deconstruction opens the single sequence-valued right-hand side, so
the two targets bind `x = 1`, `y = 2`. -/
theorem deconstruct_fixed_single_sequence_opens :
    bindDeconstruct [Pat.name "x", Pat.name "y"]
      [Val.seq [Val.atom 1, Val.atom 2]]
      = some [("x", Val.atom 1), ("y", Val.atom 2)] := by
  decide

/-- `x, y = [1, 2]`: deconstruction opens a lone LIST the same way. -/
theorem deconstruct_fixed_single_list_opens :
    bindDeconstruct [Pat.name "x", Pat.name "y"]
      [Val.list [Val.atom 1, Val.atom 2]]
      = some [("x", Val.atom 1), ("y", Val.atom 2)] := by
  decide

/-- `x, y = A*`: the explicit spread supplies `A`'s items directly, which bind the
two fixed targets — the same result as the bare unpack. (`items` is the
spread-marker view.) -/
theorem deconstruct_fixed_explicit_spread_succeeds :
    bindDeconstruct [Pat.name "x", Pat.name "y"]
      (items (Val.seq [Val.atom 1, Val.atom 2]))
      = some [("x", Val.atom 1), ("y", Val.atom 2)] := by
  decide

/-- `first, *rest = A`: deconstruction opens `A`, so `first = 1` and the collecting binding
COLLECTS the remaining items as the exact list `[2, 3]`. -/
theorem deconstruct_collecting_single_sequence_opens :
    bindDeconstruct [Pat.name "first", Pat.collecting "rest"]
      [Val.seq [Val.atom 1, Val.atom 2, Val.atom 3]]
      = some [("first", Val.atom 1),
              ("rest", Val.list [Val.atom 2, Val.atom 3])] := by
  decide

/-- `first, *rest = [1, 2, 3]`: the lone-list right-hand side opens the same
way, and the collecting binding collects `[2, 3]`. -/
theorem deconstruct_collecting_single_list_opens :
    bindDeconstruct [Pat.name "first", Pat.collecting "rest"]
      [Val.list [Val.atom 1, Val.atom 2, Val.atom 3]]
      = some [("first", Val.atom 1),
              ("rest", Val.list [Val.atom 2, Val.atom 3])] := by
  decide

/-- `first, *rest = A*`: the explicit spread supplies the same spread items as
the bare unpack above. -/
theorem deconstruct_collecting_explicit_spread :
    bindDeconstruct [Pat.name "first", Pat.collecting "rest"]
      (items (Val.seq [Val.atom 1, Val.atom 2, Val.atom 3]))
      = some [("first", Val.atom 1),
              ("rest", Val.list [Val.atom 2, Val.atom 3])] := by
  decide

/-- Deconstruction opens where the call binder preserves: on a single stored
sequence value the two modes disagree, so they are not the same function. -/
theorem deconstruct_opens_where_args_preserves :
    bindDeconstruct [Pat.name "x", Pat.name "y"] [Val.seq [Val.atom 1, Val.atom 2]]
      ≠ bindArgs [Pat.name "x", Pat.name "y"] [Val.seq [Val.atom 1, Val.atom 2]] := by
  decide

theorem fixed_arity_mismatch_rejected :
    bindArgs [Pat.name "x", Pat.name "y"] [Val.atom 1] = none := by
  decide

theorem fixed_arity_surplus_rejected :
    bindArgs [Pat.name "x", Pat.name "y"] [Val.atom 1, Val.atom 2, Val.atom 3] = none := by
  decide

theorem two_collecting_bindings_rejected :
    bindPats [Pat.collecting "a", Pat.collecting "b"] [Val.atom 1, Val.atom 2] = none := by
  decide

/-- The call receiver IS the shared binder: no call-side supply preparation
exists, because no call boundary opens a value. -/
theorem bindArgs_eq_bindPats (ps : List Pat) (xs : Supply) :
    bindArgs ps xs = bindPats ps xs := rfl

/-! ## Generic segment collection (the `bindPats` split theorem)

The concrete binding checks above pin specific shapes; the theorems below
establish the general law. For EVERY parameter list with exactly one collecting binding —
written `front ++ Pat.collecting r :: back` with collecting-free `front` and `back` — and
every sufficiently long supply, the bind SUCCEEDS and the environment is,
structurally, the front captures, then the collecting binding bound to `collect` of
exactly the middle supply, then the back captures. Leading, middle, trailing,
and lone-collecting shapes and empty/singleton/multiple middles are all instances.

The environment is stated structurally (an association list assembled
positionally), so no name-uniqueness premise is needed. Duplicate names in this abstract binder
simply contribute multiple entries. Production forbids a repetition involving a collector.
For repeated ordinary names `bindNeedName` requires one callable identity throughout or equal
counted values throughout the value-only group and retains the first cell (NEED-04).
Through `algebra_binder_is_the_production_allocation`, the theorems below describe production
allocation under its guard. For represented values, distinct names and at most one collector,
`KatLangArityLaws/BindingResults.lean` proves agreement of the binding results (ledger E-9).
-/

private theorem filter_isCollecting_eq_nil : ∀ {ps : List Pat},
    (∀ p ∈ ps, p.isCollecting = false) -> ps.filter Pat.isCollecting = []
  | [], _ => rfl
  | p :: ps, h => by
      have hp := h p List.mem_cons_self
      have ih := filter_isCollecting_eq_nil (ps := ps)
        (fun q hq => h q (List.mem_cons_of_mem p hq))
      simp [hp, ih]

private theorem filter_isCollecting_single_collecting (front back : List Pat) (r : String)
    (hf : ∀ p ∈ front, p.isCollecting = false) (hb : ∀ p ∈ back, p.isCollecting = false) :
    (front ++ Pat.collecting r :: back).filter Pat.isCollecting = [Pat.collecting r] := by
  rw [List.filter_append, filter_isCollecting_eq_nil hf]
  simp [List.filter_cons, Pat.isCollecting, filter_isCollecting_eq_nil hb]

private theorem findIdx?_isCollecting_first_collecting : ∀ (front : List Pat) (r : String)
    (back : List Pat), (∀ p ∈ front, p.isCollecting = false) ->
    (front ++ Pat.collecting r :: back).findIdx? Pat.isCollecting = some front.length
  | [], r, back, _ => by simp [List.findIdx?_cons, Pat.isCollecting]
  | p :: front, r, back, h => by
      have hp := h p List.mem_cons_self
      have ih := findIdx?_isCollecting_first_collecting front r back
        (fun q hq => h q (List.mem_cons_of_mem p hq))
      simp [List.findIdx?_cons, hp, ih]

private theorem take_length_append {A : Type} : ∀ (front tail : List A),
    (front ++ tail).take front.length = front
  | [], _ => rfl
  | a :: front, tail => by simp [take_length_append front tail]

private theorem drop_length_append {A : Type} : ∀ (front tail : List A),
    (front ++ tail).drop front.length = tail
  | [], _ => rfl
  | a :: front, tail => by simp [drop_length_append front tail]

private theorem drop_length_succ_append {A : Type} : ∀ (front : List A) (x : A)
    (tail : List A), (front ++ x :: tail).drop (front.length + 1) = tail
  | [], _, _ => rfl
  | a :: front, x, tail => by simp [drop_length_succ_append front x tail]

/-- The split form of the general collecting-binding law: under the binder's
ordinary length condition, binding `front ++ collecting r :: back` against `xs`
succeeds with the exact `take`/`drop` allocation — front captures from the
front, back captures from the back, and the collecting binding bound to `collect` of
precisely the remaining middle. -/
theorem bindPats_collecting_split (front back : List Pat) (r : String) (xs : Supply)
    (hf : ∀ p ∈ front, p.isCollecting = false)
    (hb : ∀ p ∈ back, p.isCollecting = false)
    (hlen : front.length + back.length ≤ xs.length) :
    bindPats (front ++ Pat.collecting r :: back) xs
      = some (bindFixed front (xs.take front.length)
          ++ (r, collect ((xs.drop front.length).take
                (xs.length - back.length - front.length)))
             :: bindFixed back (xs.drop (xs.length - back.length))) := by
  have hfilter := filter_isCollecting_single_collecting front back r hf hb
  have hfind := findIdx?_isCollecting_first_collecting front r back hf
  simp only [bindPats, hfilter, hfind, take_length_append,
    drop_length_succ_append, Pat.key, List.length_append, List.length_cons]
  simp
  omega

/-- The supplied-slots form of the general collecting-binding law: when the supply
is written as `frontVals ++ mid ++ backVals` with lengths matching the fixed
captures, the environment is EXACTLY the front bindings, the collecting binding bound
to `collect mid`, and the back bindings — for every middle supply (empty,
singleton, or many) and every leading/middle/trailing collecting position. -/
theorem bindPats_collect_exact (front back : List Pat) (r : String)
    (frontVals mid backVals : Supply)
    (hf : ∀ p ∈ front, p.isCollecting = false)
    (hb : ∀ p ∈ back, p.isCollecting = false)
    (hfl : frontVals.length = front.length)
    (hbl : backVals.length = back.length) :
    bindPats (front ++ Pat.collecting r :: back) (frontVals ++ mid ++ backVals)
      = some (bindFixed front frontVals
          ++ (r, collect mid) :: bindFixed back backVals) := by
  have hlen : front.length + back.length ≤ (frontVals ++ mid ++ backVals).length := by
    simp only [List.length_append]
    omega
  have htake : (frontVals ++ mid ++ backVals).take front.length = frontVals := by
    rw [← hfl, List.append_assoc, take_length_append]
  have hdropf : (frontVals ++ mid ++ backVals).drop front.length = mid ++ backVals := by
    rw [← hfl, List.append_assoc, drop_length_append]
  have hmidlen : (frontVals ++ mid ++ backVals).length - back.length - front.length
      = mid.length := by
    simp only [List.length_append]
    omega
  have hbacklen : (frontVals ++ mid ++ backVals).length - back.length
      = (frontVals ++ mid).length := by
    simp only [List.length_append]
    omega
  rw [bindPats_collecting_split front back r _ hf hb hlen, htake, hdropf, hmidlen,
    take_length_append, hbacklen, drop_length_append]

/-- Trailing collecting binding (`Tail(first, *rest)`), for every middle supply. -/
theorem bindPats_trailing_collecting (a : String) (x : Val) (r : String) (mid : Supply) :
    bindPats [Pat.name a, Pat.collecting r] (x :: mid)
      = some [(a, x), (r, collect mid)] := by
  have h := bindPats_collect_exact [Pat.name a] [] r [x] mid []
    (by intro p hp; simp at hp; simp [hp, Pat.isCollecting])
    (by intro p hp; simp at hp)
    rfl rfl
  simpa [bindFixed, Pat.key] using h

/-- In the algebra, a two-item callback supply binds `[x, *acc]` with the trailing collector
collecting the one accumulator value, a sequence or a list alike (modelling
`reduce([e], R, (1, 2))` with `R(x, *acc)` binding `acc = [(1, 2)]`; the production fold
supplies two ready values in this order, `EvaluatorInstallation.reduce_step`. E-42
relates its execution to the sequence of ordinary invocations). -/
theorem callback_accumulator_is_one_ordinary_argument (x r : String) (e acc : Val) :
    bindCallback [Pat.name x, Pat.collecting r] [e, acc] = some [(x, e), (r, collect [acc])] :=
  bindPats_trailing_collecting x e r [acc]

/-- Leading collecting binding (`Init(*init, last)`), for every middle supply. -/
theorem bindPats_leading_collecting (r : String) (mid : Supply) (z : String) (y : Val) :
    bindPats [Pat.collecting r, Pat.name z] (mid ++ [y])
      = some [(r, collect mid), (z, y)] := by
  have h := bindPats_collect_exact [] [Pat.name z] r [] mid [y]
    (by intro p hp; simp at hp)
    (by intro p hp; simp at hp; simp [hp, Pat.isCollecting])
    rfl rfl
  simpa [bindFixed, Pat.key] using h

/-- Middle collecting binding (`F(x, *y, z)`), for every middle supply. -/
theorem bindPats_middle_collecting (a : String) (x : Val) (r : String) (mid : Supply)
    (z : String) (y : Val) :
    bindPats [Pat.name a, Pat.collecting r, Pat.name z] (x :: (mid ++ [y]))
      = some [(a, x), (r, collect mid), (z, y)] := by
  have h := bindPats_collect_exact [Pat.name a] [Pat.name z] r [x] mid [y]
    (by intro p hp; simp at hp; simp [hp, Pat.isCollecting])
    (by intro p hp; simp at hp; simp [hp, Pat.isCollecting])
    rfl rfl
  simpa [bindFixed, Pat.key] using h

/-- Lone collecting binding (`F(*items)`), re-derived as the degenerate split instance —
agrees with the directly proved `bindArgs_lone_collecting`. -/
theorem bindPats_lone_collecting (r : String) (xs : Supply) :
    bindPats [Pat.collecting r] xs = some [(r, collect xs)] := by
  have h := bindPats_collect_exact [] [] r [] xs []
    (by intro p hp; simp at hp)
    (by intro p hp; simp at hp)
    rfl rfl
  simpa [bindFixed, Pat.key] using h

/-! ## Receiver theorems

The concrete checks above pin the call/deconstruction relation on specific
values. The theorems below establish it in general. The ONE shared binder
`bindPats` is fed the call's supply as it is (`bindArgs` — no call-side
preparation exists, because no call boundary opens a value), while the
deconstruction receiver opens a lone structure of either kind
(`openLoneStructure`). Hence:

* `receivers_agree_outside_lone_structure` — on every supply with
  `loneStructure xs = false` the two receivers are the SAME function;
* `deconstruct_singleton_eq_args_items` — on a single-value supply the
  deconstruction receiver binds exactly what the CALL receiver binds on the
  value's immediate item view (`F(v*)`). This is a receiver-level equation, not
  an unrestricted surface equivalence with a written deconstruction RHS spread
  (`deconstruct_spread_capture_can_open_further`);
* `receivers_never_same_on_lone_structure` — on a lone STRUCTURE, a sequence
  and a list alike, the call receiver (which keeps the one value) and the
  deconstruction receiver (which opens it) never both succeed with the same
  environment, for ANY pattern list — the lone collecting pattern included:
  `Coll(A)` collects `[A]` while `*x = A` collects `A`'s items;
* the shared-success statement is deliberately about shared SUCCESS, not
  Option inequality: both receivers can fail identically on a lone structure
  (see the example after it);
* `lone_collecting_disagrees_on_lone_structure` — the concrete lone-collecting
  disagreement (there both modes DO succeed, so the Option values really
  differ), and `variadic_collect_distinguishes_spread_seq` / `_list` — the grouped call
  `F(A)` and the spread call `F(A*)` of a single collecting parameter differ for
  every structured `A`, a sequence and a list alike.
-/

/-- The deconstruction receiver's implicit opening of a single-value supply is
the total item view `items` — the same item supply the spread marker
provides (`structureItems?` with the one-item scalar fallback). -/
theorem openLoneStructure_singleton (v : Val) : openLoneStructure [v] = items v :=
  structureItems?_getD_eq_items v

/-- Localization: outside the lone-structure shape the call receiver and the
deconstruction receiver agree — deconstruction's extra behaviour is confined to
`loneStructure` supplies. -/
theorem receivers_agree_outside_lone_structure (ps : List Pat) (xs : Supply)
    (h : loneStructure xs = false) :
    bindDeconstruct ps xs = bindArgs ps xs := by
  unfold bindDeconstruct bindArgs
  rw [openLoneStructure_of_not_loneStructure h]

/-- Receiver/item-view equation: on a single-value supply, deconstruction binds
exactly what a call binds on the value's immediate item view — the supply of
the explicit spread `F(v*)`. A written spread on an assignment RHS additionally
passes through `capture`; the next theorem pins why this equation must not be
presented as an unrestricted surface rewrite. -/
theorem deconstruct_singleton_eq_args_items (ps : List Pat) (v : Val) :
    bindDeconstruct ps [v] = bindArgs ps (items v) := by
  unfold bindDeconstruct bindArgs
  rw [openLoneStructure_singleton]

/-- Surface-capture boundary counterexample. Let `A = [(1, 2)]`. Bare
deconstruction of `A` opens the outer list once and leaves the sequence row as
one item, so two fixed targets fail. A written `A*` first supplies that row
to the assignment's ordinary capture boundary; singleton capture returns the
row itself, after which deconstruction opens it and the two targets succeed.
The core intentionally exposes the operations needed to state this boundary
effect without modeling parser elaboration as another evaluator. -/
theorem deconstruct_spread_capture_can_open_further :
    let row := Val.seq [Val.atom 1, Val.atom 2]
    let a := Val.list [row]
    let ps := [Pat.name "x", Pat.name "y"]
    bindDeconstruct ps [a] = none ∧
      bindDeconstruct ps [capture (items a)] =
        some [("x", Val.atom 1), ("y", Val.atom 2)] := by
  decide

/-- The lone collecting pattern — modelling both the single collecting parameter `F(*items)`
and the lone-collecting assignment `*x = 1, 2, 3` — is exact on every supply, for every
collecting-binding name. -/
theorem bindArgs_lone_collecting (r : String) (xs : Supply) :
    bindArgs [Pat.collecting r] xs = some [(r, collect xs)] := by
  simp [bindArgs, bindPats, bindFixed, Pat.isCollecting, Pat.key, List.filter_cons, List.filter_nil,
        List.take_length, List.drop_length]

/-- THE EXACT COLLECTOR LAW for one argument: a lone argument is ONE collected
item whatever its value — `Coll(v)` binds `[v]` for a scalar, a sequence, a
list, `()`, and `[]` alike. -/
theorem collector_lone_argument_is_one_item (r : String) (v : Val) :
    bindArgs [Pat.collecting r] [v] = some [(r, collect [v])] :=
  bindArgs_lone_collecting r [v]

/-- THE EXPLICIT SPREAD LAW, algebra form: given the spread's one-level items `items v` as its
supply, a lone collector binds exactly `collect (items v)` (`Coll(v*)`). That the spread is the
ONLY way a call supplies a value's items is the algebra's definition of `bindArgs`
(`bindArgs_eq_bindPats`; `variadic_collect_distinguishes_spread_seq` / `_list`). -/
theorem collector_spread_argument_is_its_items (r : String) (v : Val) :
    bindArgs [Pat.collecting r] (items v) = some [(r, collect (items v))] :=
  bindArgs_lone_collecting r (items v)

/-- FORWARDING LAW: `Forward(*xs) = Target(xs*)` — spreading a collected supply
re-supplies exactly that supply (`items (collect S) = S`), so the target's
collector re-collects the identical list. -/
theorem forwarding_resupplies_the_collected_supply (r : String) (xs : Supply) :
    bindArgs [Pat.collecting r] (items (collect xs)) = bindArgs [Pat.collecting r] xs := by
  rw [items_collect]

/-- THE FIXED BINDING LAW, single-parameter case: one fixed pattern given one item binds it
unchanged — `Id(v)` binds `v` for every value, a structure included. (Fixed patterns in
collector heads keep their items unchanged by `bindPats_collecting_split`.) -/
theorem fixed_parameter_binds_item_unchanged (x : String) (v : Val) :
    bindArgs [Pat.name x] [v] = some [(x, v)] := rfl

/-- `bindCallback` is `bindArgs` BY DEFINITION in this algebra: the algebra models callback binding as the ordinary
call binding of the supplied arguments (`map([e], F)` binding as `F(e)`, `reduce` as `R(e, acc)`).
It is a fact of the algebra only. The production BINDER correspondence over formed supplies is a
separate theorem (S5, `KatLangArityLaws/SupplyCorrespondence.lean`: `patterns_sim`,
`ready_supplies_bind_correspondingly`, and without channel premises at production,
`KatLangArityLaws/SupplyCorrespondenceProduction.lean`); that both production paths reach
`bindNeedPatterns` is proved (`KatLangArityLaws/EvaluatorInstallation.lean`:
`user_callback_installs`, `user_call_installs`, `user_supply_binds`), and that a whole callback
invocation equals the ordinary one, under the conditions stated there, is
`KatLangArityLaws/CallbackEvaluation.lean` (Q-66 item 3, ledger E-42). -/
theorem bindCallback_eq_bindArgs (ps : List Pat) (args : List Val) :
    bindCallback ps args = bindArgs ps args := rfl

/-- A callback element is ONE ordinary argument in the algebra: a single collector collects it
as one item whatever its value, a sequence and a list alike. (The binding `[(1, 2)]` is what
`map([(1, 2)], Coll)` stores per element; the result `[[(1, 2)]]` itself is evaluator behaviour,
Q-25, not modelled here.) -/
theorem callback_element_is_one_ordinary_argument (r : String) (e : Val) :
    bindCallback [Pat.collecting r] [e] = some [(r, collect [e])] :=
  bindArgs_lone_collecting r [e]

/-- No row convention: a two-parameter flat callee rejects a structured element
as the ordinary arity failure — one argument against two fixed parameters —
for a sequence and a list element alike (`map([(1, 2)], Add)` and
`map([[1, 2]], Add)` fail), while the explicit spread of the same element
(`Add(e*)`, the direct call) binds its two items. -/
theorem callback_two_fixed_rejects_structured_element (x y : String) (a b : Val) :
    bindCallback [Pat.name x, Pat.name y] [Val.seq [a, b]] = none
    ∧ bindCallback [Pat.name x, Pat.name y] [Val.list [a, b]] = none
    ∧ bindArgs [Pat.name x, Pat.name y] (items (Val.seq [a, b])) = some [(x, a), (y, b)]
    ∧ bindArgs [Pat.name x, Pat.name y] (items (Val.list [a, b])) = some [(x, a), (y, b)] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [bindCallback, bindArgs, bindPats, bindFixed, items, Pat.isCollecting, Pat.key,
      List.filter_nil]

/-- Grouped/spread DISTINCTION for a lone SEQUENCE argument at a single
collecting parameter: `F(A)` with a stored sequence binds `rest = [A]` (one
exact item) while `F(A*)` binds `rest = [a1, …, an]`. -/
theorem variadic_collect_distinguishes_spread_seq (r : String) (ys : Supply) :
    bindArgs [Pat.collecting r] [Val.seq ys]
      ≠ bindArgs [Pat.collecting r] (items (Val.seq ys)) := by
  rw [bindArgs_lone_collecting, bindArgs_lone_collecting]
  intro he
  have hv : collect [Val.seq ys] = collect (items (Val.seq ys)) := by
    have := Option.some.inj he
    have hpair := List.cons.inj this
    have := congrArg Prod.snd hpair.1
    simpa [items] using this
  exact collect_lone_seq_ne_collect_items ys hv

/-- Grouped/spread DISTINCTION for a lone LIST argument: `F(A)` with a stored
list binds `rest = [A]` while `F(A*)` binds `rest = [a1, …, an]` — the same
rule as for a sequence. -/
theorem variadic_collect_distinguishes_spread_list (r : String) (ys : Supply) :
    bindArgs [Pat.collecting r] [Val.list ys]
      ≠ bindArgs [Pat.collecting r] (items (Val.list ys)) := by
  rw [bindArgs_lone_collecting, bindArgs_lone_collecting]
  intro he
  have hv : collect [Val.list ys] = collect (items (Val.list ys)) := by
    have := Option.some.inj he
    have hpair := List.cons.inj this
    have := congrArg Prod.snd hpair.1
    simpa [items] using this
  exact collect_lone_list_ne_collect_items ys hv

/-- Exact bound value, grouped side: `F(A)` binds `r` to `collect [A]` — the
one-element list holding the argument, a sequence and a list alike. -/
theorem variadic_collect_value_grouped (r : String) (ys : Supply) :
    bindArgs [Pat.collecting r] [Val.seq ys] = some [(r, Val.list [Val.seq ys])]
    ∧ bindArgs [Pat.collecting r] [Val.list ys] = some [(r, Val.list [Val.list ys])] :=
  ⟨bindArgs_lone_collecting r _, bindArgs_lone_collecting r _⟩

/-- Exact bound value, spread side: `F(A*)` binds `r` to `collect ys` — the
exact list of `A`'s stored items, a sequence and a list alike. -/
theorem variadic_collect_value_spread (r : String) (ys : Supply) :
    bindArgs [Pat.collecting r] (items (Val.seq ys)) = some [(r, Val.list ys)]
    ∧ bindArgs [Pat.collecting r] (items (Val.list ys)) = some [(r, Val.list ys)] :=
  ⟨bindArgs_lone_collecting r ys, bindArgs_lone_collecting r ys⟩

/-- The shared binder fails whenever the supply is at least two items shorter
than the pattern list: even a collecting binding cannot stand in for two missing
fixed positions. -/
theorem bindPats_none_of_undersupplied (ps : List Pat) (xs : Supply)
    (h : xs.length + 1 < ps.length) : bindPats ps xs = none := by
  unfold bindPats
  split
  · exact ite_eq_right (by omega)
  · cases hidx : ps.findIdx? Pat.isCollecting with
    | none => rfl
    | some i => exact ite_eq_left (by omega)
  · rfl

private theorem list_payload_not_self (ys : List Val) (hkind : Val) (hpay : [hkind] = ys)
    (hmem : ∀ w ∈ ys, w ≠ hkind) : False := by
  cases ys with
  | nil => cases hpay
  | cons w t =>
      have hw : hkind = w := (List.cons.inj hpay).1
      exact absurd hw.symm (hmem w List.mem_cons_self)

/-- The engine of the lone-structure theorems, over the shared binder: for a
single-value supply `[v]` and ANY supply `ys` avoiding `v` (no member of `ys`
equals `v` — instantiated with a structure's own payload, which cannot
contain the structure), the shared binder on `[v]` and on `ys` never both
succeed with the same environment, for every pattern list OTHER than the lone
collecting pattern. Each successful agreement would force some member of `ys`
to BE `v` (fixed positions bind `v` on the singleton side and members of `ys`
on the other), contradicting the avoidance premise; the lone collecting shape
is excluded here only because there both sides collect their WHOLE supply,
which `bindPats_never_same_on_singleton_all` handles separately. -/
private theorem bindPats_never_same_on_singleton (ps : List Pat) (v : Val)
    (ys : Supply) (hmem : ∀ w ∈ ys, w ≠ v) (hnot : ∀ r, ps ≠ [Pat.collecting r]) :
    ¬ ∃ env, bindPats ps [v] = some env ∧ bindPats ps ys = some env := by
  rintro ⟨env, hA, hD⟩
  cases ps with
  | nil =>
    simp [bindPats] at hA
  | cons p ps1 =>
    cases ps1 with
    | nil =>
      cases p with
      | collecting r => exact hnot r rfl
      | name x =>
        have eA : bindPats [Pat.name x] [v]
            = some [(x, v)] := rfl
        rw [eA] at hA
        cases ys with
        | nil =>
          have h0 : bindPats [Pat.name x] ([] : Supply) = none := rfl
          rw [h0] at hD
          cases hD
        | cons w t =>
          cases t with
          | nil =>
            have eD : bindPats [Pat.name x] [w] = some [(x, w)] := rfl
            rw [eD] at hD
            rw [← hA] at hD
            simp at hD
            have hne : w ≠ v := hmem w List.mem_cons_self
            first
            | exact absurd hD hne
            | exact absurd hD.symm hne
          | cons b t2 =>
            have h0 : bindPats [Pat.name x] (w :: b :: t2) = none := by
              unfold bindPats
              simp [Pat.isCollecting]
            rw [h0] at hD
            cases hD
    | cons q ps2 =>
      cases ps2 with
      | nil =>
        cases p with
        | name x =>
          cases q with
          | name y =>
            simp [bindPats, Pat.isCollecting, List.filter_nil] at hA
          | collecting r =>
            have eA : bindPats [Pat.name x, Pat.collecting r] [v]
                = some [(x, v), (r, Val.list [])] := rfl
            rw [eA] at hA
            cases ys with
            | nil =>
              have h0 : bindPats [Pat.name x, Pat.collecting r] ([] : Supply) = none := rfl
              rw [h0] at hD
              cases hD
            | cons w t =>
              have eD : bindPats [Pat.name x, Pat.collecting r] (w :: t)
                  = some [(x, w), (r, collect t)] := by
                simp [bindPats, Pat.isCollecting, Pat.key, bindFixed,
                      List.filter_cons, List.filter_nil,
                      show List.findIdx? Pat.isCollecting [Pat.name x, Pat.collecting r]
                        = some 1 from rfl]
              rw [eD] at hD
              rw [← hD] at hA
              simp at hA
              have hne : w ≠ v := hmem w List.mem_cons_self
              first
              | exact absurd hA.1 hne
              | exact absurd hA.1.symm hne
        | collecting r =>
          cases q with
          | collecting b =>
            simp [bindPats, Pat.isCollecting, List.filter_cons, List.filter_nil] at hA
          | name y =>
            have eA : bindPats [Pat.collecting r, Pat.name y] [v]
                = some [(r, Val.list []), (y, v)] := rfl
            rw [eA] at hA
            cases ys with
            | nil =>
              have h0 : bindPats [Pat.collecting r, Pat.name y] ([] : Supply) = none := rfl
              rw [h0] at hD
              cases hD
            | cons w t =>
              have eD : bindPats [Pat.collecting r, Pat.name y] (w :: t)
                  = some ((r, collect ((w :: t).take t.length))
                      :: bindFixed [Pat.name y] ((w :: t).drop t.length)) := by
                simp [bindPats, Pat.isCollecting, Pat.key, bindFixed,
                      List.filter_cons, List.filter_nil,
                      show List.findIdx? Pat.isCollecting [Pat.collecting r, Pat.name y]
                        = some 0 from rfl]
              rw [eD] at hD
              rw [← hD] at hA
              cases hbv : (w :: t).drop t.length with
              | nil =>
                rw [hbv] at hA
                simp [bindFixed] at hA
              | cons b bs =>
                rw [hbv] at hA
                simp [bindFixed, Pat.key] at hA
                have hbdrop : b ∈ (w :: t).drop t.length := by
                  rw [hbv]
                  exact List.mem_cons_self
                have hbmem : b ∈ (w :: t) := by
                  first
                  | exact List.mem_of_mem_drop hbdrop
                  | exact List.drop_subset _ _ hbdrop
                  | exact List.drop_subset _ hbdrop
                have hne : b ≠ v := hmem b hbmem
                first
                | exact absurd hA.2 hne
                | exact absurd hA.2.symm hne
                | exact absurd hA.2.1 hne
                | exact absurd hA.2.1.symm hne
      | cons s ps3 =>
        have hnone : bindPats (p :: q :: s :: ps3) [v] = none := by
          apply bindPats_none_of_undersupplied
          simp
        rw [hnone] at hA
        cases hA

/-- The engine extended to EVERY pattern list: on the lone collecting pattern
both sides collect their whole supply, so a shared success would force
`[v] = ys`, again putting `v` among its own payload's members. -/
private theorem bindPats_never_same_on_singleton_all (ps : List Pat) (v : Val)
    (ys : Supply) (hmem : ∀ w ∈ ys, w ≠ v) :
    ¬ ∃ env, bindPats ps [v] = some env ∧ bindPats ps ys = some env := by
  by_cases hlone : ∃ r, ps = [Pat.collecting r]
  · obtain ⟨r, rfl⟩ := hlone
    rintro ⟨env, hA, hD⟩
    rw [bindPats_lone_collecting] at hA hD
    rw [← hA] at hD
    have hv : collect ys = collect [v] := by
      have := Option.some.inj hD
      have hpair := List.cons.inj this
      simpa using congrArg Prod.snd hpair.1
    have hpay : [v] = ys := by
      simpa [collect] using hv.symm
    exact list_payload_not_self ys v hpay hmem
  · exact bindPats_never_same_on_singleton ps v ys hmem (fun r h => hlone ⟨r, h⟩)

/-- Receiver non-coincidence on a lone STRUCTURE, in full generality: for EVERY
pattern list, and for a sequence and a list alike, the call receiver (which
keeps the one supplied value) and the deconstruction receiver (which opens it)
never both succeed with the same environment. (Shared success is the strongest
correct claim: both receivers CAN fail identically on a lone structure — see
the example below.) -/
theorem receivers_never_same_on_lone_structure (ps : List Pat) (v : Val)
    (hv : loneStructure [v] = true) :
    ¬ ∃ env, bindArgs ps [v] = some env ∧ bindDeconstruct ps [v] = some env := by
  cases v with
  | atom n => simp [loneStructure, structureItems?] at hv
  | seq ys =>
    simp only [bindArgs, bindDeconstruct, openLoneStructure_singleSeq]
    exact bindPats_never_same_on_singleton_all ps (Val.seq ys) ys (fun w hw => mem_ne_seq hw)
  | list ys =>
    simp only [bindArgs, bindDeconstruct, openLoneStructure_singleList]
    exact bindPats_never_same_on_singleton_all ps (Val.list ys) ys (fun w hw => mem_ne_list hw)

/-- The sequence instance of `receivers_never_same_on_lone_structure`. -/
theorem receivers_never_same_on_lone_seq (ps : List Pat) (ys : List Val) :
    ¬ ∃ env, bindArgs ps [Val.seq ys] = some env
        ∧ bindDeconstruct ps [Val.seq ys] = some env :=
  receivers_never_same_on_lone_structure ps (Val.seq ys) rfl

/-- The list instance of `receivers_never_same_on_lone_structure`. -/
theorem receivers_never_same_on_lone_list (ps : List Pat) (ys : List Val) :
    ¬ ∃ env, bindArgs ps [Val.list ys] = some env
        ∧ bindDeconstruct ps [Val.list ys] = some env :=
  receivers_never_same_on_lone_structure ps (Val.list ys) rfl

/-- Why the lone-structure theorems are stated over shared SUCCESS: both
receivers can fail identically on a lone structure. Two fixed names against a
lone one-item sequence value fail on both sides (arity 2 vs 1 either way), so
option-level inequality would be a false general claim. -/
example :
    bindArgs [Pat.name "x", Pat.name "y"] [Val.seq [Val.atom 1]]
      = bindDeconstruct [Pat.name "x", Pat.name "y"] [Val.seq [Val.atom 1]] := by
  decide

/-- The lone-collecting disagreement on a lone structure: call binding collects
the one supplied argument (`rest = [(1, 2)]` / `rest = [[1, 2]]`), while
deconstruction opens it and collects its items — both succeed, never with the
same binding, for a sequence and a list alike. -/
theorem lone_collecting_disagrees_on_lone_structure (r : String) (v : Val)
    (hv : loneStructure [v] = true) :
    bindArgs [Pat.collecting r] [v] ≠ bindDeconstruct [Pat.collecting r] [v] := by
  intro he
  exact receivers_never_same_on_lone_structure [Pat.collecting r] v hv
    ⟨[(r, collect [v])], bindArgs_lone_collecting r [v], he.symm.trans (bindArgs_lone_collecting r [v])⟩

/-! ## Canonical-form theorems (general)

The shape-specific checks earlier in this file pin `normalize`/`capture` on
concrete values. The theorems below establish the general canonical-form
story over all values:

* `normalize_idempotent` — `normalize` is a projection onto canonical values;
* `orphanFree_normalize` — canonical values contain no redundant singleton
  sequence boundary anywhere in their tree (no literal-unwritable "orphans";
  exact list values carry no singleton-orphan rule, since `[x]` is
  literal-writable);
* `capture_canonical` / `capture_orphanFree` — capture boundaries only ever
  produce canonical, orphan-free values;
* `collect_normalize_elementwise` — collected list values normalize
  element-wise only: the collected boundary itself is stable;
* `capture_items_of_canonical_non_list` — capture after spread is the identity on
  canonical NON-LIST values; spreading a list opens its boundary, so
  re-capture converts it to the canonical capture of its elements
  (`capture_items_of_list`).
-/

/-- Unfolding case split for `normalize` on a sequence value: an empty
normalized payload yields the empty sequence value. -/
theorem normalize_seq_of_list_nil {xs : List Val} (h : normalizeList xs = []) :
    normalize (Val.seq xs) = Val.seq [] := by
  simp only [normalize, h]

/-- Unfolding case split for `normalize` on a sequence value: a singleton
normalized payload collapses the redundant boundary. -/
theorem normalize_seq_of_list_singleton {xs : List Val} {v : Val}
    (h : normalizeList xs = [v]) :
    normalize (Val.seq xs) = v := by
  simp only [normalize, h]

/-- Unfolding case split for `normalize` on a sequence value: a multi-item
normalized payload keeps the boundary intact. -/
theorem normalize_seq_of_list_multi {xs : List Val} {a b : Val} {tl : List Val}
    (h : normalizeList xs = a :: b :: tl) :
    normalize (Val.seq xs) = Val.seq (a :: b :: tl) := by
  simp only [normalize, h]

mutual
  /-- General idempotence: `normalize` is a projection, so normalizing an
  already-normalized value changes nothing. Canonical values are exactly the
  fixed points of `normalize`. -/
  theorem normalize_idempotent : ∀ v : Val, normalize (normalize v) = normalize v
    | .atom _ => rfl
    | .seq xs => by
        have hl := normalizeList_idempotent xs
        cases h : normalizeList xs with
        | nil =>
            rw [normalize_seq_of_list_nil h]
            exact normalize_empty
        | cons v tl =>
            cases tl with
            | nil =>
                rw [normalize_seq_of_list_singleton h]
                rw [h] at hl
                have h2 : ([normalize v] : List Val) = [v] := hl
                simpa using h2
            | cons w tl2 =>
                rw [normalize_seq_of_list_multi h]
                rw [h] at hl
                exact normalize_seq_of_list_multi hl
    | .list xs => by
        have hl := normalizeList_idempotent xs
        rw [normalize_list_exact, normalize_list_exact, hl]
  termination_by v => sizeOf v

  /-- Element-wise idempotence for the mutual payload traversal of
  `normalize_idempotent`. -/
  theorem normalizeList_idempotent : ∀ xs : List Val,
      normalizeList (normalizeList xs) = normalizeList xs
    | [] => rfl
    | x :: xs => by
        show normalize (normalize x) :: normalizeList (normalizeList xs)
            = normalize x :: normalizeList xs
        rw [normalize_idempotent x, normalizeList_idempotent xs]
  termination_by xs => sizeOf xs
end

/-- Collected list values normalize element-wise only: the collect boundary is
already canonical (`normalize (collect xs) = collect (normalizeList xs)`). -/
theorem collect_normalize_elementwise (xs : Supply) :
    normalize (collect xs) = collect (normalizeList xs) := rfl

mutual
  /-- Orphan-freedom: `true` iff no singleton sequence boundary `Val.seq [x]`
  appears anywhere in the value. A singleton sequence boundary is a
  literal-unwritable "orphan" (a stored `(5)` distinct from `5`): `normalize`
  erases such boundaries, so no canonical value (fixed point of `normalize`) contains one
  (`orphanFree_normalize`), and `capture = normalize ∘ Val.seq` never mints one
  (`capture_orphanFree`); that the full model normalizes at its construction/capture sites is a
  property of `KatLang.lean` this file does not prove. Exact list values carry NO
  singleton-orphan rule — `[x]` is literal-writable — so only their elements
  are checked. -/
  def orphanFree : Val -> Bool
    | .atom _ => true
    | .seq xs => xs.length != 1 && orphanFreeList xs
    | .list xs => orphanFreeList xs

  /-- List traversal for `orphanFree`. -/
  def orphanFreeList : List Val -> Bool
    | [] => true
    | x :: xs => orphanFree x && orphanFreeList xs
end

example : orphanFree (Val.atom 5) = true := by decide
example : orphanFree (Val.seq []) = true := by decide
example : orphanFree (Val.seq [Val.atom 1]) = false := by decide
example : orphanFree (Val.seq [Val.atom 1, Val.seq [Val.atom 2]]) = false := by decide
example : orphanFree (Val.seq [Val.atom 1, Val.seq []]) = true := by decide
example : orphanFree (Val.list []) = true := by decide
example : orphanFree (Val.list [Val.atom 1]) = true := by decide
example : orphanFree (Val.list [Val.list [Val.atom 1]]) = true := by decide
example : orphanFree (Val.list [Val.seq [Val.atom 1]]) = false := by decide

mutual
  /-- Orphan-freedom of canonical values: normalization never leaves a
  redundant singleton sequence boundary anywhere in the tree. -/
  theorem orphanFree_normalize : ∀ v : Val, orphanFree (normalize v) = true
    | .atom _ => rfl
    | .seq xs => by
        have hl := orphanFreeList_normalizeList xs
        cases h : normalizeList xs with
        | nil =>
            rw [normalize_seq_of_list_nil h]
            rfl
        | cons v tl =>
            cases tl with
            | nil =>
                rw [normalize_seq_of_list_singleton h]
                rw [h] at hl
                have h2 : (orphanFree v && true) = true := hl
                simpa using h2
            | cons w tl2 =>
                rw [normalize_seq_of_list_multi h]
                rw [h] at hl
                have hlen : ((v :: w :: tl2).length != 1) = true := by
                  simp only [List.length_cons, bne_iff_ne, ne_eq]
                  omega
                show ((v :: w :: tl2).length != 1 && orphanFreeList (v :: w :: tl2)) = true
                rw [hlen, hl]
                rfl
    | .list xs => by
        have hl := orphanFreeList_normalizeList xs
        rw [normalize_list_exact]
        show orphanFreeList (normalizeList xs) = true
        exact hl
  termination_by v => sizeOf v

  /-- List form of `orphanFree_normalize` for the mutual payload traversal. -/
  theorem orphanFreeList_normalizeList : ∀ xs : List Val,
      orphanFreeList (normalizeList xs) = true
    | [] => rfl
    | x :: xs => by
        show (orphanFree (normalize x) && orphanFreeList (normalizeList xs)) = true
        rw [orphanFree_normalize x, orphanFreeList_normalizeList xs]
        rfl
  termination_by xs => sizeOf xs
end

/-- Capture canonicity: a captured item supply is already canonical, so capture
is a fixed point of `normalize` (corollary of `normalize_idempotent`, since
`capture xs = normalize (Val.seq xs)`). -/
theorem capture_canonical (xs : Supply) : normalize (capture xs) = capture xs :=
  normalize_idempotent (Val.seq xs)

/-- Capture never mints an orphan: every captured value is orphan-free
(corollary of `orphanFree_normalize`). -/
theorem capture_orphanFree (xs : Supply) : orphanFree (capture xs) = true :=
  orphanFree_normalize (Val.seq xs)

/-- Spread/capture round-trip, restricted to non-list values: on a canonical
value that is not an exact list, re-capturing the item view (the supply an
explicit spread expression provides) reproduces the value exactly. -/
theorem capture_items_of_canonical_non_list (v : Val) (h : normalize v = v)
    (hl : ∀ xs, v ≠ Val.list xs) :
    capture (items v) = v := by
  cases v with
  | atom n => rfl
  | seq xs => exact h
  | list xs => exact absurd rfl (hl xs)

/-- Spread-then-CAPTURE on a list yields the canonical capture of its elements (`capture xs`:
the empty sequence or a sequence for zero or several elements, the lone element itself — after
normalization — for one). (Spread-then-COLLECT, by contrast, reproduces the list:
`collect_items_list`.) -/
theorem capture_items_of_list (xs : Supply) :
    capture (items (Val.list xs)) = capture xs := rfl

/-- Collect/spread/collect collapse: re-collecting a collected value's items
is the identity — the list-side round trip composes (corollary of
`items_collect`). -/
theorem collect_items_collect (xs : Supply) :
    collect (items (collect xs)) = collect xs := rfl

/-! ## Canonical-supply invariant (`canonicalSupply`)

The abstract `Supply` type admits raw non-canonical members; observable runtime supplies are
intended to satisfy the invariant, which this file assumes and does not prove. `canonicalSupply`
names that invariant, and the laws below prove that the empty supply is canonical, normalization
yields canonical supplies, the item view of a canonical VALUE is canonical, and collecting a
canonical supply yields an already-canonical list (closure under concatenation and under the
binder's slicing is not proved). That last law is the precise sense in which `collect`
needs no normalization of its own: `collect` preserves the number, order,
kinds, and boundaries of the supplied values as-is, and canonicality of the
result comes from the input invariant, not from work performed inside
`collect` (the full model's `collectSegment` likewise stores its supply
unchanged).
-/

/-- Element-wise normalization preserves length, so normalization never
changes how many items a supply carries. -/
theorem normalizeList_length : ∀ xs : Supply,
    (normalizeList xs).length = xs.length
  | [] => rfl
  | x :: t => by
      show (normalize x :: normalizeList t).length = (x :: t).length
      simp [normalizeList_length t]

/-- The two formulations of the invariant agree: a supply is canonical iff
every member is a `normalize` fixed point. -/
theorem canonicalSupply_iff_forall (xs : Supply) :
    canonicalSupply xs ↔ ∀ v ∈ xs, normalize v = v := by
  induction xs with
  | nil =>
      constructor
      · intro _ v hv
        cases hv
      · intro _
        rfl
  | cons x t ih =>
      constructor
      · intro h v hv
        have h' : normalize x :: normalizeList t = x :: t := h
        have hx : normalize x = x := (List.cons.inj h').1
        have ht : canonicalSupply t := (List.cons.inj h').2
        rcases List.mem_cons.mp hv with hveq | hvt
        · rw [hveq]; exact hx
        · exact (ih.mp ht) v hvt
      · intro h
        have hx : normalize x = x := h x List.mem_cons_self
        have ht : canonicalSupply t :=
          ih.mpr (fun v hv => h v (List.mem_cons_of_mem x hv))
        show normalize x :: normalizeList t = x :: t
        rw [hx, show normalizeList t = t from ht]

theorem canonicalSupply_nil : canonicalSupply [] := rfl

-- Representative invariant checks: empty structures and exact nested lists
-- are canonical, while raw singleton-sequence orphans are not, including when
-- one is nested inside an exact list.
example : canonicalSupply [Val.seq []] := rfl
example : canonicalSupply [Val.list []] := rfl
example : canonicalSupply [Val.list [Val.list [Val.atom 7]]] := rfl
example : ¬ canonicalSupply [Val.seq [Val.atom 7]] := by
  simp [canonicalSupply, normalizeList, normalize]
example : ¬ canonicalSupply [Val.list [Val.seq [Val.atom 7]]] := by
  simp [canonicalSupply, normalizeList, normalize]

/-- Normalization always produces a canonical supply (corollary of
`normalizeList_idempotent`). -/
theorem canonicalSupply_normalizeList (xs : Supply) :
    canonicalSupply (normalizeList xs) :=
  normalizeList_idempotent xs

/-- Collecting a canonical supply is already canonical: `collect` stores its supply without
renormalizing it (`collect = Val.list`), so the collected list is a `normalize` fixed point
because its INPUT satisfies the invariant. (That observable runtime supplies satisfy it is
assumed, not proved here.) -/
theorem normalize_collect_of_canonicalSupply {xs : Supply}
    (h : canonicalSupply xs) :
    normalize (collect xs) = collect xs := by
  rw [collect_normalize_elementwise, show normalizeList xs = xs from h]

/-- Membership form of `orphanFreeList` for supply-level reasoning. -/
theorem orphanFreeList_of_forall {xs : Supply}
    (h : ∀ v ∈ xs, orphanFree v = true) : orphanFreeList xs = true := by
  induction xs with
  | nil => rfl
  | cons x t ih =>
      show (orphanFree x && orphanFreeList t) = true
      rw [h x List.mem_cons_self,
        ih (fun v hv => h v (List.mem_cons_of_mem x hv))]
      rfl

/-- Exact collection preserves orphan-freedom: when every supplied value is
orphan-free, the collected list is orphan-free as well — the list boundary
itself carries no orphan rule (`[x]` is literal-writable), so nothing about
`collect` can mint one. -/
theorem collect_orphanFree_of_elements {xs : Supply}
    (h : ∀ v ∈ xs, orphanFree v = true) :
    orphanFree (collect xs) = true := by
  show orphanFreeList xs = true
  exact orphanFreeList_of_forall h

/-- Opening a canonical value yields a canonical supply: the item view of a canonical value is
canonical. (Closure under concatenation, and so for supplies assembled from several spreads, is
not proved here.) (For a canonical sequence value
the stored payload is its own normalization — the singleton-collapse case is
impossible because it would leave an orphan boundary, contradicting
`orphanFree_normalize`.) -/
theorem canonicalSupply_items_of_canonical {v : Val} (h : normalize v = v) :
    canonicalSupply (items v) := by
  cases v with
  | atom n => rfl
  | list xs =>
      have h' : Val.list (normalizeList xs) = Val.list xs := h
      show normalizeList xs = xs
      exact Val.list.inj h'
  | seq xs =>
      show normalizeList xs = xs
      cases hl : normalizeList xs with
      | nil =>
          have h0 := normalize_seq_of_list_nil hl
          rw [h] at h0
          have hx : xs = [] := Val.seq.inj h0
          subst hx
          rfl
      | cons u tl =>
          cases tl with
          | nil =>
              have hu : Val.seq xs = u :=
                h.symm.trans (normalize_seq_of_list_singleton hl)
              have hlen := normalizeList_length xs
              rw [hl] at hlen
              cases xs with
              | nil => simp at hlen
              | cons w t =>
                  cases t with
                  | cons b t2 => simp at hlen
                  | nil =>
                      have hnu : normalize w = u := by
                        have h' : ([normalize w] : List Val) = [u] := hl
                        exact (List.cons.inj h').1
                      have hw : normalize w = Val.seq [w] := hnu.trans hu.symm
                      have ho := orphanFree_normalize w
                      rw [hw] at ho
                      simp [orphanFree, orphanFreeList] at ho
          | cons b tl2 =>
              have hx : Val.seq xs = Val.seq (u :: b :: tl2) :=
                h.symm.trans (normalize_seq_of_list_multi hl)
              exact (Val.seq.inj hx).symm

/-- Collecting the item view of a canonical value gives a canonical list
(`normalize_collect_of_canonicalSupply` after `canonicalSupply_items_of_canonical`) — the lone
collector case; a collector's slice in a mixed head would also need closure under the binder's
slicing, not proved here. -/
theorem normalize_collect_items_of_canonical {v : Val} (h : normalize v = v) :
    normalize (collect (items v)) = collect (items v) :=
  normalize_collect_of_canonicalSupply (canonicalSupply_items_of_canonical h)

/-! ## Repeated spread is capture-mediated composition

The extracted model does not contain surface syntax. It represents BOTH
surface spellings of repeated spread — the stacked marker `value**` and the
grouped `(value*)*` — by the same composition

  `items (capture (items value))`,

because a spread expression produces a `Supply`, not a `Val`: the only way a
further postfix spread can apply is across the ordinary expression capture
boundary that turns the first spread's supply back into ONE value
(conceptually `spread(capture(spread(value)))`). The surface equation
`value** ≡ (value*)*` is therefore a semantic arity-interpretation law of
this extraction, not a parser theorem — parse-time lowering of the stacked
spelling is C#-side, and the authoritative evaluator guards
(`stackedSpreadAgreesWithGroupedCompositionalForm`,
`stackedSpreadMultiItemFixedPoint`, `stackedSpreadMixedSupplyStaysUnopened`
in `CoreTests/ListValues.lean`) pin the same behavior end to end through the full
model's `Result.spreadItems` after `Result.normalize ∘ Result.sequenceValue`
— exactly the composition `items ∘ capture` mirrors. They are executable
`#guard`s over the evaluator on concrete values, not theorems; the
first two compare the stacked and grouped spellings directly. Over the real
`Result` model the same family is proved for the production reopening helpers
the evaluator calls (`KatLangArityLaws.lean` § Repeated spread over the real
model: `reopen_spread_opens_only_a_lone_item`, `reopen_spread_zero`,
`reopen_spread_singleton`, `reopen_spread_fixed_point_of_non_singleton`,
`reopen_spread_fixed_iff`, `reopen_spread_is_not_recursive_flattening`), with
the grouped spelling's capture layer proved to be the stacked step
(`grouped_spread_layer_is_reopen`, through `combineOutputSlots`); the routing
of the evaluator through those helpers is proved per route
(`EvaluatorInstallation.spread_installs`, `capture_arm`, `rows_step`) and run on
whole programs by CoreTests `RepeatedSpread`. The `Expr`-level agreement of `E**` and `(E*)*` over
evaluation itself is `KatLangArityLaws/RepeatedSpreadProduction.lean`, not a theorem of this algebra.

The theorems below prove the exact behavior of that composition:

1. `items_capture` — the general law over arbitrary raw supplies, honest
   about normalization of noncanonical members;
2. `items_capture_of_canonicalSupply` — the observable cardinality split
   under the canonical-supply invariant;
3. `repeated_spread_cardinality` — the value-level law interpreting
   `value** ≡ (value*)*`;
4. the zero-item, singleton, and non-singleton/multi fixed-point
   corollaries, with `repeated_spread_fixed_iff` as the complete
   characterization;
5. executable examples with explicit anti-flattening checks.

Repeated spread is ordinary composition through capture: only a LONE
structured item can open one more boundary (through singleton capture); a
canonical multi-item supply is a fixed point whose structured members are
never opened. It is NEVER recursive flattening.
-/

/-- The general capture-then-spread law over ARBITRARY raw supplies. Capture
groups the supply and normalizes (`capture = normalize ∘ Val.seq`), so
re-spreading yields: nothing for the empty supply; the item view of the
NORMALIZED lone item for a singleton (a raw noncanonical singleton is
normalized before the second spread reads it); and the element-wise
normalized supply for two or more items. Multi-item members are normalized
in place rather than passed through `items`: canonical structure boundaries
stay intact, while raw redundant singleton-sequence boundaries may collapse
as part of ordinary normalization. -/
theorem items_capture (xs : Supply) :
    items (capture xs) =
      match xs with
      | [] => []
      | [v] => items (normalize v)
      | a :: b :: t => normalizeList (a :: b :: t) := by
  cases xs with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => rfl
    | cons b t2 => rfl

/-- The observable-runtime simplification: on a CANONICAL supply the
normalization inside `items_capture` is invisible, leaving the exact
cardinality split of capture-then-spread — zero items re-supply zero items,
a lone item `v` re-supplies `items v` (the one case where another boundary
can open), and two or more items re-supply exactly themselves. -/
theorem items_capture_of_canonicalSupply {xs : Supply} :
    canonicalSupply xs →
    items (capture xs) =
      match xs with
      | [v] => items v
      | other => other := by
  intro h
  cases xs with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil =>
      have ha : normalize a = a :=
        (canonicalSupply_iff_forall [a]).mp h a List.mem_cons_self
      show items (normalize a) = items a
      rw [ha]
    | cons b t2 => exact h

/-- The value-level repeated-spread law — the arity interpretation of the
surface equation `value** ≡ (value*)*` (both spellings mean
`items (capture (items v))`). For a canonical value the first spread's
supply is canonical (`canonicalSupply_items_of_canonical`), so the
cardinality split applies directly: a lone supplied item `x` re-opens as
`items x`; every other first-spread supply — empty or multi-item — is
re-supplied exactly. -/
theorem repeated_spread_cardinality {v : Val} (hv : normalize v = v) :
    items (capture (items v)) =
      match items v with
      | [x] => items x
      | other => other :=
  items_capture_of_canonicalSupply (canonicalSupply_items_of_canonical hv)

/-- Zero-item fixed point: a value whose spread contributes no items — `()`
or `[]`, and nothing else (`items_eq_nil_iff`) — re-spreads to no items: the
empty supply captures as the empty sequence value, whose spread is empty.
No canonicality premise is needed. -/
theorem repeated_spread_zero {v : Val} (h : items v = []) :
    items (capture (items v)) = [] := by
  rw [h, capture_empty, items_empty]

/-- The raw singleton bridge: capturing a one-item supply returns the
normalized item (`capture_singleton`), so the re-spread is the NORMALIZED
item's view. -/
theorem items_capture_singleton (v : Val) :
    items (capture [v]) = items (normalize v) := rfl

/-- Singleton law at the supply level: capturing a canonical lone item and
re-spreading opens exactly that item's own view — the ONE cardinality case
in which the second spread can expose another boundary. Canonicality is
needed for the lone supplied item itself. -/
theorem items_capture_singleton_of_canonical {v : Val} (h : normalize v = v) :
    items (capture [v]) = items v := by
  rw [items_capture_singleton, h]

/-- Value-level singleton law: when the first spread supplies exactly one
item `x`, repeated spread supplies `items x`. The canonicality that matters
is canonicality of `x`; it FOLLOWS from canonicality of `v`, because opening
a canonical value yields a canonical supply
(`canonicalSupply_items_of_canonical`). -/
theorem repeated_spread_singleton {v x : Val} (hv : normalize v = v)
    (h : items v = [x]) :
    items (capture (items v)) = items x := by
  have hx : normalize x = x := by
    have hc := canonicalSupply_items_of_canonical hv
    rw [h] at hc
    exact (canonicalSupply_iff_forall [x]).mp hc x List.mem_cons_self
  rw [h, items_capture_singleton, hx]

/-- Atom capture-then-spread is neutral outright: `capture [Val.atom n]` is
the atom itself, whose item view is the same singleton supply. -/
theorem items_capture_singleton_atom (n : Int) :
    items (capture [Val.atom n]) = [Val.atom n] := rfl

/-- Singleton SCALAR neutrality: when the lone supplied item is an atom the
second spread is invisible, so `[7]**` supplies `7` exactly like `[7]*`.
No canonicality premise is needed — atom capture is unconditionally
neutral (`items_capture_singleton_atom`). -/
theorem repeated_spread_singleton_atom {v : Val} {n : Int}
    (h : items v = [Val.atom n]) :
    items (capture (items v)) = items v := by
  rw [h, items_capture_singleton_atom]

/-- Non-singleton fixed point at the supply level: a canonical supply that
does not consist of exactly one item is re-supplied EXACTLY by
capture-then-spread. The captured sequence boundary re-opens to the same
items with every member intact — in particular, structured members are NOT
opened, so this is the law a recursive-flattening implementation would
violate. -/
theorem items_capture_fixed_point_of_non_singleton {xs : Supply}
    (hxs : canonicalSupply xs) (hlen : xs.length ≠ 1) :
    items (capture xs) = xs := by
  cases xs with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => exact absurd rfl hlen
    | cons b t2 => exact hxs

/-- Non-singleton fixed point at the value level: when the first spread
contributes zero or two-or-more items, `value**` supplies exactly what
`value*` supplies. -/
theorem repeated_spread_fixed_point_of_non_singleton {v : Val}
    (hv : normalize v = v) (hlen : (items v).length ≠ 1) :
    items (capture (items v)) = items v :=
  items_capture_fixed_point_of_non_singleton
    (canonicalSupply_items_of_canonical hv) hlen

/-- Multi-item specialization at the supply level: two or more canonical
items are always a fixed point of capture-then-spread. -/
theorem items_capture_fixed_point_of_multi {xs : Supply}
    (hxs : canonicalSupply xs) (hlen : 2 ≤ xs.length) :
    items (capture xs) = xs :=
  items_capture_fixed_point_of_non_singleton hxs (by omega)

/-- Multi-item specialization at the value level: a spread that contributes
two or more items is re-supplied unchanged by repeated spread. -/
theorem repeated_spread_fixed_point_of_multi {v : Val}
    (hv : normalize v = v) (hlen : 2 ≤ (items v).length) :
    items (capture (items v)) = items v :=
  items_capture_fixed_point_of_multi (canonicalSupply_items_of_canonical hv) hlen

/-- The values whose spread supplies exactly themselves-as-one-item are the
atoms: a sequence or list value cannot be its own lone stored item (the
structural order excludes it). `repeated_spread_fixed_iff` uses this to show that a lone atom is
the only singleton first spread that repeated spread leaves unchanged. -/
theorem items_eq_singleton_self_iff_atom (v : Val) :
    items v = [v] ↔ ∃ n, v = Val.atom n := by
  cases v with
  | atom n => exact ⟨fun _ => ⟨n, rfl⟩, fun _ => rfl⟩
  | seq xs =>
    constructor
    · intro h
      have hpay : [Val.seq xs] = xs := h.symm
      exact (list_payload_not_self xs (Val.seq xs) hpay
        (fun w hw => mem_ne_seq hw)).elim
    · rintro ⟨n, hn⟩
      cases hn
  | list xs =>
    constructor
    · intro h
      have hpay : [Val.list xs] = xs := h.symm
      exact (list_payload_not_self xs (Val.list xs) hpay
        (fun w hw => mem_ne_list hw)).elim
    · rintro ⟨n, hn⟩
      cases hn

/-- Complete fixed-point characterization of repeated spread: for a
canonical value, `value**` supplies exactly what `value*` supplies IFF the
first spread is not a singleton, or its lone item is an atom. Equivalently:
the second spread can expose another boundary ONLY through singleton capture
of a lone structured item — never by opening the members of a multi-item
supply. -/
theorem repeated_spread_fixed_iff {v : Val} (hv : normalize v = v) :
    items (capture (items v)) = items v ↔
      (items v).length ≠ 1 ∨ ∃ n, items v = [Val.atom n] := by
  constructor
  · intro hfix
    cases hx : items v with
    | nil =>
      left
      simp only [List.length_nil]
      omega
    | cons a t =>
      cases t with
      | cons b t2 =>
        left
        simp only [List.length_cons]
        omega
      | nil =>
        right
        have ha : normalize a = a := by
          have hc := canonicalSupply_items_of_canonical hv
          rw [hx] at hc
          exact (canonicalSupply_iff_forall [a]).mp hc a List.mem_cons_self
        rw [hx, items_capture_singleton, ha] at hfix
        obtain ⟨n, hn⟩ := (items_eq_singleton_self_iff_atom a).mp hfix
        exact ⟨n, by rw [hn]⟩
  · rintro (hlen | ⟨n, hn⟩)
    · exact repeated_spread_fixed_point_of_non_singleton hv hlen
    · rw [hn, items_capture_singleton_atom]

-- `()**` and `[]**`: zero-item fixed points — both empty structures
-- re-spread to no items.
example : items (capture (items (Val.seq []))) = [] := rfl
example : items (capture (items (Val.list []))) = [] := rfl

-- `[[7]]*` supplies the inner list `[7]`; `[[7]]**` singleton-captures that
-- lone structured item and opens ONE more boundary, supplying `7`.
example : items (Val.list [Val.list [Val.atom 7]]) = [Val.list [Val.atom 7]] := rfl
example :
    items (capture (items (Val.list [Val.list [Val.atom 7]])))
      = [Val.atom 7] := rfl

-- `[7]*` and `[7]**` both supply `7`: singleton scalar neutrality.
example :
    items (capture (items (Val.list [Val.atom 7])))
      = items (Val.list [Val.atom 7]) := rfl

-- Triple chain on `[[[7]]]`: each written star crosses one more capture
-- boundary and opens exactly one lone-list boundary — `[[[7]]]*` supplies
-- `[[7]]`, `[[[7]]]**` supplies `[7]`, `[[[7]]]***` supplies `7`. Ordinary
-- composition, one boundary at a time — never all at once.
example :
    items (Val.list [Val.list [Val.list [Val.atom 7]]])
      = [Val.list [Val.list [Val.atom 7]]] := rfl
example :
    items (capture (items (Val.list [Val.list [Val.list [Val.atom 7]]])))
      = [Val.list [Val.atom 7]] := rfl
example :
    items (capture (items (capture (items
      (Val.list [Val.list [Val.list [Val.atom 7]]])))))
      = [Val.atom 7] := rfl

/-- Multi-item fixed point, pinned concretely: `[[1, 2], [3, 4]]**` supplies
the SAME two intact inner lists as `[[1, 2], [3, 4]]*` — the
extraction-side mirror of the authoritative evaluator guard
`stackedSpreadMultiItemFixedPoint` in `CoreTests/ListValues.lean`. -/
theorem repeated_spread_multi_item_fixed_point :
    items (capture (items (Val.list
        [Val.list [Val.atom 1, Val.atom 2], Val.list [Val.atom 3, Val.atom 4]])))
      = [Val.list [Val.atom 1, Val.atom 2], Val.list [Val.atom 3, Val.atom 4]] := rfl

/-- The explicit anti-flattening check: the multi-item repeated spread is
NOT `1, 2, 3, 4`. A hypothetical per-item lift — concatenating `items` over
every supplied member (`concatMap`-style recursive flattening) — would
produce exactly that supply here, so this inequality together with the fixed
points above is the mutation check that rules such an implementation out. -/
theorem repeated_spread_not_recursive_flattening :
    items (capture (items (Val.list
        [Val.list [Val.atom 1, Val.atom 2], Val.list [Val.atom 3, Val.atom 4]])))
      ≠ [Val.atom 1, Val.atom 2, Val.atom 3, Val.atom 4] := by
  decide

/-- Mixed multi-item fixed point: `[[1, 2], 3]**` keeps the inner list
intact as the first supplied item and the scalar as the second — the second
spread re-spreads the captured pair; it does not selectively open the
structured member (mirror of the authoritative
`stackedSpreadMixedSupplyStaysUnopened`). -/
theorem repeated_spread_mixed_supply_fixed_point :
    items (capture (items
        (Val.list [Val.list [Val.atom 1, Val.atom 2], Val.atom 3])))
      = [Val.list [Val.atom 1, Val.atom 2], Val.atom 3] := rfl

/-- The mixed anti-flattening twin: the mixed supply does not flatten to
`1, 2, 3` either. -/
theorem repeated_spread_mixed_not_recursive_flattening :
    items (capture (items
        (Val.list [Val.list [Val.atom 1, Val.atom 2], Val.atom 3])))
      ≠ [Val.atom 1, Val.atom 2, Val.atom 3] := by
  decide

end CoreArityAlgebra
