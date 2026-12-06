import Lean

/-!
# Born-cell pass: the label attributes of its procedure (ledger E-18.11)

`BornPassTriple.lean` runs E-5's syntax-directed procedure (`AddressInvariantTactic.lean`) over the combined
triple of `HeapInsertionCellsBorn.lean`. Its three lemma tables are registered here, in a module of their own,
because an attribute cannot be used in the module that registers it.
-/

/-- The activation-bound lemmas of the `bp_tac` leaf solver (`bp_sbe`, a head-indexed backward prover). It also
    reads E-5's `ht_lemmas`. -/
register_label_attr bp_lemmas

/-- The forward lemmas of the `bp_tac` leaf solver (`bp_fwd`): each derives a fact from facts. It also reads
    E-5's `ht_fwd`. -/
register_label_attr bp_fwd

/-- The registered operation contracts of `bp_tac`: `CSound P (op …) Post` with every requirement an explicit
    premise; indexed by the head of `op`. -/
register_label_attr bp_spec

/-- The normal form of a `bp_tac` leaf: the bound, or the validity, of a constructed value as that of its
    parts. -/
register_simp_attr bp_simp
