import Lean

/-!
# Activation chains: the label attributes of the dialogue walker (ledger E-37)

`ActivationChainWalk.lean` walks the actual evaluator body dialogues of `EvaluatorDialogue` against the minting
contract of `ActivationChainMinting`. Its lemma tables are registered here, in a module of their own, because an
attribute cannot be used in the module that registers it.
-/

/-- Backward lemmas of the walker's leaf solver: each concludes that a value is minted in a world (or a state
    invariant) from premises the solver proves in turn. -/
register_label_attr mint_lemmas

/-- Forward lemmas of the walker's leaf solver: each derives a fact from hypotheses. -/
register_label_attr mint_fwd

/-- Operation contracts of the walker's triple procedure: `MSound w (op …) Q`, indexed by the head of `op`. -/
register_label_attr ms_spec

/-- Dialogue contracts of named helper witnesses: `DialogueMinted Q w ((Proofs.… …) s).1`, indexed by the head
    of the witness. -/
register_label_attr dm_spec

/-- Report every walker leaf and step slower than this many milliseconds, and the time of each `dm_tac` call
    (`0`: no report). Lines go to the file the environment variable `DM_PROFILE_FILE` names, else to standard
    error. -/
register_option dm.profile : Nat := { defValue := 0, descr := "report walker leaves slower than this many ms" }

/-- Whether the walker derives the facts of discriminant equations again after each forward round. -/
register_option dm.eqRounds : Bool := { defValue := true, descr := "re-derive equation facts in forward rounds" }

/-- Whether the walker appends one line per walked goal to the profile file (diagnosis only). -/
register_option dm.trace : Bool := { defValue := false, descr := "trace every walked goal" }
