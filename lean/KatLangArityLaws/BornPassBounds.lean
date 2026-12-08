import KatLangArityLaws.BornPassBinder

open KatLang KatLang.EvaluatorCore

/-!
# Born-cell pass: activation bounds of the pure constructions the bodies make (ledger E-18.11)

Every scope level an evaluator body puts into an expression, an algorithm, a context or a supply comes from
one it was given: the lemmas here say so for the pure constructors the bodies outside
`HeapInsertionCellsBorn.Covered` use, and register them with the leaf solver of `bp_tac`. A container of values
(results, counted results, addresses) holds no scope level.
-/

namespace KatLang.BornPass

open KatLang.HeapInsertionCellsBorn (Reached Grows GMono BSound bnd Bnd shapeBnd)
open KatLang.HeapInsertionProbeSettles (CellsBorn BornSusp BExpr BExprs BAlg BCtx BScope BChain BProps boundLevel)

section Free
variable {n : Nat}

@[bp_simp] theorem bnd_list_result (xs : List Result) : bnd n xs ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ => trivial⟩
@[bp_simp] theorem bnd_counted (r : CountedResult) : bnd n r ↔ True := ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
@[bp_simp] theorem bnd_list_counted (xs : List CountedResult) : bnd n xs ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ => ⟨trivial, trivial⟩⟩
@[bp_simp] theorem bnd_opt_list_result (o : Option (List Result)) : bnd n o ↔ True :=
  ⟨fun _ => trivial, fun _ _ _ _ _ => trivial⟩
@[bp_simp] theorem bnd_list_nat (xs : List Nat) : bnd n xs ↔ True := ⟨fun _ => trivial, fun _ _ _ => trivial⟩
@[bp_simp] theorem bnd_opt_nat (o : Option Nat) : bnd n o ↔ True := ⟨fun _ => trivial, fun _ _ _ => trivial⟩
@[bp_simp] theorem bnd_expr_stringLiteral (x : String) : bnd n (Expr.stringLiteral x) ↔ True :=
  ⟨fun _ => trivial, fun _ => trivial⟩
@[bp_simp] theorem bnd_expr_boolLiteral (x : Bool) : bnd n (Expr.boolLiteral x) ↔ True :=
  ⟨fun _ => trivial, fun _ => trivial⟩
@[bp_simp] theorem bnd_expr_emptySequence (x : Nat) : bnd n (Expr.emptySequence x) ↔ True :=
  ⟨fun _ => trivial, fun _ => trivial⟩

theorem bnd_retainedSourced (slice : List Nat) : bnd n (retainedSourced slice) := by
  intro x m
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp m
  exact ⟨trivial, fun _ h => nomatch h⟩

theorem bnd_ofExpr {e : Expr} (h : bnd n e) : bnd n (Algorithm.ofExpr e) :=
  ⟨trivial, trivial, trivial, h, trivial⟩

theorem bnd_map {α β : Type} [Bnd β] {f : α → β} {xs : List α} (h : ∀ x, bnd n (f x)) : bnd n (xs.map f) := by
  intro y m
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp m
  exact h x

theorem flatBinder_bnd {a simple : Algorithm} (h : flatBinderUserEquivalent? a = some simple) (ha : bnd n a) :
    bnd n simple := by
  unfold flatBinderUserEquivalent? at h
  split at h
  · rename_i parent opens branch id
    split at h
    · cases h
      have body : BAlg n branch.body := by
        have branches := HeapInsertionProbeSettles.BAlg.branches ha
        obtain ⟨pattern, inner⟩ := branch
        exact branches.1
      have wired := HeapInsertionProbeSettles.childOf_bnd ha body
      exact ⟨wired.parent, wired.opens, wired.props, wired.output⟩
    · cases h
  · cases h

/-- A stage's direct callback is the algorithm its cell's suspension holds. -/
theorem GotS.directCallback {st s : EvalState} (v : GotS st s) {a : Nat} {alg : Algorithm}
    (h : st.needs[a]?.bind LazyList.directCallback? = some alg) : bnd s.lexicalActivations.size alg := by
  cases hc : st.needs[a]? with
  | none => rw [hc] at h; cases h
  | some cell =>
    rw [hc] at h
    have hb := (v.cellB hc).1
    simp only [Option.bind_some] at h
    unfold LazyList.directCallback? at h
    split at h
    · rename_i algorithm c vals hs
      split at h
      · cases h
        rw [hs] at hb
        exact hb.1
      · cases h
    · cases h

@[bp_simp] theorem bnd_alg_mk (p : Option ScopeCtx) (ps : List ParameterPattern) (op : List Expr)
    (pr : List PropDef) (out : List Expr) (id : Option PropertyIdentity) :
    bnd n (Algorithm.mk p ps op pr out id) ↔ BChain n p ∧ bnd n op ∧ bnd n pr ∧ bnd n out :=
  ⟨fun h => ⟨h.1, bExprs_iff.1 h.2.1, bProps_iff.1 h.2.2.1, bExprs_iff.1 h.2.2.2⟩,
   fun h => ⟨h.1, bExprs_iff.2 h.2.1, bProps_iff.2 h.2.2.1, bExprs_iff.2 h.2.2.2⟩⟩
@[bp_simp] theorem bnd_alg_conditional (p : Option ScopeCtx) (op : List Expr) (bs : List CondBranch)
    (id : Option PropertyIdentity) :
    bnd n (Algorithm.conditional p op bs id) ↔ BChain n p ∧ bnd n op ∧ bnd n bs :=
  ⟨fun h => ⟨h.1, bExprs_iff.1 h.2.1, bBranches_iff.1 h.2.2⟩,
   fun h => ⟨h.1, bExprs_iff.2 h.2.1, bBranches_iff.2 h.2.2⟩⟩
@[bp_simp] theorem bnd_alg_alias (p : Option ScopeCtx) (op : List Expr) (pr : List PropDef) (target : Expr)
    (id : Option PropertyIdentity) (r : Bool) :
    bnd n (Algorithm.alias p op pr target id r) ↔ BChain n p ∧ bnd n op ∧ bnd n pr ∧ bnd n target :=
  ⟨fun h => ⟨h.1, bExprs_iff.1 h.2.1, bProps_iff.1 h.2.2.1, h.2.2.2⟩,
   fun h => ⟨h.1, bExprs_iff.2 h.2.1, bProps_iff.2 h.2.2.1, h.2.2.2⟩⟩

theorem bAlg_mk_intro {p : Option ScopeCtx} {ps : List ParameterPattern} {op : List Expr} {pr : List PropDef}
    {out : List Expr} {id : Option PropertyIdentity} (h1 : BChain n p) (h2 : bnd n op) (h3 : bnd n pr)
    (h4 : bnd n out) : bnd n (Algorithm.mk p ps op pr out id) := (bnd_alg_mk p ps op pr out id).2 ⟨h1, h2, h3, h4⟩
theorem bAlg_conditional_intro {p : Option ScopeCtx} {op : List Expr} {bs : List CondBranch}
    {id : Option PropertyIdentity} (h1 : BChain n p) (h2 : bnd n op) (h3 : bnd n bs) :
    bnd n (Algorithm.conditional p op bs id) := (bnd_alg_conditional p op bs id).2 ⟨h1, h2, h3⟩
theorem bAlg_alias_intro {p : Option ScopeCtx} {op : List Expr} {pr : List PropDef} {target : Expr}
    {id : Option PropertyIdentity} {r : Bool} (h1 : BChain n p) (h2 : bnd n op) (h3 : bnd n pr)
    (h4 : bnd n target) : bnd n (Algorithm.alias p op pr target id r) :=
  (bnd_alg_alias p op pr target id r).2 ⟨h1, h2, h3, h4⟩

theorem bnd_drop_head {α : Type} [Bnd α] {xs rest : List α} {x : α} {i : Nat}
    (e : List.drop i xs = x :: rest) (h : bnd n xs) : bnd n x :=
  h x (List.mem_of_mem_drop (by rw [e]; exact List.mem_cons_self))
theorem bnd_getElem? {α : Type} [Bnd α] {xs : List α} {x : α} {i : Nat} (e : xs[i]? = some x) (h : bnd n xs) :
    bnd n x := h x (List.mem_of_getElem? e)
theorem bnd_head? {α : Type} [Bnd α] {xs : List α} {x : α} (e : xs.head? = some x) (h : bnd n xs) : bnd n x :=
  h x (List.mem_of_mem_head? e)
theorem bnd_eq_cons_head {α : Type} [Bnd α] {xs rest : List α} {x : α} (e : xs = x :: rest) (h : bnd n xs) :
    bnd n x := h x (by rw [e]; exact List.mem_cons_self)
theorem bnd_eq_cons_tail {α : Type} [Bnd α] {xs rest : List α} {x : α} (e : xs = x :: rest) (h : bnd n xs) :
    bnd n rest := fun y hy => h y (by rw [e]; exact List.mem_cons_of_mem _ hy)
theorem bnd_take {α : Type} [Bnd α] {xs : List α} (i : Nat) (h : bnd n xs) : bnd n (xs.take i) :=
  fun y hy => h y (List.mem_of_mem_take hy)
theorem bnd_drop {α : Type} [Bnd α] {xs : List α} (i : Nat) (h : bnd n xs) : bnd n (xs.drop i) :=
  fun y hy => h y (List.mem_of_mem_drop hy)
theorem bnd_reverse {α : Type} [Bnd α] {xs : List α} (h : bnd n xs) : bnd n xs.reverse :=
  fun y hy => h y (List.mem_reverse.mp hy)
theorem bnd_filter {α : Type} [Bnd α] {xs : List α} (p : α → Bool) (h : bnd n xs) : bnd n (xs.filter p) :=
  fun y hy => h y (List.mem_filter.mp hy).1

theorem bnd_propDefAny {a : Algorithm} {k : Ident} {p : PropDef} (h : a.lookupPropDefAny? k = some p)
    (ha : bnd n a) : bnd n p.alg := HeapInsertionProbeSettles.bnd_lookupPropDefAny ha h
theorem bnd_propDefAny_prop {a : Algorithm} {k : Ident} {p : PropDef} (h : a.lookupPropDefAny? k = some p)
    (ha : bnd n a) : bnd n p :=
  HeapInsertionCellsBorn.bProp_of_alg (HeapInsertionProbeSettles.bnd_lookupPropDefAny ha h)
theorem bnd_map_mem {α β : Type} [Bnd β] {f : α → β} {xs : List α} (h : ∀ x ∈ xs, bnd n (f x)) :
    bnd n (xs.map f) := by
  intro y m
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp m
  exact h x hx
theorem bnd_param' (x : Ident) : bnd n (Expr.param x) := trivial
theorem bnd_resolve' (x : Ident) : bnd n (Expr.resolve x) := trivial
theorem bnd_num' (x : Int) : bnd n (Expr.num x) := trivial
theorem bnd_str' (x : String) : bnd n (Expr.stringLiteral x) := trivial
theorem bnd_bool' (x : Bool) : bnd n (Expr.boolLiteral x) := trivial
theorem bnd_empty' (x : Nat) : bnd n (Expr.emptySequence x) := trivial
theorem bnd_none' {α : Type} [Bnd α] : bnd n (none : Option α) := fun _ h => nomatch h
theorem bnd_nil' {α : Type} [Bnd α] : bnd n ([] : List α) := fun _ h => nomatch h
theorem bnd_some' {α : Type} [Bnd α] {x : α} (h : bnd n x) : bnd n (some x) := (bnd_some x).2 h
theorem bnd_cons' {α : Type} [Bnd α] {x : α} {xs : List α} (h : bnd n x) (hs : bnd n xs) : bnd n (x :: xs) :=
  (bnd_cons x xs).2 ⟨h, hs⟩
theorem bnd_append' {α : Type} [Bnd α] {xs ys : List α} (h : bnd n xs) (hs : bnd n ys) : bnd n (xs ++ ys) :=
  (bnd_append xs ys).2 ⟨h, hs⟩
theorem bnd_getD {α : Type} [Bnd α] {o : Option α} {d : α} (h : bnd n o) (hd : bnd n d) : bnd n (o.getD d) := by
  cases o with
  | none => exact hd
  | some x => exact h x rfl
theorem bnd_snd {α β : Type} [Bnd α] [Bnd β] {x : α × β} (h : bnd n x) : bnd n x.2 := h.2
theorem bnd_fst {α β : Type} [Bnd α] [Bnd β] {x : α × β} (h : bnd n x) : bnd n x.1 := h.1

theorem sequenceConstructLeavesLoop_bnd (pending acc : List Expr) (hp : bnd n pending) (ha : bnd n acc) :
    bnd n (sequenceConstructLeavesLoop pending acc) := by
  fun_induction sequenceConstructLeavesLoop pending acc with
  | case1 acc => exact bnd_reverse ha
  | case2 rest acc left right ih =>
    refine ih ?_ ha
    intro x hx
    have h0 := hp _ List.mem_cons_self
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h0.1
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact h0.2
      · exact hp x (List.mem_cons_of_mem _ hx)
  | case3 rest acc current hne ih =>
    exact ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (bnd_cons' (hp _ List.mem_cons_self) ha)

theorem sequenceConstructLeaves_bnd {e : Expr} (h : bnd n e) : bnd n (sequenceConstructLeaves e) :=
  sequenceConstructLeavesLoop_bnd [e] [] (bnd_cons' h bnd_nil') bnd_nil'

theorem peelSequenceSpreadLayers_bnd : ∀ (e : Expr) (k : Nat), bnd n e → bnd n (peelSequenceSpreadLayers e k).1 := by
  intro e k
  fun_induction peelSequenceSpreadLayers e k with
  | case1 operand k ih => exact fun h => ih h
  | case2 e k hne => exact fun h => h

theorem peel_bnd {e : Expr} {k : Nat} (h : bnd n e) : bnd n (peelSequenceSpreadLayers e k).fst :=
  peelSequenceSpreadLayers_bnd e k h

theorem prepareLexicalDotCallArgs_bnd {receiver : Expr} {extraArgs : Option OutputBundle} (hr : bnd n receiver)
    (he : bnd n extraArgs) : bnd n (prepareLexicalDotCallArgs receiver extraArgs) :=
  bnd_append' (bnd_cons' hr bnd_nil') (bnd_getD he bnd_nil')

theorem bnd_arg_algorithm {x : ResolvedArgumentAlgorithm} (h : bnd n x) : bnd n x.algorithm := h.1
theorem bnd_arg_source {x : ResolvedArgumentAlgorithm} (h : bnd n x) : bnd n x.source? := h.2
theorem bnd_item_algorithm {x : CallableCallItem} (h : bnd n x) : bnd n x.algorithm? := h.1
theorem bnd_item_source {x : CallableCallItem} (h : bnd n x) : bnd n x.source? := h.2.1
theorem bnd_item_callable {x : CallableCallItem} (h : bnd n x) : bnd n x.callable? := h.2.2
theorem bnd_callbackSlot {slot : ResolvedArgumentAlgorithm} (h : bnd n slot) :
    bnd n (LazyList.callbackSlot slot) := by
  unfold LazyList.callbackSlot
  split
  · trivial
  · exact h.1
theorem selectDotEdge_member {ctx : EvalCtx} {target : Expr} {name : Ident} {o : Option Algorithm}
    {a : Algorithm} {p : PropDef} {reads : List Nat}
    (e : selectDotEdge ctx target name o = .ok (.member a p reads)) (h : bnd n o) : bnd n a ∧ bnd n p := by
  unfold selectDotEdge at e
  split at e
  · cases e
  · rename_i targetAlg
    have ht : bnd n targetAlg := h targetAlg rfl
    split at e
    · rename_i p0 hp0
      -- A member the receiver declares twice is refused (`memberDuplicate?`).
      split at e
      · cases e
      · split at e
        · cases e
        · cases e
          exact ⟨ht, HeapInsertionCellsBorn.bProp_of_alg (HeapInsertionProbeSettles.bnd_lookupPropDefAny ht hp0)⟩
    · split at e <;> cases e
theorem selectDotEdge_alg {ctx : EvalCtx} {target : Expr} {name : Ident} {o : Option Algorithm}
    {a : Algorithm} {p : PropDef} {reads : List Nat}
    (e : selectDotEdge ctx target name o = .ok (.member a p reads)) (h : bnd n o) : bnd n a :=
  (selectDotEdge_member e h).1
theorem selectDotEdge_prop {ctx : EvalCtx} {target : Expr} {name : Ident} {o : Option Algorithm}
    {a : Algorithm} {p : PropDef} {reads : List Nat}
    (e : selectDotEdge ctx target name o = .ok (.member a p reads)) (h : bnd n o) : bnd n p :=
  (selectDotEdge_member e h).2
theorem bnd_terminal_alg {t : AliasTerminal} (h : bnd n t) : bnd n t.alg := by
  cases t with
  | plain a _ => exact h
  | binding o p a _ => exact h.2.2
  | runtime a _ => exact h
theorem bnd_terminal_ownerOr {t : AliasTerminal} {d : Algorithm} (h : bnd n t) (hd : bnd n d) :
    bnd n (t.ownerOr d) := by
  cases t with
  | plain a _ => exact hd
  | binding o p a _ => exact h.1
  | runtime a _ => exact hd
theorem bnd_terminal_bindingOr {t : AliasTerminal} {d : PropDef} (h : bnd n t) (hd : bnd n d) :
    bnd n (t.bindingOr d) := by
  cases t with
  | plain a _ => exact hd
  | binding o p a _ => exact h.2.1
  | runtime a _ => exact hd

theorem bnd_resolved_alg {r : ResolvedProperty} (h : bnd n r) : bnd n r.alg := h.2.2
theorem bnd_resolved_owner {r : ResolvedProperty} (h : bnd n r) : bnd n r.owner := h.1
theorem bnd_resolved_binding {r : ResolvedProperty} (h : bnd n r) : bnd n r.binding := h.2.1

end Free

attribute [bp_lemmas] bnd_arg_algorithm bnd_arg_source bnd_item_algorithm bnd_item_source bnd_item_callable
  bnd_callbackSlot selectDotEdge_alg selectDotEdge_prop bnd_terminal_alg bnd_terminal_ownerOr bnd_terminal_bindingOr
  And.intro bnd_map_mem bnd_param' bnd_resolve' bnd_num' bnd_str' bnd_bool' bnd_empty' bnd_none' bnd_nil'
  bnd_some' bnd_cons' bnd_append' bnd_getD bnd_snd bnd_fst sequenceConstructLeaves_bnd peel_bnd
  prepareLexicalDotCallArgs_bnd KatLang.AddressInvariant.validAddresses_takePrefix
  bnd_retainedSourced bnd_ofExpr bnd_map flatBinder_bnd GotS.directCallback bAlg_mk_intro
  bAlg_conditional_intro bAlg_alias_intro bnd_drop_head bnd_getElem? bnd_head? bnd_eq_cons_head bnd_eq_cons_tail
  bnd_take bnd_drop bnd_reverse bnd_filter bnd_propDefAny bnd_propDefAny_prop bnd_resolved_alg bnd_resolved_owner
  bnd_resolved_binding KatLang.HeapInsertionCellsBorn.aliasPropertyView_bnd
  KatLang.HeapInsertionCellsBorn.bProp_of_alg
attribute [bp_fwd] selectDotEdge_alg selectDotEdge_prop flatBinder_bnd GotS.directCallback bnd_drop_head bnd_getElem? bnd_head? bnd_eq_cons_head
  bnd_eq_cons_tail bnd_propDefAny bnd_propDefAny_prop

/-! ## Operations whose combined contract is proved in `HeapInsertionCellsBorn*.lean` -/

/-- The noted lexical lookup: the selection it answers is bounded
    (`HeapInsertionCellsBorn.lookupNoted_bsound`). -/
theorem lookupNoted_spec {P : EvalState → Prop} {a : Algorithm} {name : Ident} {ctx : EvalCtx}
    (hreq : ∀ s, P s → Bd s a ∧ Bd s ctx) :
    CSound P (lookupLexicalPropertyNoted a name ctx) (fun r s => Bd s r) :=
  fun hp => HeapInsertionCellsBorn.lookupNoted_bsound hp hreq

/-- A stage's callback cell (`HeapInsertionCellsBorn.callbackCell_bsound`). -/
theorem callbackCell_spec {P : EvalState → Prop} {b : Builtin}
    {descriptors : List SequenceBuiltinSuffixArgDescriptor} {controls : List PreparedSequenceBuiltinSuffixArg}
    {index : Nat} (hreq : ∀ s, P s → SuffixLV s controls) :
    CSound P (LazyList.callbackCell b descriptors controls index) (fun a s => a < s.needs.size) :=
  fun _ => HeapInsertionCellsBorn.callbackCell_bsound b descriptors controls index hreq

/-- The stage adapter (`HeapInsertionCellsBorn.stageCallback_bsound`). -/
theorem stageCallback_spec {P : EvalState → Prop} {b : Builtin} {metadata : SequenceBuiltinMetadata}
    {controls : List PreparedSequenceBuiltinSuffixArg} (hreq : ∀ s, P s → SuffixLV s controls) :
    CSound P (LazyList.stageCallback b metadata controls) (fun a s => a < s.needs.size) :=
  fun _ => HeapInsertionCellsBorn.stageCallback_bsound b metadata controls hreq

/-- The raw lexical lookup reads no state: the selection it answers is bounded
    (`HeapInsertionCellsBorn.okPost_lexicalSelection`). -/
theorem lookupRaw_spec {P : EvalState → Prop} {a : Algorithm} {name : Ident} {ctx : EvalCtx}
    (hreq : ∀ s, P s → Bd s a ∧ Bd s ctx) :
    CSound P (lookupLexicalPropertyRaw a name ctx) (fun r s => Bd s r) :=
  fun _ => HeapInsertionCellsBorn.bsound_stateFree (MemberSettled.sf_lookupLexicalPropertyRaw a name ctx)
    (fun s ps => HeapInsertionCellsBorn.okPost_lexicalSelection (hreq s ps).1 (hreq s ps).2)

/-- A stored suspended expression read through the suspension projection: its source and caller are bounded. -/
theorem GotS.susp_mapB {st s : EvalState} (v : GotS st s) {i : Nat} {src : Expr} {caller : EvalCtx} {vals : ValEnv}
    (h : (st.needs[i]?).map NeedCell.suspension = some (.expression src caller vals)) :
    bnd s.lexicalActivations.size src ∧ bnd s.lexicalActivations.size caller := by
  cases hc : st.needs[i]? with
  | none => rw [hc] at h; cases h
  | some cell =>
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hb := (v.cellB hc).1
    rw [h] at hb
    exact hb
theorem GotS.susp_map_source {st s : EvalState} (v : GotS st s) {i : Nat} {src : Expr} {caller : EvalCtx}
    {vals : ValEnv} (h : (st.needs[i]?).map NeedCell.suspension = some (.expression src caller vals)) :
    bnd s.lexicalActivations.size src := (v.susp_mapB h).1
theorem GotS.susp_map_caller {st s : EvalState} (v : GotS st s) {i : Nat} {src : Expr} {caller : EvalCtx}
    {vals : ValEnv} (h : (st.needs[i]?).map NeedCell.suspension = some (.expression src caller vals)) :
    bnd s.lexicalActivations.size caller := (v.susp_mapB h).2

attribute [bp_lemmas] GotS.susp_map_source GotS.susp_map_caller
attribute [bp_fwd] GotS.susp_map_source GotS.susp_map_caller

attribute [bp_spec] lookupRaw_spec
attribute [bp_spec] lookupNoted_spec callbackCell_spec stageCallback_spec

end KatLang.BornPass
