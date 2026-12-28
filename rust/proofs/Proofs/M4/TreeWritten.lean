import Proofs.M4.CoreWritten
import Proofs.M4.TapeCodes
import Proofs.M4.TreeTour
import Relations.M4.HostImage

/-! Two class labels of the declaration check are equal exactly if the
canonical expressions behind them are one written expression. The way back
needs that the graph stores equal integers alike, because the canonical
model has one form for `1` and `1.0`. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open KatLang (Algorithm Expr ScopeCtx ComparisonLink)
open CoreTree (Item Agree Alike Linking)
open Structural ParentGraph Admit.Walk
open Written (native blockCode)
open Written.Keys (Labels Faithful parentage term description operator)

variable {g : graph.Graph} {acc : Slice host.Access} {word : graph.Name → String}
  {d : Network} {root : preflight.Part} {xs : List preflight.Part} {lab : Labels} {P : Prop}

/-- `a` stands for `b`. The way back may use `P`. -/
structure Mirror (P a b : Prop) : Prop where
  sound : a → b
  complete : P → b → a

theorem Mirror.exact {a b : Prop} (h : a ↔ b) : Mirror P a b := ⟨h.mp,fun _ => h.mpr⟩

theorem Mirror.of {a b a' b' : Prop} (h : Mirror P a b) (left : a' ↔ a) (right : b' ↔ b) :
    Mirror P a' b' :=
  ⟨fun x => right.mpr (h.sound (left.mp x)),fun p y => left.mpr (h.complete p (right.mp y))⟩

theorem Mirror.and {a b c e : Prop} (h : Mirror P a b) (h' : Mirror P c e) :
    Mirror P (a ∧ c) (b ∧ e) :=
  ⟨fun x => ⟨h.sound x.1,h'.sound x.2⟩,fun p y => ⟨h.complete p y.1,h'.complete p y.2⟩⟩

theorem Mirror.lists {α β : Type} {V : α → β → Prop} {R : α → α → Prop} {S : β → β → Prop}
    {as' bs : List α} {es fs : List β} (one : List.Forall₂ V as' es) (two : List.Forall₂ V bs fs)
    (each : ∀ x e y f, x ∈ as' → e ∈ es → y ∈ bs → V x e → V y f → Mirror P (R x y) (S e f)) :
    Mirror P (List.Forall₂ R as' bs) (List.Forall₂ S es fs) := by
  induction one generalizing bs fs with
  | nil =>
    cases two with
    | nil => exact .exact ⟨fun _ => .nil,fun _ => .nil⟩
    | cons => exact ⟨fun h => (nomatch h),fun _ h => (nomatch h)⟩
  | cons first _ ih =>
    cases two with
    | nil => exact ⟨fun h => (nomatch h),fun _ h => (nomatch h)⟩
    | cons second two =>
      refine ((each _ _ _ _ List.mem_cons_self List.mem_cons_self List.mem_cons_self first
        second).and (ih two fun x e y f p q r => each x e y f (List.mem_cons_of_mem _ p)
          (List.mem_cons_of_mem _ q) (List.mem_cons_of_mem _ r))).of List.forall₂_cons
        List.forall₂_cons

theorem map_same {α β : Type} (f : α → β) {us vs : List α} :
    us.map f = vs.map f ↔ List.Forall₂ (fun x y => f x = f y) us vs := by
  induction us generalizing vs with
  | nil => cases vs <;> simp
  | cons u us ih =>
    cases vs with
    | nil => simp
    | cons v vs => rw [List.forall₂_cons,←ih]; simp

/-! Blocks. -/

theorem parent_alike {p q : Option graph.Parent} {s t : Option ScopeCtx}
    (one : View g acc.val word (.parent p) (.parent s))
    (two : View g acc.val word (.parent q) (.parent t)) :
    p = q ↔ Written.contexts s t = true := by
  constructor
  · rintro rfl
    cases view_one one two
    cases s with
    | none => rfl
    | some s => exact CoreTree.scope_self s
  · intro same
    cases one with
    | root =>
      cases two with
      | root => rfl
      | level => cases same
    | @level q v a ps xs os ds s =>
      cases two with
      | root => cases same
      | @level q' v' a' ps' xs' os' ds' s' =>
        have first : (KatLang.PropertyIdentity.host q.val == .host q'.val) = true := by
          cases s <;> cases s' <;>
            simp only [Written.contexts,KatLang.sameDeclaringScope,Bool.and_eq_true] at same <;>
            simp_all
        have eq := CoreTree.identity_eq first
        injection eq with eq
        rw [UScalar.eq_of_val_eq eq]

theorem wiring_reads (a b : Algorithm) :
    KatLang.sameBlockWiring a b = Written.contexts a.parent b.parent := by
  unfold KatLang.sameBlockWiring
  cases a.parent <;> cases b.parent <;> rfl

/-- The declaration that a block names. -/
theorem face {i : graph.Instance} {a : Algorithm} (view : View g acc.val word (.body i) (.body a))
    {x : graph.Algorithm} (get : g.bodies.val[i.val]? = some x) :
    (native x.kind = 1#usize ∧ ∃ b, a = .builtin b ∧ builtins[x.identity.val]? = some b) ∨
      (native x.kind = 0#usize ∧ (Expr.algorithmExpr a).writtenTargetView =
        .algorithmExpr (.mk none [] [] [] [] (stamp x))) := by
  cases view with
  | native whole kind _ _ _ _ _ which =>
    rw [whole.stored] at get
    cases get
    exact .inl ⟨by rw [kind]; rfl,_,rfl,which⟩
  | @ordinary _ _ w _ _ _ _ _ _ whole kind =>
    rw [whole.stored] at get
    cases get
    refine .inr ⟨?_,by simp only [Expr.writtenTargetView,Algorithm.declarationId]⟩
    cases shape : x.kind <;> simp [HostRules.signed,shape] at kind ⊢ <;> rfl
  | family whole kind =>
    rw [whole.stored] at get
    cases get
    exact .inr ⟨by rw [kind]; rfl,by simp only [Expr.writtenTargetView,Algorithm.declarationId]⟩
  | «alias» whole kind =>
    rw [whole.stored] at get
    cases get
    exact .inr ⟨by rw [kind]; rfl,by simp only [Expr.writtenTargetView,Algorithm.declarationId]⟩

theorem builtin_one {i j : Nat} {b : KatLang.Builtin} (one : builtins[i]? = some b)
    (two : builtins[j]? = some b) : i = j := by
  have distinct : builtins.Nodup := by decide
  have here : i < builtins.length := (List.getElem?_eq_some_iff.mp one).choose
  exact (distinct.getElem?_inj here).mp (one.trans two.symm)

theorem block_alike {i j : graph.Instance} {a b : Algorithm}
    (one : View g acc.val word (.body i) (.body a)) (two : View g acc.val word (.body j) (.body b)) :
    parentage g i = parentage g j ↔ Alike a b := by
  obtain ⟨x,get,_,_,_,up⟩ := parts one
  obtain ⟨y,get',_,_,_,up'⟩ := parts two
  have codes : parentage g i = parentage g j ↔ blockCode x = blockCode y := by
    simp [parentage,get,get']
  rw [codes,Written.wiring,Alike,wiring_reads,←parent_alike up up',←and_assoc]
  refine and_congr_left fun _ => ?_
  rcases face one get with ⟨left,b',rfl,which⟩|⟨left,shape⟩ <;>
    rcases face two get' with ⟨right,c',rfl,which'⟩|⟨right,shape'⟩
  · rw [left,right]
    simp only [true_and,Expr.writtenTargetView,Expr.algorithmExpr.injEq,Algorithm.builtin.injEq]
    constructor
    · intro same
      rw [same,which'] at which
      exact (Option.some.inj which).symm
    · rintro rfl
      exact UScalar.eq_of_val_eq (builtin_one which which')
  · rw [left,right,shape']
    simp only [Expr.writtenTargetView,Expr.algorithmExpr.injEq,reduceCtorEq,iff_false,not_and]
    exact fun h => absurd h (Written.Keys.apart (by decide))
  · rw [left,right,shape]
    simp only [Expr.writtenTargetView,Expr.algorithmExpr.injEq,reduceCtorEq,iff_false,not_and]
    exact fun h => absurd h (Written.Keys.apart (by decide))
  · rw [left,right,shape,shape']
    simp only [true_and,Expr.algorithmExpr.injEq,Algorithm.mk.injEq,stamp,Option.some.injEq]
    constructor
    · intro same
      rw [same]
    · intro same
      exact UScalar.eq_of_val_eq (KatLang.PropertyIdentity.shared.inj same)

/-! Expressions. -/

/-- The nodes and the row lists that a term names. -/
def nodesOf (g : graph.Graph) : graph.Term → List graph.Node
  | .Call n _ | .Select n _ | .Spread n _ | .Unary _ n => [n]
  | .Dot n _ _ _ k => [n,k]
  | .Binary _ a b => [a,b]
  | .Comparison n k => n :: (g.links.val[k.val]?).toList.flatMap fun v => v.val.map (·.operand)
  | _ => []

def rowsOf : graph.Term → List graph.Rows
  | .Capture r | .List r | .Call _ r | .Select _ r => [r]
  | .Dot _ _ _ args _ => args.toList
  | _ => []

theorem names_reached (table : Table g d) (here : root ∈ d.nodes) {n : graph.Node}
    (r : Reached d root (.Expr n)) {v : graph.Expression} (get : g.nodes.val[n.val]? = some v) :
    (∀ m ∈ nodesOf g v.term, Reached d root (.Expr m)) ∧
      (∀ b ∈ rowsOf v.term, ∃ w, Reached d root (.Rows b w)) ∧
      ∀ i, v.term = .Block i → Reached d root (.Body i) := by
  have kids := table.read _ (arrived table here r)
  generalize d.children (.Expr n) = arcs at kids
  cases kids with
  | @expr _ v' atoms get' kids =>
    rw [get] at get'
    cases get'
    have reach : ∀ e ∈ termEdges v.term atoms, Reached d root e.part := fun e mem =>
      edge_reached table here r (.expr get kids) mem
    generalize v.term = t at kids reach
    refine ⟨fun m mem => reach (rowEdge m) ?_,fun b mem => ?_,fun i eq => ?_⟩
    · cases t with
      | Call | Select => simp_all [nodesOf,termEdges]
      | Dot => simpa [nodesOf,termEdges,rowEdge,bare] using mem
      | Spread | Unary | Binary =>
        cases kids
        simpa [nodesOf,termEdges,Ownership.tagged,rowEdge,bare] using mem
      | Comparison a k =>
        rw [Ownership.children] at kids
        cases links : g.links.val[k.val]? with
        | none => rw [links] at kids; cases kids
        | some ls =>
          rw [links] at kids
          cases kids
          simpa [nodesOf,termEdges,Ownership.tagged,links,List.map_map,Function.comp_def,rowEdge,
            bare] using mem
      | _ => cases mem
    · cases t with
      | Capture | Call =>
        cases List.mem_singleton.mp mem
        exact ⟨_,reach (bare (.Rows b false)) (by simp [termEdges])⟩
      | List | Select =>
        cases List.mem_singleton.mp mem
        exact ⟨_,reach (bare (.Rows b true)) (by simp [termEdges])⟩
      | Dot a n s args k => exact ⟨_,reach (bare (.Rows b false)) (by
          simpa [rowsOf,termEdges,rowEdge,bare] using mem)⟩
      | _ => cases mem
    · subst eq
      exact reach (bare (.Body i)) (by simp [termEdges])

theorem unary_sign {k j : lexer.Kind} {a b : KatLang.UnaryOp} (h : CoreView.Unary k a)
    (h' : CoreView.Unary j b) : operator k = operator j ↔ a = b := by
  cases h <;> cases h' <;> constructor <;> intro same <;>
    first | rfl | (cases same)

theorem binary_sign {k j : lexer.Kind} {a b : KatLang.BinaryOp} (h : CoreView.Binary k a)
    (h' : CoreView.Binary j b) : operator k = operator j ↔ a = b := by
  cases h <;> cases h' <;> constructor <;> intro same <;>
    first | rfl | (cases same)

theorem compare_sign {k j : lexer.Kind} {a b : KatLang.ComparisonOp} (h : CoreView.Compare k a)
    (h' : CoreView.Compare j b) : operator k = operator j ↔ a = b := by
  cases h <;> cases h' <;> constructor <;> intro same <;>
    first | rfl | (cases same)

/-- The constructor behind the first symbol of a key. -/
def unmark (c : Nat) : Nat :=
  (match c with
    | 0 => Expr.num 0
    | 1 => .stringLiteral ""
    | 2 | 3 => .boolLiteral true
    | 4 => .emptySequence
    | 5 => .resolve ""
    | 6 => .param ""
    | 9 => .algorithmExpr (.builtin .tickBuiltin)
    | 10 => .capture []
    | 11 => .listLiteral []
    | 12 => .call .emptySequence []
    | 13 => .dotMember .emptySequence "" .emptySequence none
    | 14 => .index .emptySequence []
    | 15 => .sequenceSpread .emptySequence
    | 16 => .unary .minus .emptySequence
    | 17 => .binary .add .emptySequence .emptySequence
    | _ => .comparison .emptySequence []).ctorIdx

theorem head_shape {t : graph.Term} {e : Expr} (view : View g acc.val word (.term t) (.expr e)) :
    ∃ c rest, (term g lab t).1 = c :: rest ∧ unmark c.val = e.ctorIdx := by
  cases view with
  | @bool b =>
    cases b
    · exact ⟨_,_,rfl,by simp [unmark]; rfl⟩
    · exact ⟨_,_,rfl,by simp [unmark]⟩
  | empty => exact ⟨_,_,rfl,by simp [unmark]⟩
  | _ => exact ⟨_,_,rfl,by simp [unmark]; rfl⟩

/-- What the labels say about one item of the canonical tree. -/
def Labelled (g : graph.Graph) (acc : Slice host.Access) (word : graph.Name → String) (d : Network)
    (root : preflight.Part) (lab : Labels) (P : Prop) : Item → Prop
  | .expr e => ∀ n m f, Reached d root (.Expr n) → Reached d root (.Expr m) →
      View g acc.val word (.node n) (.expr e) → View g acc.val word (.node m) (.expr f) →
      Mirror P (lab 0#usize n = lab 0#usize m) (Agree e f)
  | .rows es => ∀ r r' fs, (∃ b, Reached d root (.Rows r b)) → (∃ b, Reached d root (.Rows r' b)) →
      View g acc.val word (.bundle r) (.rows es) → View g acc.val word (.bundle r') (.rows fs) →
      Mirror P (lab 1#usize r = lab 1#usize r') (List.Forall₂ Agree es fs)
  | _ => True

theorem rows_mirror (table : Table g d) (here : root ∈ d.nodes) (t : Tour d [] [root] xs)
    (faithful : Faithful g acc xs lab) {es : List Expr}
    (h : ∀ e ∈ es, Labelled g acc word d root lab P (.expr e)) :
    Labelled g acc word d root lab P (.rows es) := by
  rintro r r' fs ⟨b,one⟩ ⟨b',two⟩ view view'
  have reach {r : graph.Rows} {b : Bool} {v : alloc.vec.Vec graph.Node}
      (here' : Reached d root (.Rows r b)) (get : g.rows.val[r.val]? = some v) :
      ∀ n ∈ v.val, Reached d root (.Expr n) := fun n mem =>
    edge_reached table here here' (.rows get) (e := rowEdge n) (List.mem_map.mpr ⟨n,mem,rfl⟩)
  cases view with
  | @bundle _ v _ get rows =>
    cases view' with
    | @bundle _ w _ get' rows' =>
      have same : lab 1#usize r = lab 1#usize r' ↔
          List.Forall₂ (fun x y => lab 0#usize x = lab 0#usize y) v.val w.val := by
        rw [faithful 1#usize r r' (.inr (.inl ⟨rfl,b,(t.exact _).mpr one⟩))
          (.inr (.inl ⟨rfl,b',(t.exact _).mpr two⟩)),←map_same]
        simp [description,get,get']
      refine Mirror.of ?_ same Iff.rfl
      refine Mirror.lists (V := fun n e => View g acc.val word (.node n) (.expr e))
        (rows_each rows) (rows_each rows') ?_
      intro x e y f mem mem' mem'' one' two'
      exact h e mem' x y f (reach one get x mem) (reach two get' y mem'') one' two'

theorem links_each {ls : List graph.Link} {ms : List ComparisonLink}
    (view : View g acc.val word (.links ls) (.links ms)) :
    List.Forall₂ (fun l m => CoreView.Compare l.op m.op ∧
      View g acc.val word (.node l.operand) (.expr m.operand)) ls ms := by
  induction ls generalizing ms with
  | nil => cases view; exact .nil
  | cons l ls ih =>
    cases view with
    | links_cons op row rest => exact .cons ⟨op,row⟩ (ih rest)

/-- A label stands for a written expression, wherever the tree has it. -/
theorem labelled (table : Table g d) (here : root ∈ d.nodes) (t : Tour d [] [root] xs)
    (faithful : Faithful g acc xs lab) (names : Words.Identifies g.names) (plain : P → Plain g)
    (x : Item) : Labelled g acc word d root lab P x := by
  induction x using CoreTree.grow with
  | step x ih =>
    cases x with
    | body | level | leaf => trivial
    | rows es => exact rows_mirror table here t faithful (CoreTree.rows_parts ih)
    | expr e =>
      have h := CoreTree.expr_parts ih
      intro n m f one two view view'
      obtain ⟨v,get,sub⟩ := node_view view
      obtain ⟨w,get',sub'⟩ := node_view view'
      have same : lab 0#usize n = lab 0#usize m ↔ term g lab v.term = term g lab w.term := by
        rw [faithful 0#usize n m (.inl ⟨rfl,(t.exact _).mpr one⟩) (.inl ⟨rfl,(t.exact _).mpr two⟩)]
        simp [description,get,get']
      refine Mirror.of ?_ same Iff.rfl
      obtain ⟨nodes,rows,_⟩ := names_reached table here one get
      obtain ⟨nodes',rows',_⟩ := names_reached table here two get'
      have number : ∀ x, v.term = .Number x → Numeral g x := fun x eq =>
        .inl ⟨v,List.mem_of_getElem? get,eq⟩
      have number' : ∀ x, w.term = .Number x → Numeral g x := fun x eq =>
        .inl ⟨w,List.mem_of_getElem? get',eq⟩
      clear same view view' get get' one two
      generalize v.term = s at sub nodes rows number
      generalize w.term = s' at sub' nodes' rows' number'
      by_cases shape : e.ctorIdx = f.ctorIdx
      swap
      · refine ⟨fun eq => (shape ?_).elim,fun _ agree => (shape agree.shape).elim⟩
        obtain ⟨c,_,left,mark⟩ := head_shape (lab := lab) sub
        obtain ⟨c',_,right,mark'⟩ := head_shape (lab := lab) sub'
        rw [eq,right] at left
        rw [←mark,←mark',(List.cons.inj left).1]
      cases sub with
      | @number x i value =>
        cases f with
        | num j =>
          cases sub' with
          | @number y _ value' =>
            refine ⟨fun eq => ?_,fun p agree => ?_⟩
            · simp only [term,Prod.mk.injEq,List.cons.injEq,and_true,true_and] at eq
              subst eq
              rw [Heads.Integer.unique value value']
              exact CoreTree.agree_num.mpr rfl
            · cases CoreTree.agree_num.mp agree
              rw [plain p x y i (number x rfl) (number' y rfl) value value']
        | _ => cases shape
      | @text k worded =>
        cases f with
        | stringLiteral =>
          cases sub' with
          | @text k' worded' =>
            refine Mirror.of (.exact (word_eq names worded' worded).symm) ?_
              (CoreTree.agree_string.trans ?_)
            · simp [term,eq_comm]
            · simp
        | _ => cases shape
      | @bool b =>
        cases f with
        | boolLiteral b' =>
          cases sub' with
          | bool =>
            refine Mirror.exact (Iff.trans ?_ CoreTree.agree_bool.symm)
            cases b <;> cases b' <;> simp [term]
        | _ => cases shape
      | empty =>
        cases f with
        | emptySequence =>
          cases sub' with
          | empty => exact .exact ⟨fun _ => CoreTree.agree_empty.mpr rfl,fun _ => rfl⟩
        | _ => cases shape
      | @read k worded =>
        cases f with
        | resolve =>
          cases sub' with
          | @read k' worded' =>
            refine Mirror.of (.exact (word_eq names worded' worded).symm) ?_
              (CoreTree.agree_resolve.trans ?_)
            · simp [term,eq_comm]
            · simp
        | _ => cases shape
      | @parameter k worded =>
        cases f with
        | param =>
          cases sub' with
          | @parameter k' worded' =>
            refine Mirror.of (.exact (word_eq names worded' worded).symm) ?_
              (CoreTree.agree_param.trans ?_)
            · simp [term,eq_comm]
            · simp
        | _ => cases shape
      | @block i a body =>
        cases f with
        | algorithmExpr =>
          cases sub' with
          | @block j b body' =>
            refine Mirror.of (.exact (block_alike body body')) ?_ CoreTree.same_block
            simp [term]
        | _ => cases shape
      | @capture b es bundle =>
        cases f with
        | capture fs =>
          cases sub' with
          | @capture b' _ bundle' =>
            refine Mirror.of (h (.rows es) (by simp [CoreTree.terms]) b b' fs
              (rows b (by simp [rowsOf])) (rows' b' (by simp [rowsOf])) bundle bundle') ?_
              CoreTree.same_capture
            simp [term]
        | _ => cases shape
      | @list b es bundle =>
        cases f with
        | listLiteral fs =>
          cases sub' with
          | @list b' _ bundle' =>
            refine Mirror.of (h (.rows es) (by simp [CoreTree.terms]) b b' fs
              (rows b (by simp [rowsOf])) (rows' b' (by simp [rowsOf])) bundle bundle') ?_
              CoreTree.same_list
            simp [term]
        | _ => cases shape
      | @call i b c es head bundle =>
        cases f with
        | call c' fs =>
          cases sub' with
          | @call j b' _ _ head' bundle' =>
            refine Mirror.of ((h (.expr c) (by simp [CoreTree.terms]) i j c'
              (nodes i (by simp [nodesOf])) (nodes' j (by simp [nodesOf])) head head').and
              (h (.rows es) (by simp [CoreTree.terms]) b b' fs
                (rows b (by simp [rowsOf])) (rows' b' (by simp [rowsOf])) bundle bundle')) ?_
              CoreTree.same_call
            simp [term]
        | _ => cases shape
      | @project i b c es head bundle =>
        cases f with
        | index c' fs =>
          cases sub' with
          | @project j b' _ _ head' bundle' =>
            refine Mirror.of ((h (.expr c) (by simp [CoreTree.terms]) i j c'
              (nodes i (by simp [nodesOf])) (nodes' j (by simp [nodesOf])) head head').and
              (h (.rows es) (by simp [CoreTree.terms]) b b' fs
                (rows b (by simp [rowsOf])) (rows' b' (by simp [rowsOf])) bundle bundle')) ?_
              CoreTree.same_index
            simp [term]
        | _ => cases shape
      | @spread i s c row =>
        cases f with
        | sequenceSpread c' =>
          cases sub' with
          | @spread j s' _ row' =>
            refine Mirror.of (h (.expr c) (by simp [CoreTree.terms]) i j c'
              (nodes i (by simp [nodesOf])) (nodes' j (by simp [nodesOf])) row row') ?_
              CoreTree.same_spread
            simp [term]
        | _ => cases shape
      | @unary k i o c sign row =>
        cases f with
        | unary _ c' =>
          cases sub' with
          | @unary k' j _ _ sign' row' =>
            refine Mirror.of ((Mirror.exact (unary_sign sign sign')).and
              (h (.expr c) (by simp [CoreTree.terms]) i j c'
                (nodes i (by simp [nodesOf])) (nodes' j (by simp [nodesOf])) row row')) ?_
              CoreTree.same_unary
            simp [term]
        | _ => cases shape
      | @binary k i i₂ o a b sign left right =>
        cases f with
        | binary _ a' b' =>
          cases sub' with
          | @binary k' j j₂ _ _ _ sign' left' right' =>
            refine Mirror.of ((Mirror.exact (binary_sign sign sign')).and
              ((h (.expr a) (by simp [CoreTree.terms]) i j a'
                (nodes i (by simp [nodesOf])) (nodes' j (by simp [nodesOf])) left left').and
              (h (.expr b) (by simp [CoreTree.terms]) i₂ j₂ b'
                (nodes i₂ (by simp [nodesOf])) (nodes' j₂ (by simp [nodesOf])) right right'))) ?_
              CoreTree.same_binary
            simp [term]
        | _ => cases shape
      | @dot i k s b i₂ c alt args worded head other supply =>
        cases f with
        | dotMember c' _ alt' args' =>
          cases sub' with
          | @dot j k' s' b' j₂ _ _ _ worded' head' other' supply' =>
            have last : Mirror P (b.toList.map (lab 1#usize) = b'.toList.map (lab 1#usize))
                (Option.Rel (List.Forall₂ Agree) args args') := by
              cases supply with
              | absent =>
                cases supply' with
                | absent => exact .exact ⟨fun _ => .none,fun _ => rfl⟩
                | present => exact ⟨fun eq => by simp at eq,fun _ rel => by cases rel⟩
              | @present r es bundle =>
                cases supply' with
                | absent => exact ⟨fun eq => by simp at eq,fun _ rel => by cases rel⟩
                | @present r' fs bundle' =>
                  refine Mirror.of (h (.rows es) (by simp [CoreTree.terms]) r r' fs
                    (rows r (by simp [rowsOf])) (rows' r' (by simp [rowsOf])) bundle bundle') ?_ ?_
                  · simp
                  · exact ⟨fun rel => by cases rel; assumption,.some⟩
            refine Mirror.of ((Mirror.exact (word_eq names worded worded').symm).and
              ((h (.expr c) (by simp [CoreTree.terms]) i j c'
                (nodes i (by simp [nodesOf])) (nodes' j (by simp [nodesOf])) head head').and
              ((h (.expr alt) (by simp [CoreTree.terms]) i₂ j₂ alt'
                (nodes i₂ (by simp [nodesOf])) (nodes' j₂ (by simp [nodesOf])) other other').and
              last))) ?_ CoreTree.same_dot
            simp only [term,Prod.mk.injEq,and_true,List.cons_append,List.nil_append,
              List.cons.injEq,true_and]
            exact ⟨fun ⟨x,y,z,w⟩ => ⟨y,x,z,w⟩,fun ⟨y,x,z,w⟩ => ⟨x,y,z,w⟩⟩
        | _ => cases shape
      | @comparison i c a ls head chain =>
        cases f with
        | comparison a' ms =>
          cases sub' with
          | @comparison j c' _ _ head' chain' =>
            cases chain with
            | @chain _ v ls get links =>
              cases chain' with
              | @chain _ w _ get' links' =>
                have last : Mirror P (v.val.flatMap (Written.Keys.step lab) =
                    w.val.flatMap (Written.Keys.step lab)) (List.Forall₂ Linking ls ms) := by
                  refine Mirror.of ?_ Written.Keys.steps_same Iff.rfl
                  refine Mirror.lists (links_each links) (links_each links') ?_
                  rintro x e y f mem mem' mem'' ⟨op,row⟩ ⟨op',row'⟩
                  refine Mirror.of ((Mirror.exact (compare_sign op op')).and
                    (h (.expr e.operand) (by
                        simp only [CoreTree.terms,List.mem_cons,List.mem_map]
                        exact .inr ⟨e,mem',rfl⟩) x.operand y.operand f.operand
                      (nodes _ (by
                        simp only [nodesOf,get,Option.toList_some,List.flatMap_cons,
                          List.flatMap_nil,List.append_nil,List.mem_cons,List.mem_map]
                        exact .inr ⟨x,mem,rfl⟩))
                      (nodes' _ (by
                        simp only [nodesOf,get',Option.toList_some,List.flatMap_cons,
                          List.flatMap_nil,List.append_nil,List.mem_cons,List.mem_map]
                        exact .inr ⟨y,mem'',rfl⟩)) row row')) ?_ Iff.rfl
                  simp [Written.Keys.step]
                refine Mirror.of ((h (.expr a) (by simp [CoreTree.terms]) i j a'
                  (nodes i (by simp [nodesOf])) (nodes' j (by simp [nodesOf])) head head').and
                  last) ?_ CoreTree.same_comparison
                simp [term,get,get']
        | _ => cases shape

end RustM4.HostTree
