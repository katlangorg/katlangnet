import Proofs.M4.TreeArguments
import Proofs.M4.TreeChase
import Proofs.M4.CoreRules

/-! The rules of one stored algorithm are the rules of the canonical one.
The cycle rule is stated for any fuel that decides the alias chase. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open HostRules (Path Breaks Clause Read uneven grouped ordinary refuse)
open KatLang (Algorithm Expr ParameterPattern CondBranch AdmissionViolation)

variable {g : graph.Graph} {acc : List host.Access} {word : graph.Name → String}
  {keep : graph.Instance → Bool} {l : Admit.Labels}

/-- A rule of the graph and the canonical outcome. -/
def Agrees (g : graph.Graph) (l : Admit.Labels) (out : Option admission.Verdict)
    (x : CoreTree.Core) : Prop :=
  match out with
  | none => x = .ok ()
  | some v => ∃ r w, v = .Refused r ∧ Admit.means l g r.violation = some w ∧ x = .error w

theorem agrees_refuse {v : admission.Violation} {s : Option graph.Site} {w : AdmissionViolation}
    (h : Admit.means l g v = some w) : Agrees g l (some (refuse v s)) (.error w) :=
  ⟨_,w,rfl,h,rfl⟩

theorem ordinary_agrees {ps : List graph.Pattern} {qs : List ParameterPattern}
    {xs : List HeadRules.Item} (params : Parameters g word ps qs)
    (u : HeadRules.Unfold g true ps xs) (names : Words.Identifies g.names) {rows : Nat}
    {es : List Expr} (size : rows = es.length) (w : Bool) (n : Nat) (c : List Algorithm)
    (t : KatLang.Ident) (p : Option KatLang.ScopeCtx) (op : List Expr) (pr : List KatLang.PropDef)
    (id : Option KatLang.PropertyIdentity) :
    Agrees g l (ordinary w ps xs rows) (CoreTree.rules n c t (.mk p qs op pr es id)) := by
  have r := reading params u
  have one := r.lone
  have two := crowded_eq params r
  have three := clash_eq r names
  have four := misplaced_eq params u names
  have five : (!ps.isEmpty && rows == 0) = (!qs.isEmpty && es.isEmpty) := by
    subst size
    cases params <;> cases es <;> rfl
  unfold ordinary CoreTree.rules
  simp only [r.literal,one,two,three,four,five,Bool.false_eq_true,ite_false,
    Algorithm.hasSingletonSequencePattern,Algorithm.hasMultipleCollectingCaptures]
  cases a : ParameterPattern.anyHasSingletonSequenceGroup qs with
  | true => exact agrees_refuse rfl
  | false =>
    cases b : ParameterPattern.hasMultipleCollectingCapturesAtAnyLevel qs with
    | true => exact agrees_refuse rfl
    | false =>
      rw [ParameterPattern.signatureViolation?,a,b]
      cases ParameterPattern.hasRepeatedCaptureNameIncludingCollecting qs with
      | true => exact agrees_refuse rfl
      | false =>
        cases (ParameterPattern.metaViolation? qs).isSome with
        | true => exact agrees_refuse rfl
        | false =>
          cases (!qs.isEmpty && es.isEmpty) with
          | true => exact agrees_refuse rfl
          | false => rfl

/-- A stored clause and a canonical branch. -/
structure Branched (c : Clause) (b : CondBranch) : Prop where
  head : Matches c.items c.forest b.pattern
  arity : c.arity.val = c.items.length
  rows : c.rows.val = Algorithm.topLevelOutputArity b.body

theorem bundle_length {b : graph.Rows} {xs : alloc.vec.Vec graph.Node} {es : List Expr}
    (v : View g acc word (.bundle b) (.rows es)) (get : g.rows.val[b.val]? = some xs) :
    xs.val.length = es.length := by
  cases v with
  | bundle get' rows =>
    rw [get] at get'
    cases get'
    clear get
    generalize xs.val = ns at rows
    induction ns generalizing es with
    | nil => cases rows; rfl
    | cons _ _ ih =>
      cases rows with
      | cons _ rest => rw [List.length_cons,List.length_cons,ih rest]

/-- A stored algorithm that is no alias has no alias target. -/
theorem untargeted {i : graph.Instance} {a : graph.Algorithm}
    (stored : g.bodies.val[i.val]? = some a) (other : ∀ t r b, a.kind ≠ .Alias t r b) :
    HostRules.target g i = none := by
  rw [HostRules.target,HostRules.body,stored,Option.bind_some]
  split
  · next eq => exact (other _ _ _ eq).elim
  · rfl

theorem output_arity {i : graph.Instance} {a : Algorithm} {k : Usize}
    (v : View g acc word (.body i) (.body a)) (r : HostRules.Rows g i k) :
    k.val = Algorithm.topLevelOutputArity a := by
  have void {b : graph.Rows} {xs : alloc.vec.Vec graph.Node} (none' : Void g b)
      (get : g.rows.val[b.val]? = some xs) : xs.val.length = 0 := by
    obtain ⟨xs',get',empty⟩ := none'
    rw [get] at get'
    cases get'
    rw [empty]
    rfl
  have whole := shown_body v
  rcases alias_view v with ⟨none',_⟩|⟨t,_,_,_,_,_,_,tar,rfl,_⟩
  · cases r with
    | «alias» some' => exact (some' none').elim
    | written stored _ get size =>
      cases v with
      | ordinary w _ _ _ _ _ out _ =>
        rw [HostRules.body,w.stored] at stored
        cases stored
        exact size.trans (bundle_length out get)
      | family w _ _ none'' _ _ _ =>
        rw [HostRules.body,w.stored] at stored
        cases stored
        exact size.trans (void none'' get)
      | «alias» w kind =>
        rw [HostRules.target,HostRules.body,w.stored,Option.bind_some,kind] at none'
        cases none'
      | native w _ _ _ _ none'' _ _ =>
        rw [HostRules.body,w.stored] at stored
        cases stored
        exact size.trans (void none'' get)
  · cases r with
    | «alias» _ one => exact one
    | written _ none' => rw [none'] at tar; cases tar

theorem branches_agree {arms : List graph.Arm} {bs : List CondBranch} {cs : List Clause}
    (names : Words.Identifies g.names) (v : View g acc word (.arms arms) (.arms bs))
    (r : List.Forall₂ (Read g) arms cs) : List.Forall₂ Branched cs bs := by
  induction r generalizing bs with
  | nil => cases v; exact .nil
  | cons first _ ih =>
    cases v with
    | arms_cons get args body rest =>
      refine .cons ?_ (ih rest)
      obtain ⟨⟨xs,get',eq⟩,forest,arity,rows⟩ := first
      rw [get] at get'
      cases get'
      rw [←eq] at forest
      exact ⟨by rw [←eq]; exact matching args forest names,arity,output_arity body rows⟩

theorem any_agrees {cs : List Clause} {bs : List CondBranch} (all : List.Forall₂ Branched cs bs)
    {f : Clause → Bool} {h : CondBranch → Bool} (each : ∀ c b, Branched c b → f c = h b) :
    cs.any f = bs.any h := by
  induction all with
  | nil => rfl
  | cons first _ ih => rw [List.any_cons,List.any_cons,each _ _ first,ih]

/-- The first branch whose count differs from the first branch's. -/
def odd (f : CondBranch → Nat) : List CondBranch → Option (Nat × Nat)
  | [] => none
  | b::bs => (bs.find? fun d => f d != f b).map fun d => (f b,f d)

theorem uneven_agrees {cs : List Clause} {bs : List CondBranch} (all : List.Forall₂ Branched cs bs)
    {f : Clause → Usize} {h : CondBranch → Nat} (each : ∀ c b, Branched c b → (f c).val = h b) :
    (uneven f cs).map (fun x => (x.1.val,x.2.val)) = odd h bs := by
  cases all with
  | nil => rfl
  | @cons c b cs bs first rest =>
    rw [uneven,odd,Option.map_map]
    have here := each c b first
    clear first
    induction rest with
    | nil => rfl
    | @cons d e _ _ next _ ih =>
      have there := each d e next
      rw [List.find?_cons,List.find?_cons]
      by_cases same : f d = f c
      · have : h e = h b := by rw [←there,←here,same]
        simpa [same,this] using ih
      · have : h e ≠ h b := by
          rw [←there,←here]
          exact fun eq => same (RustM2.eqval.mpr eq)
        simp only [decide_eq_true same,bne_iff_ne.mpr this,Option.map_some,Function.comp_apply,
          here,there]

theorem arities_eq (p : Option KatLang.ScopeCtx) (op : List Expr) (bs : List CondBranch)
    (id : Option KatLang.PropertyIdentity) :
    Algorithm.validateBranchArities (.conditional p op bs id) =
        odd (fun b => b.pattern.topLevelArity) bs ∧
      Algorithm.validateBranchOutputArities (.conditional p op bs id) =
        odd (fun b => Algorithm.topLevelOutputArity b.body) bs := by
  have key {f : CondBranch → Nat} (b : CondBranch) (bs : List CondBranch) :
      (if bs.any (fun d => f d != f b) then
        (match bs.find? (fun d => f d != f b) with
          | some d => some (f b,f d)
          | none => none)
        else none) = (bs.find? fun d => f d != f b).map fun d => (f b,f d) := by
    cases hit : bs.find? (fun d => f d != f b) with
    | none =>
      split <;> rfl
    | some d =>
      have : bs.any (fun d => f d != f b) = true :=
        List.any_eq_true.mpr ⟨d,List.mem_of_find?_eq_some hit,
          List.find?_some (p := fun d => f d != f b) hit⟩
      rw [this]
      rfl
  constructor
  · cases bs with
    | nil => rfl
    | cons b bs => exact key b bs
  · cases bs with
    | nil => rfl
    | cons b bs => exact key b bs

theorem family_agrees {cs : List Clause} {bs : List CondBranch} (all : List.Forall₂ Branched cs bs)
    {title : Option graph.Name} {t : KatLang.Ident} (named : Admit.label l title = t) (n : Nat)
    (c : List Algorithm) (p : Option KatLang.ScopeCtx) (op : List Expr)
    (id : Option KatLang.PropertyIdentity) :
    Agrees g l (grouped title cs) (CoreTree.rules n c t (.conditional p op bs id)) := by
  have zero : cs.any (fun c => c.forest.any fun x => HeadRules.packed x.pattern) = false := by
    rw [any_agrees all (h := fun _ => false) fun c b h => h.head.packed]
    simp
  have one : (cs.findSome? fun c => c.forest.find? HeadRules.lone).isSome =
      bs.any fun b => b.pattern.headHasSingletonSequenceGroup := by
    rw [some_any]
    exact any_agrees all fun c b h => by rw [find_any,h.head.lone]
  have two : cs.any (fun c => (HeadRules.crowded c.items c.forest).isSome) =
      bs.any fun b => b.pattern.hasMultipleCollectingLevel :=
    any_agrees all fun c b h => h.head.crowded
  have three : cs.any (fun c => c.forest.any fun x => x.outer && HeadRules.gathers x.pattern) =
      bs.any fun b => b.pattern.headHasDirectCollector :=
    any_agrees all fun c b h => h.head.direct
  have four : cs.any (fun c =>
      (HeadRules.clash HeadRules.collects [] (HeadRules.captures c.forest)).isSome) =
      bs.any fun b => b.pattern.hasRepeatedNameIncludingCollecting :=
    any_agrees all fun c b h => h.head.clash
  have five : cs.any (fun c => c.forest.any fun x =>
      (HeadRules.capture x.pattern).any fun b => HeadRules.refers b.mode) = false := by
    rw [any_agrees all (h := fun _ => false) fun c b h => h.head.refers]
    simp
  have six := uneven_agrees all (f := (·.arity)) (h := fun b => b.pattern.topLevelArity)
    fun c b h => h.arity.trans h.head.arity
  have seven := uneven_agrees all (f := (·.rows))
    (h := fun b => Algorithm.topLevelOutputArity b.body) fun c b h => h.rows
  obtain ⟨arity,output⟩ := arities_eq p op bs id
  unfold grouped CoreTree.rules
  simp only [zero,two,three,four,five,Bool.false_eq_true,ite_false,
    Algorithm.hasSingletonSequencePattern,Algorithm.hasMultipleCollectingCaptures,
    Algorithm.hasFamilyDirectCollector,Algorithm.hasFamilyRepeatedNameIncludingCollecting,
    KatLang.validateConditionalBranchArities,arity,output,←one,←six,←seven]
  cases cs.findSome? fun c => c.forest.find? HeadRules.lone with
  | some x => exact agrees_refuse rfl
  | none =>
    cases bs.any fun b => b.pattern.hasMultipleCollectingLevel with
    | true => exact agrees_refuse rfl
    | false =>
      cases bs.any fun b => b.pattern.headHasDirectCollector with
      | true => exact agrees_refuse rfl
      | false =>
        cases bs.any fun b => b.pattern.hasRepeatedNameIncludingCollecting with
        | true => exact agrees_refuse rfl
        | false =>
          cases uneven (fun c : Clause => c.arity) cs with
          | some x => exact agrees_refuse (by rw [Admit.means,named])
          | none =>
            cases uneven (fun c : Clause => c.rows) cs with
            | some x => exact agrees_refuse (by rw [Admit.means,named])
            | none => rfl

/-- A row has the shape of an alias target in both forms. -/
theorem shaped_eq {t : graph.Term} {e : Expr} (v : View g acc word (.term t) (.expr e)) :
    HostRules.shaped t = (e.isStaticAliasPath || e.isRuntimeAliasRow) := by
  cases v with
  | dot _ _ _ supply => cases supply <;> simp [HostRules.shaped,Expr.isRuntimeAliasRow,
      Expr.isStaticAliasPath,Expr.staticAliasPath?]
  | _ => rfl

theorem alias_rules (n : Nat) (c : List Algorithm) (t : KatLang.Ident) (s : Option KatLang.ScopeCtx)
    (os : List Expr) (ds : List KatLang.PropDef) (e : Expr) (id : Option KatLang.PropertyIdentity)
    (r : Bool) : CoreTree.rules n c t (.alias s os ds e id r) =
      if (e.isStaticAliasPath || e.isRuntimeAliasRow) = false then
        .error (.aliasTargetNotStaticPath (KatLang.openExprName e))
      else if KatLang.staticAliasCycle n c (.alias s os ds e id r) = true then .error .aliasCycle
      else .ok () := by
  unfold CoreTree.rules
  simp only [Algorithm.hasSingletonSequencePattern,Algorithm.hasMultipleCollectingCaptures,
    Bool.false_eq_true,ite_false]
  cases e.isStaticAliasPath || e.isRuntimeAliasRow <;>
    cases KatLang.staticAliasCycle n c (.alias s os ds e id r) <;> rfl

theorem own_rules (names : Words.Identifies g.names) (renders : Renders g acc l)
    {i : graph.Instance} {a : Algorithm} (v : View g acc l.word (.body i) (.body a)) {p : Path}
    {title : Option graph.Name} {t : KatLang.Ident} (named : Admit.label l title = t) {n : Nat}
    {c : List Algorithm}
    (round : ∀ out, HostRules.Chain g keep [] none (some ⟨i,HostRules.outside g i p⟩) out →
      (out.isSome = true ↔ KatLang.staticAliasCycle n c a = true)) {out : Option admission.Verdict}
    (h : Breaks g keep i p title out) : Agrees g l out (CoreTree.rules n c t a) := by
  cases v with
  | ordinary whole kind get params _ _ rows _ =>
    have plain : HostRules.target g i = none := untargeted whole.stored fun _ _ _ eq => by
      rw [eq] at kind
      cases kind
    cases h with
    | ordinary stored _ get' unfold' size =>
      rw [HostRules.body,whole.stored] at stored
      cases stored
      rw [get] at get'
      cases get'
      exact ordinary_agrees params unfold' names (bundle_length rows size) _ n c t _ _ _ _
    | family stored kind' | native stored kind' =>
      rw [HostRules.body,whole.stored] at stored
      cases stored
      rw [kind'] at kind
      cases kind
    | shape tar | chain tar => rw [plain] at tar; cases tar
  | family whole kind _ _ _ arms _ =>
    have plain : HostRules.target g i = none := untargeted whole.stored fun _ _ _ eq => by
      rw [eq] at kind
      cases kind
    cases h with
    | ordinary stored kind' | native stored kind' =>
      rw [HostRules.body,whole.stored] at stored
      cases stored
      rw [kind] at kind'
      cases kind'
    | family stored _ reads =>
      rw [HostRules.body,whole.stored] at stored
      cases stored
      exact family_agrees (branches_agree names arms reads) named n c _ _ _
    | shape tar | chain tar => rw [plain] at tar; cases tar
  | @«alias» _ _ u r _ os ds e s whole kind _ _ row _ =>
    have at' : HostRules.target g i = some u := by
      rw [HostRules.target,HostRules.body,whole.stored,Option.bind_some,kind]
    have print := renders.full _ _ row
    cases row with
    | node get term =>
      have same := shaped_eq term
      cases h with
      | ordinary stored kind' | family stored kind' | native stored kind' =>
        rw [HostRules.body,whole.stored] at stored
        cases stored
        rw [kind] at kind'
        cases kind'
      | shape tar get' bad =>
        rw [at'] at tar
        cases tar
        rw [get] at get'
        cases get'
        rw [same] at bad
        rw [alias_rules,ite_eq_left bad]
        exact agrees_refuse (by rw [Admit.means,print])
      | @chain _ _ out tar get' good chain =>
        rw [at'] at tar
        cases tar
        rw [get] at get'
        cases get'
        rw [same] at good
        have both := round _ chain
        rw [alias_rules,ite_eq_right (by rw [good]; decide)]
        cases out with
        | none =>
          rw [ite_eq_right fun yes => by cases both.mpr yes]
          rfl
        | some t =>
          rw [ite_eq_left (both.mp rfl)]
          exact agrees_refuse rfl
  | native whole kind =>
    have plain : HostRules.target g i = none := untargeted whole.stored fun _ _ _ eq => by
      rw [eq] at kind
      cases kind
    cases h with
    | ordinary stored kind' | family stored kind' =>
      rw [HostRules.body,whole.stored] at stored
      cases stored
      rw [kind] at kind'
      cases kind'
    | native => rfl
    | shape tar | chain tar => rw [plain] at tar; cases tar

end RustM4.HostTree
