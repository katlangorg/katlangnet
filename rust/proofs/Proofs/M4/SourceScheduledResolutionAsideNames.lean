import Proofs.M4.SourceScheduledResolutionAsideTree
import Proofs.M4.UseSpelling

/-! Grace wraps an allocated reference. The name after a dot and its
Grace are set aside when they are read, not when the dot is stored. -/

namespace RustM4.Configured.SourceScheduledResolution.Aside

open RustM4 RustM4.ParserRoom Aeneas.Std katlang_kernel RustM3 parser RustM2 Access.Root
open expression
variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

variable {F : Nat → Prop}
abbrev Check (F : Nat → Prop) := Returns (Valid F)

theorem done (ok : Valid F p) : Check F (.ok p) := by
  intro _ get
  cases Result.ok_injective get
  exact ok

theorem impossible (e) : Check F (.fail e) := by intro _ get; simp at get

theorem discard {α : Type} {m : Result α} {k : α → Result Parser}
    (tail : ∀ u, Check F (k u)) : Check F (Aeneas.Std.bind m k) := by
  intro t get
  obtain ⟨u,_,call⟩ := returned get
  exact tail u t call

theorem sequence {m : Result Parser} {k : Parser → Result Parser}
    (first : Check F m) (tail : ∀ u, Valid F u → Check F (k u)) :
    Check F (Aeneas.Std.bind m k) := by
  intro t get
  obtain ⟨u,run,call⟩ := returned get
  exact tail u (first _ run) _ call

theorem schedule {e} (ok : Valid F p) (safe : Saved F p.tree (.Expr e)) :
    Check F (Parser.expression p e) := fun _ get => expr ok safe get

theorem yield_node {f span k} (ok : Valid F p) (valid : Children F p.tree f) :
    Check F (expression.Parser.yield_node p f span k) := by
  intro q get
  rw [expression.Parser.yield_node] at get
  obtain ⟨⟨_,_⟩,call,get⟩ := returned get
  cases Result.ok_injective get
  exact ok.store (emitted call (fun _ => valid))

theorem chained {f left child op} (ok : Valid F p) (valid : Children F p.tree f) :
    Check F (expression.Parser.chained p f left child op) := by
  intro q get
  rw [expression.Parser.chained] at get
  obtain ⟨_,_,get⟩ := returned get
  split at get
  · obtain ⟨_,_,get⟩ := returned get
    cases Result.ok_injective get
    exact ok
  obtain ⟨_,_,get⟩ := returned get
  exact yield_node ok valid _ get

theorem level {k : Bool × Parser → Result Parser} (ok : Valid F p)
    (tail : ∀ b u, Valid F u → Check F (k (b,u))) :
    Check F (Aeneas.Std.bind (expression.Parser.level p) k) := by
  intro t get
  obtain ⟨⟨b,u⟩,call,get⟩ := returned get
  refine tail b u ?_ t get
  rw [expression.Parser.level] at call
  obtain ⟨⟨flag,_⟩,_,call⟩ := returned call
  cases flag
  · cases Result.ok_injective call
    exact ok
  obtain ⟨_,step,call⟩ := returned call
  cases Result.ok_injective call
  exact ok.push step trivial

scoped macro "operand_step" : tactic => `(tactic|
  first
  | (apply Aside.done; assumption)
  | apply Aside.impossible
  | (apply Aside.schedule <;> first | assumption | exact True.intro)
  | (apply Aside.yield_node <;> first | assumption | exact True.intro)
  | (apply Aside.level <;> [assumption; intro _ _ _])
  | (apply Aside.sequence <;>
      [(apply Aside.schedule <;> first | assumption | exact True.intro); intro _ _])
  | (apply Aside.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

theorem prefix_not (ok : Valid F p) : Check F (expression.Parser.prefix_not p) := by
  unfold expression.Parser.prefix_not
  repeat' operand_step

theorem begin_expression {min} (ok : Valid F p) :
    Check F (expression.Parser.begin_expression p min) := by
  unfold expression.Parser.begin_expression
  repeat' first | (apply prefix_not; assumption) | operand_step

theorem tildes {first x} (run : grammar.Parser.tildes p first = .ok (x,q)) (ok : Valid F p) :
    Valid F q := by
  obtain ⟨tree,stack,result⟩ := Uses.Expr.tildes run
  rwa [Valid,tree,stack,result]

theorem reject_grace (ok : Valid F p) : Check F (grammar.Parser.reject_grace p) := by
  intro q get
  rw [grammar.Parser.reject_grace] at get
  obtain ⟨⟨_,_⟩,_,get⟩ := returned get
  obtain ⟨⟨_,_⟩,run,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  obtain ⟨_,_,get⟩ := returned get
  cases Result.ok_injective get
  have same := tildes run ok
  exact same

theorem reference {token grace span attached}
    (call : grammar.Parser.reference p token grace span attached = .ok (n,q))
    (ok : Valid F p) : Valid F q ∧ Inside F q.tree n := by
  rw [grammar.Parser.reference] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  obtain ⟨one,inner⟩ := emitted (F := F) make (fun _ => trivial)
  cases attached
  case' false => obtain ⟨_,_,call⟩ := returned call
  case' true =>
    simp only [↓reduceIte] at call
    split at call
    case' isFalse => split at call
  all_goals
    first
    | (cases Result.ok_injective call
       exact ⟨ok.move one,inner ok.tree⟩)
    | (obtain ⟨⟨_,_⟩,wrap,call⟩ := returned call
       cases Result.ok_injective call
       obtain ⟨two,result⟩ := emitted (F := F) wrap (fun _ => inner ok.tree)
       exact ⟨ok.move (one.trans two),result (one.safe ok.tree)⟩)

theorem placeholder {span} (ok : Valid F p) : Check F (expression.Parser.placeholder p span) := by
  unfold expression.Parser.placeholder
  exact yield_node ok (by trivial)

theorem identifier (start : Valid F p) : Check F (grammar.Parser.name p) := by
  intro q run
  rw [grammar.Parser.name] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨prefixBit,_,run⟩ := returned run
  cases prefixBit
  case' false =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    have prior := start
  case' true =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,marks,run⟩ := returned run
    have prior := tildes marks start
    obtain ⟨_,_,run⟩ := returned run
    split at run
    case' isTrue =>
      obtain ⟨_,_,run⟩ := returned run
      split at run
      case' isTrue =>
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    case isTrue.isFalse | isFalse =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact placeholder (by exact prior) _ run
  all_goals
    obtain ⟨⟨_,u⟩,marks,run⟩ := returned run
    obtain ⟨v,adjust,run⟩ := returned run
    have mid := tildes marks prior
    have ready : Valid F v := by
      split at adjust
      · cases Result.ok_injective adjust;exact mid
      obtain ⟨_,_,adjust⟩ := returned adjust
      cases Result.ok_injective adjust
      exact mid
    obtain ⟨_,_,run⟩ := returned run
    try split at run
    all_goals
      obtain ⟨⟨_,_⟩,read,run⟩ := returned run
      cases Result.ok_injective run
      obtain ⟨ok,inside⟩ := reference read ready
      exact ok.store ⟨.refl _,fun _ => inside⟩

/-- The addresses in `F`, and everything stored after the first `k` expressions. -/
def Beyond (F : Nat → Prop) (a b : raw.Tree) (k : Nat) : Prop :=
  F k ∨ a.nodes.val.length ≤ k ∧ k < b.nodes.val.length

theorem Inside.beyond (h : Inside F a n) (le : a.nodes.val <+: b.nodes.val) :
    Inside (Beyond F a b) b n :=
  ⟨(h.later le).1,fun other => other.elim h.2 fun ⟨far,_⟩ => absurd h.1 (by omega)⟩

theorem Children.beyond {f} (h : Children F a f) (le : a.nodes.val <+: b.nodes.val) :
    Children (Beyond F a b) b f := by
  cases f <;> simp only [Children] at h ⊢ <;>
    first | exact h.beyond le | exact ⟨h.1.beyond le,h.2.beyond le⟩ | exact ⟨h.1.beyond le,.inl h.2⟩

/-- The expressions that a step appends can all be set aside at once. -/
theorem Safe.beyond (h : Safe F a) (le : a.nodes.val <+: b.nodes.val)
    (rows : b.bundles = a.bundles) (links : b.links = a.links)
    (new : ∀ k, a.nodes.val.length ≤ k → k < b.nodes.val.length → Spare (Beyond F a b) b k) :
    Safe (Beyond F a b) b := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i e hit out
    have low : i < a.nodes.val.length := by
      by_contra far
      exact out (.inr ⟨by omega,(List.getElem?_eq_some_iff.mp hit).choose⟩)
    have old := kept le (List.getElem?_eq_getElem low)
    cases Option.some.inj (old.symm.trans hit)
    exact (h.nodes i _ (List.getElem?_eq_getElem low) (out ∘ .inl)).beyond le
  · rw [rows]
    exact fun _ m _ held => (h.rows _ m _ held).beyond le
  · rw [links]
    exact fun _ m _ held => (h.links _ m _ held).beyond le
  rintro k (old | ⟨far,near⟩)
  · obtain ⟨e,hit,shape⟩ := h.apart k old
    refine ⟨e,kept le hit,shape.imp id ?_⟩
    exact fun ⟨j,side,w,i,form,also,low,last⟩ => ⟨j,side,w,i,form,.inl also,kept le low,last⟩
  exact new k far near

theorem SupplyOk.beyond {how} (h : SupplyOk F a how) (le : a.nodes.val <+: b.nodes.val) :
    SupplyOk (Beyond F a b) b how := by
  cases how with
  | Call => exact Inside.beyond h le
  | Member | SpreadReceiver => exact ⟨h.1.beyond le,.inl h.2⟩

theorem Saved.beyond (h : Saved F a x) (le : a.nodes.val <+: b.nodes.val) :
    Saved (Beyond F a b) b x := by
  cases x with
  | Expr e =>
    cases e with
    | Body how =>
      cases how <;> first | exact trivial | exact SupplyOk.beyond h le
    | Brackets => exact fun _ mem => Inside.beyond (h _ mem) le
    | _ => first | exact trivial | exact Inside.beyond h le
  | _ => exact trivial

theorem State.beyond {o : Option raw.Node} (h : State F a s o) (le : a.nodes.val <+: b.nodes.val)
    (safe : Safe (Beyond F a b) b) : State (Beyond F a b) b s o := by
  obtain ⟨xs,stack,all⟩ := h.frames
  exact ⟨safe,fun _ m => (h.result _ m).beyond le,xs,stack,fun _ m => (all _ m).beyond le⟩

/-- A name that is read after a dot is set aside, with the Grace around it. -/
theorem fallback {token grace span attached}
    (call : grammar.Parser.reference p token grace span attached = .ok (n,q))
    (ok : Valid F p) : p.tree.nodes.val <+: q.tree.nodes.val ∧
      Valid (Beyond F p.tree q.tree) q ∧ Beyond F p.tree q.tree n.val := by
  rw [grammar.Parser.reference] at call
  obtain ⟨⟨r,t⟩,make,call⟩ := returned call
  obtain ⟨place,nodes,rows,links⟩ := appended make
  have first : t.nodes.val[r.val]? =
      some ⟨.Resolve token.span,some token.span,some token.span,0#usize⟩ := by
    rw [nodes,place]
    exact List.getElem?_concat_length
  have one : p.tree.nodes.val <+: t.nodes.val := ⟨_,nodes.symm⟩
  have len : t.nodes.val.length = p.tree.nodes.val.length + 1 := by simp [nodes]
  have single : p.tree.nodes.val <+: t.nodes.val ∧
      Valid (Beyond F p.tree t) {p with tree := t} ∧ Beyond F p.tree t r.val := by
    refine ⟨one,ok.beyond one (ok.tree.beyond one rows links fun k far near => ?_),
      .inr ⟨by omega,by omega⟩⟩
    have : k = r.val := by omega
    exact this ▸ ⟨_,first,.inl ⟨_,rfl⟩⟩
  cases attached
  case' false => obtain ⟨_,_,call⟩ := returned call
  case' true =>
    simp only [↓reduceIte] at call
    split at call
    case' isFalse => split at call
  all_goals
    first
    | (cases Result.ok_injective call
       exact single)
    | (obtain ⟨⟨g,u⟩,wrap,call⟩ := returned call
       cases Result.ok_injective call
       obtain ⟨spot,more,rows',links'⟩ := appended wrap
       have two : t.nodes.val <+: u.nodes.val := ⟨_,more.symm⟩
       have len' : u.nodes.val.length = t.nodes.val.length + 1 := by simp [more]
       have second : u.nodes.val[n.val]? =
           some ⟨.Grace r grace,some span,some span,0#usize⟩ := by
         rw [more,spot]
         exact List.getElem?_concat_length
       show p.tree.nodes.val <+: u.nodes.val ∧
         Valid (Beyond F p.tree u) {p with tree := u} ∧ Beyond F p.tree u n.val
       refine ⟨one.trans two,ok.beyond (one.trans two)
         (ok.tree.beyond (one.trans two) (rows'.trans rows) (links'.trans links)
           fun k far near => ?_),.inr ⟨by omega,by omega⟩⟩
       by_cases low : k = r.val
       · exact low ▸ ⟨_,kept two first,.inl ⟨_,rfl⟩⟩
       have : k = n.val := by omega
       exact this ▸ ⟨_,second,.inr ⟨r,grace,_,_,rfl,.inr ⟨by omega,by omega⟩,kept two first,rfl⟩⟩)

theorem junk {t issue} (ok : Valid F p) :
    Check F (grammar.Parser.junk p t issue) := by
  unfold grammar.Parser.junk
  repeat' first | (apply placeholder;assumption) | operand_step

theorem unexpected {t} (ok : Valid F p) :
    Check F (grammar.Parser.unexpected p t) := by
  unfold grammar.Parser.unexpected
  repeat' first | (apply placeholder;assumption) | operand_step

theorem initial_star {t} (ok : Valid F p) :
    Check F (grammar.Parser.initial_star p t) := by
  unfold grammar.Parser.initial_star
  repeat' first | (apply placeholder;assumption) | operand_step

set_option maxHeartbeats 960000 in
theorem recover_operand {b} (run : grammar.Parser.recover_operand p = .ok (b,q))
    (ok : Valid F p) : Valid F q := by
  rw [grammar.Parser.recover_operand] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨ending,_,run⟩ := returned run
  obtain ⟨begins,_,run⟩ := returned run
  cases begins
  case' false =>
    cases ending
    case' false =>
      obtain ⟨forced,_,run⟩ := returned run
      cases forced
      case' false =>
        obtain ⟨continues,_,run⟩ := returned run
        cases continues
    case' true | false.true | false.false.true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨bad,_⟩,_,run⟩ := returned run
      cases bad
      case some =>
        obtain ⟨_,hole,run⟩ := returned run
        cases Result.ok_injective run
        exact placeholder (by exact ok) _ hole
  all_goals
    obtain ⟨star,_,run⟩ := returned run
    cases star
    case' true => try cases ending
    all_goals
      first
      | (obtain ⟨_,_,run⟩ := returned run
         obtain ⟨_,hole,run⟩ := returned run
         cases Result.ok_injective run
         exact placeholder (by exact ok) _ hole)
      | (obtain ⟨decl,_,run⟩ := returned run
         cases decl
         · cases Result.ok_injective run;exact ok
         obtain ⟨⟨o,_⟩,_,run⟩ := returned run
         cases o
         · obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,hole,run⟩ := returned run
           cases Result.ok_injective run
           exact placeholder (by exact ok) _ hole
         obtain ⟨_,hole,run⟩ := returned run
         cases Result.ok_injective run
         exact placeholder (by exact ok) _ hole)

end RustM4.Configured.SourceScheduledResolution.Aside
