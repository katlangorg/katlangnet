import Proofs.Driver.ArmFile

/-! An open target can have at most 256 outer member steps, even under redundant grouping. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {a : Point}

variable {x : Pat}

def dotSteps : Term → Nat
  | .mk (.dot receiver ..) _ => 1 + dotSteps receiver
  | _ => 0

def Bounded : Term → Prop
  | .mk (.spread x _) _ => Bounded x
  | .mk (.dot x ..) site => 1 + dotSteps x ≤ site.depth ∧ site.depth ≤ 256 ∧
      site.written = site.extent ∧ Bounded x
  | _ => True

def RowBound (xs : List Term) := ∀ x ∈ xs, Bounded x

theorem RowBound.add {xs ys} (a : RowBound xs) (b : RowBound ys) : RowBound (xs++ys) := by
  intro x mem
  exact (List.mem_append.mp mem).elim (a x) (b x)

theorem Bounded.limit {e : Term} (h : Bounded e) :
    dotSteps e ≤ e.site.depth ∧ dotSteps e ≤ 256 := by
  obtain ⟨f,s⟩ := e
  cases f <;> first | exact ⟨Nat.zero_le _,Nat.zero_le _⟩ | exact ⟨h.1,h.1.trans h.2.1⟩

theorem Bounded.peel (e : Term) (h : Bounded e) : Bounded (underlying e) := by
  induction e using underlying.induct with
  | case1 x _ _ ih => rw [underlying];exact ih h
  | case2 e notSpread => rw [underlying.eq_def];split <;> grind

theorem groupedBound (g : source.Span) (xs : List Term) (h : RowBound xs) :
    Bounded (Syntax.group g xs) := by
  match xs with
  | [] => trivial
  | [x] =>
    rw [Syntax.group]
    split
    · trivial
    obtain ⟨f,s⟩ := x
    have ok := h _ (List.mem_singleton_self _)
    cases f <;> first | exact ok | exact ⟨ok.1,ok.2.1,rfl,ok.2.2.2⟩
  | _::_::_ => trivial

theorem groupedBody (g : source.Span) (body : Syntax.Scope) (h : RowBound (output body)) :
    Bounded (groupTerm g body) := by
  obtain ⟨os,ds,es,b⟩ := body
  cases os <;> cases ds <;> cases b <;> first | trivial | exact groupedBound _ es h

/-- Only inherited expressions or output rows that can be returned
unchanged need a premise. Everything else starts a new outer path. -/
def shapeBound : {α : Type} → Category α → α → Prop
  | _,.atom,e | _,.unary,e | _,.expression _,e | _,.comparisons ..,e => Bounded e
  | _,.postfix a,e | _,.infixTail _ a,e => Bounded a → Bounded e
  | _,.slots _,xs => RowBound xs
  | _,.scope _ items,body => RowBound items.rows → RowBound (output body)
  | _,.opens,xs => RowBound xs
  | _,.patterns,_ | _,.pattern,_ | _,.targets,_ => True

end

/-! A proof rule for a synthesized property of every grammar derivation. -/

section

variable {p a : Point}

variable {x : Pat}

variable {α β : Type} {s : Source} {c : Category α} {act : Judgement α} {f : α → Judgement β}
  {P : α → Prop} {Q : β → Prop}

/-- An implication for every possible reply to a premise. The proof
is by induction on the finite grammar derivation, with no evaluator. -/
inductive Produces {α : Type} (P : α → Prop) : Judgement α → Prop where
  | value {x : α} : P x → Produces P (.result x)
  | stop : Produces P .halt
  | no : Produces P .excluded
  | view {k : Point → Judgement α} :
    (∀ p, Produces P (k p)) → Produces P (.inspect k)
  | pass {p : Point} {k : Judgement α} :
    Produces P k → Produces P (.pass p k)
  | use {β : Type} {c : Category β} {k : β → Judgement α} :
    (∀ x, shapeBound c x → Produces P (k x)) → Produces P (.need c k)

theorem Produces.seq (h : Produces P act) (k : ∀ x, P x → Produces Q (f x)) :
    Produces Q (act >>= f) := by
  change Produces Q (join f act)
  induction h with
  | value a => exact k _ a
  | stop => exact .stop
  | no => exact .no
  | view _ ih => exact .view ih
  | pass _ ih => exact .pass ih
  | use _ ih => exact .use ih

theorem Produces.anything (act : Judgement α) (give : ∀ x, P x) : Produces P act := by
  induction act with
  | result a => exact .value (give a)
  | halt => exact .stop
  | excluded => exact .no
  | inspect _ ih => exact .view ih
  | pass _ _ ih => exact .pass ih
  | need _ _ ih => exact .use fun x _ => ih x

theorem ignoring (k : ∀ x, Produces Q (f x)) : Produces Q (act >>= f) :=
  Produces.seq (P := fun _ => True) (.anything act fun _ => trivial) fun x _ => k x

theorem givenPart (k : ∀ x, shapeBound c x → P x) : Produces P (part c) :=
  .use fun x h => .value (k x h)

theorem Produces.weaken {Q : α → Prop} (h : Produces P act) (next : ∀ x, P x → Q x) : Produces Q act := by
  induction h with
  | value a => exact .value (next _ a)
  | stop => exact .stop
  | no => exact .no
  | view _ ih => exact .view ih
  | pass _ ih => exact .pass ih
  | use _ ih => exact .use ih

def reached {α : Type} (P : α → Prop) : Conclusion Point α → Prop
  | .endOf _ x => P x
  | .halted _ => True

theorem Produces.holds
    (rules : ∀ {α} (n : Category α), Produces (shapeBound n) (syntaxRules s n))
    {out : Conclusion Point α} (d : Derives (syntaxRules s) act p out) (h : Produces P act) :
    reached P out := by
  induction d with
  | value => cases h with | value ok => exact ok
  | stop | blocked => trivial
  | view _ ih => cases h with | view k => exact ih (k _)
  | pass _ ih => cases h with | pass val => exact ih val
  | use _ _ ih rest =>
    cases h with
    | use k => exact rest (k _ (ih (rules _)))

end

/-! A new member has one additional step and every admitted chain fits the configured depth. -/

section

variable {t : raw.Tree} {p a : Point}

variable {x : Pat} {i j : Nat}

variable {α : Type} {s : Source} {act : Judgement α} {P : α → Prop} {e x : Term}

theorem Produces.weight (s : Source) (n : Nat) (k : Option Kind)
    (h : Produces P act) : Produces P (weighted s n k act) := by
  unfold weighted
  apply Produces.view
  intro p
  dsimp only [join]
  split
  · unfold Grammar.stop
    apply ignoring
    exact fun _ => .stop
  apply Produces.pass
  dsimp only [join]
  apply Produces.seq h
  intro x ok
  apply ignoring
  intro _
  cases k with
  | none => exact .value ok
  | some _ => apply ignoring;exact fun _ => .value ok

theorem boundedChain (s : Source) (f : Syntax.Form) (x : Term) (n : Nat) (loc : source.Span)
    (h : ∀ a : source.Span, n < 256 → Bounded (.mk f (Syntax.atSpan a (n+1)))) :
    Produces Bounded (Grammar.chained s f x n loc) := by
  unfold Grammar.chained
  split
  · unfold Grammar.stop
    apply ignoring
    exact fun _ => .stop
  next room =>
    apply ignoring
    exact fun _ => .value (h _ (Nat.lt_of_not_ge room))

theorem boundedPost (s : Source) {m : Point} (h : Bounded e) :
    Produces Bounded (postfixStar s m e) := by
  unfold postfixStar
  apply ignoring
  intro t
  dsimp only
  split <;> split
  all_goals
    first
      | apply boundedChain;intros;exact h
      | apply ignoring;intro _
        apply ignoring;intro _
        apply ignoring;intro _
        apply ignoring;intro _
        exact .value h

theorem boundedMember (s : Source) (h : Bounded e) :
    Produces Bounded (Grammar.member s e) := by
  unfold Grammar.member
  apply ignoring;intro t
  apply ignoring;intro i
  split
  · apply ignoring;intro _
    dsimp only
    split
    · apply ignoring;intro _
      apply ignoring;intro _
      exact .value h
    apply ignoring;intro _
    exact .value h
  apply ignoring;intro result
  rcases result with _|⟨id,f⟩
  · exact .value h
  apply ignoring;intro j
  have step (args) : Produces Bounded
      (Grammar.chained s (Syntax.dot e.site e id args f).form e e.site.depth t.span) := by
    apply boundedChain
    intro site lt
    unfold Syntax.dot
    split
    · trivial
    exact ⟨Nat.add_le_add_left h.limit.1 1 |>.trans (Nat.add_comm _ _).le,lt,rfl,h⟩
  dsimp only
  split
  · apply ignoring;intro _
    apply ignoring;intro _
    exact step _
  apply ignoring;intro _
  exact step _

theorem boundedColon (s : Source) (h : Bounded e) :
    Produces Bounded (colon s e) := by
  unfold colon
  apply ignoring;intro t
  apply ignoring;intro j
  dsimp only
  split
  · apply ignoring;intro x
    apply ignoring;intro _
    apply ignoring;intro _
    exact boundedChain _ _ _ _ _ (fun _ _ => trivial)
  apply ignoring;intro _
  exact .value (Bounded.peel _ h)

end

/-! Postfix continuations preserve the bound even during recovery. -/

section

variable {t : raw.Tree} {p a : Point}

variable {x : Pat}

variable {s : Source} {e : Term}

theorem mapping {α : Type} {P : α → Prop} {act : Judgement α} {A : Prop}
    (h : A → Produces P act) : Produces (fun x => A → P x) act := by
  by_cases holds : A
  · exact (h holds).weaken (fun _ hx _ => hx)
  exact .anything act fun _ a => (holds a).elim

theorem postPart (h : Bounded e) : Produces Bounded (part (.postfix e)) :=
  givenPart fun _ next => next h

theorem boundedPostfix (s : Source) (e : Term) :
    Produces (shapeBound (.postfix e)) (postfixTerm s e) := by
  apply mapping
  intro h
  unfold postfixTerm
  apply ignoring
  intro p
  dsimp only
  split
  · exact .value h
  generalize eq : s.word p.index = t
  cases t.kind <;> dsimp only <;> try exact .value h
  case Star =>
    split
    · exact .value h
    apply Produces.seq (boundedPost s h)
    exact fun _ a => postPart a
  case LBracket =>
    split
    · exact .value h
    apply ignoring
    rintro ⟨_,items⟩
    apply Produces.seq (P := Bounded)
    · apply boundedChain;intros;trivial
    exact fun _ a => postPart a
  case Colon =>
    apply Produces.seq (boundedColon s h)
    exact fun _ a => postPart a
  case Tilde =>
    apply ignoring;intro _
    apply ignoring;intro _
    apply ignoring;intro _
    exact postPart h
  case Dot =>
    apply Produces.seq (boundedMember s h)
    exact fun _ a => postPart a
  all_goals
    split
    · exact .value h
    apply ignoring;intro args
    apply Produces.seq (P := Bounded)
    · apply boundedChain;intros;trivial
    exact fun _ a => postPart a

end

end RustM3.Driver
