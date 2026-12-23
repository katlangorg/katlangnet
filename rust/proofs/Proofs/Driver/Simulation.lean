import Proofs.Driver.ParserState
import Proofs.Driver.Recovery

/-! Composition of grammar premises and production machine steps, including propagation of limits. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v : Reader}

open Machine

variable {α β : Type} {m q y : Parser} {xs ys zs : List Action} {act : Judgement α}
  {f : α → Judgement β} {x : α} {b : Point} {post : Parser → Point → α → Prop}
  {goal : Parser → Point → β → Prop}

/-- Match the same finite derivation and the same raw actions. A
terminal outcome needs no completed stack, tree or remaining slots. -/
inductive Runs (w : SourceFile) (m : Parser) (p : Point) (xs : List Action)
    (act : Judgement α) (ys : List Action) (post : Parser → Point → α → Prop) : Prop where
  | done {q' a' x'} : Steps w.text m xs q' ys → Read w act p a' x' →
    post q' a' x' → Runs w m p xs act ys post
  | halt {q' a' zs' r'} : Steps w.text m xs q' zs' → Quit w act p a' →
    Halt w r' q'.tree a' q'.input → q'.numbers = w.initial.numbers → Runs w m p xs act ys post

theorem Runs.earlier (h : Runs w q p ys act zs post) (steps : Steps w.text m xs q ys) :
    Runs w m p xs act zs post := by
  cases h with
  | done run read fact => exact .done (steps.trans run) read fact
  | halt run quit dead nums => exact .halt (steps.trans run) quit dead nums

theorem Runs.map {target : Parser → Point → α → Prop} (h : Runs w m p xs act ys post)
    (send : ∀ q a x, post q a x → target q a x) : Runs w m p xs act ys target := by
  cases h with
  | done run read fact => exact .done run read (send _ _ _ fact)
  | halt run quit dead nums => exact .halt run quit dead nums

theorem Runs.seq (h : Runs w m p xs act ys post)
    (cont : ∀ q a x, post q a x → Runs w q a ys (f x) zs goal) :
    Runs w m p xs (act >>= f) zs goal := by
  cases h with
  | done run read fact =>
    cases cont _ _ _ fact with
    | done step next end' => exact .done (run.trans step) (thenDo read next) end'
    | halt step quit dead nums => exact .halt (run.trans step) (thenDo read quit) dead nums
  | halt step quit dead nums => exact .halt step (terminate quit) dead nums

theorem follows (h : Read w act p a x) (next : Runs w m a xs (f x) ys goal) :
    Runs w m p xs (act >>= f) ys goal := by
  cases next with
  | done run g fact => exact .done run (thenDo h g) fact
  | halt run quit dead nums => exact .halt run (thenDo h quit) dead nums

theorem Runs.child {n : Category α} (h : Runs w m p xs (syntaxRules w.s n) ys post) :
    Runs w m p xs (part n) ys post := by
  cases h with
  | done run read fact => exact .done run (ask read) fact
  | halt run quit dead nums => exact .halt run (ask quit) dead nums

theorem Runs.inspect {k : Point → Judgement α} (h : Runs w m p xs (k p) ys post) :
    Runs w m p xs (.inspect k) ys post := by
  cases h with
  | done run read fact => exact .done run (.view read) fact
  | halt run quit dead nums => exact .halt run (.view quit) dead nums

theorem Runs.pass (h : Runs w m a xs act ys post) :
    Runs w m p xs (.pass a act) ys post := by
  cases h with
  | done run read fact => exact .done run (.pass read) fact
  | halt run quit dead nums => exact .halt run (.pass quit) dead nums

theorem pureRun (h : post m p x) : Runs w m p xs (.result x) xs post :=
  .done (Steps.refl _ _ _) (.value _ _) h

structure Trip (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (q : Parser) (a : Point) : Prop
    extends Live w r a q where
  toBase : Base m q
  progress : p.index ≤ a.index
  filled : mark p.used ≤ mark a.used
  opensBack : a.expected = p.expected
  depthBack : a.nesting = p.nesting

theorem Trip.refl (h : Live w r p m) : Trip w r m p m p :=
  ⟨h,Base.refl _,le_rfl,le_rfl,rfl,rfl⟩

theorem Trip.trans (h : Trip w r m p q a) (g : Trip w r q a y b) : Trip w r m p y b :=
  ⟨g.toLive,h.toBase.trans g.toBase,h.progress.trans g.progress,h.filled.trans g.filled,g.opensBack.trans h.opensBack,
    g.depthBack.trans h.depthBack⟩

theorem Trip.fromReader (h : Live w r p m) (g : At w r m.tree a v) (next : Ends p a) :
    Trip w r m p {m with input := v} a :=
  ⟨h.reading g next.holes next.assignments,
    ⟨Extends.refl _,fun _ _ x => x,fun _ _ x => x⟩,next.progress,next.filled,next.opens,next.level⟩

end

/-! Immutable term construction, stable descendant readings and the exact cost of a new node. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point}

open Machine

variable {m q : Parser} {n : raw.Node} {e : Term} {f : raw.Form} {g : Syntax.Form}
  {site : Syntax.Site}

def Ready (r : Mask) (m : Parser) (e : Term) :=
  ∃ n, m.result = some n ∧ Saved r m.tree (.node n) (.term e)

theorem Ready.node (h : Ready r m e) :
    ∃ n, Parser.last m = .ok n ∧ Saved r m.tree (.node n) (.term e) := by
  obtain ⟨n,last,saved⟩ := h
  exact ⟨n,by simp [Parser.last,last],saved⟩

theorem Saved.unpack (h : Saved r t (.node n) (.term (.mk g site))) :
    ∃ x, t.nodes.val[n.val]? = some x ∧ location x = site ∧ Saved r t (.form x.form) (.form g) := by
  cases h.read with
  | @node _ x _ get _ =>
    refine ⟨x,get,rfl,?_⟩
    intro u holds
    have read := h holds
    generalize location x = loc at read
    cases read with
    | node other sub =>
      rw [holds.nodes get] at other
      cases other
      exact sub

theorem Saved.cell (h : Saved r t (.node n) (.term e)) :
    ∃ x, raw.Tree.expr t n = .ok x ∧ location x = e.site ∧
      Saved r t (.form x.form) (.form e.form) := by
  cases e with
  | mk _ _ =>
    obtain ⟨x,get,site,read⟩ := h.unpack
    exact ⟨x,Arena.expr get,site,read⟩

theorem nodeGrowth (x : raw.Expr) (room : t.nodes.val.length < Usize.max) :
    Extends t {t with nodes := Arena.snoc t.nodes x room} :=
  ⟨fun _ _ h => Arena.earlier h _ room,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,
    fun _ _ h => h,fun _ _ h => h⟩

theorem posted (f : raw.Form) (loc : source.Span) (k : Usize)
    (room : m.tree.nodes.val.length < Usize.max) :
    Base m (yieldAt m f loc k room) :=
  ⟨nodeGrowth _ room,fun _ _ h => h,fun _ _ h => h⟩

theorem postedCost (f : raw.Form) (loc : source.Span) (k : Usize)
    (room : m.tree.nodes.val.length < Usize.max) :
    bill (yieldAt m f loc k room) p = bill m p + 1 := by
  simp [bill,yieldAt,Arena.list];omega

theorem Live.emit (h : Live w r p m)
    (f : raw.Form) (loc : source.Span) (k : Usize)
    (room : m.tree.nodes.val.length < Usize.max) :
    Live w r p (yieldAt m f loc k room) := by
  have keep := supports (posted f loc k room).toExtends r
  refine ⟨h.toAt.change keep,h.numbers,h.holes,h.assignments,h.groups,h.cert.change keep rfl,?_⟩
  intro i active
  have := h.ownedSlots i active
  cases i <;> exact this

theorem Saved.emit (h : Saved r m.tree (.form f) (.form g))
    (loc : source.Span) (k : Usize) (room : m.tree.nodes.val.length < Usize.max) :
    Ready r (yieldAt m f loc k room) (.mk g (Syntax.atSpan loc k.val)) := by
  refine ⟨_,rfl,?_⟩
  intro u hold
  exact .node (hold.nodes (Arena.newest m.tree.nodes ⟨f,some loc,some loc,k⟩ room))
    (Stable.grow h (posted f loc k room).toExtends hold)

theorem Trip.emitted (trip : Trip w r m p q a) (f : raw.Form) (loc : source.Span)
    (k : Usize) (room : q.tree.nodes.val.length < Usize.max) :
    Trip w r m p (yieldAt q f loc k room) a :=
  ⟨trip.toLive.emit f loc k room,trip.toBase.trans (posted f loc k room),trip.progress,trip.filled,
    trip.opensBack,trip.depthBack⟩

end

/-! Lookahead in the parser reads the same labels, physical lines and previous token as the source grammar. -/

section

variable {w : SourceFile} {p : Point} {v : Reader}

theorem Cursor.head (h : Cursor w p v) :
    layout.Tape.head v.tape v.at = .ok (w.s.label p.index) := by
  rw [h.real.toAligned.head,h.clock,h.real.label]

theorem Cursor.declares (h : Cursor w p v) :
    Reader.declares v = .ok (Layout.declares (w.s.label p.index)) := by
  rw [Reader.declares,h.real.toAligned.declaration,h.clock,h.real.label]

theorem Cursor.follows (h : Cursor w p v) :
    Reader.continues v = .ok (w.s.canContinue p.index) := h.continues

theorem leading_eq (s : Source) (i : Nat) :
    Recovery.leads s.page i = leading s i := by
  rcases i with _|_|i <;> simp [Recovery.leads,leading,Source.previous,Source.word]
  rw [Bool.eq_iff_iff];simp

theorem Cursor.leads (h : Cursor w p v) :
    Reader.previous_leads v = .ok (leading w.s p.index) := by
  rw [Recovery.previousLeads h.real.toAligned,h.clock,leading_eq w.s]

theorem Cursor.recover (h : Cursor w p v) :
    Reader.primary_needs_recovery v = .ok (mayRecover w.s p.index) := by
  simp [Reader.primary_needs_recovery,h.current,h.previous,h.leads,h.line,Layout.startsAt,Layout.across,
    mayRecover]
  split_ifs <;> simp_all

theorem closerAt (k : Kind) :
    layout.closer k = .ok (decide (k = .RParen ∨ k = .RBrace ∨ k = .RBracket)) := by
  cases k <;> rfl

theorem isEnd (k : Kind) : ((decide (k = .RParen ∨ k = .RBrace ∨ k = .RBracket)) ||
    decide (k = .EndOfFile)) = terminal k := by
  cases k <;> rfl

end

/-! A child must leave a completed result and the exact stack suffix, or return the terminal diagnostic. Progress includes a freshly substituted unit. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point}

open Machine

variable {m q y : Parser} {xs ys : List Action} {b : Point} {fee fed n : Nat} {e : Term}

def available (w : SourceFile) (p : Point) :=
  terminal (w.s.word p.index).kind = false ∧ Layout.declares (w.s.label p.index) = false

def bonus (p a : Point) (k : Nat) :=
  if positionOf p < positionOf a then k else 0

def Productive (w : SourceFile) (p a : Point) :=
  available w p → positionOf p < positionOf a

theorem Trip.forward (h : Trip w r m p q a) : positionOf p ≤ positionOf a :=
  Nat.add_le_add h.progress h.filled

theorem Trip.saved (h : Trip w r m p q a) {f : raw.Tree → Prop} (prev : Stable r m.tree f) :
    Stable r q.tree f := prev.grow h.toBase.toExtends

structure ResultOf (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (fee fed : Nat)
    (q : Parser) (a : Point) (e : Term) : Prop extends Trip w r m p q a where
  placed : Ready r q e
  paid : Paid m p q a fee (amount e + bonus p a fed)

structure Finished (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (fee fed : Nat)
    (q : Parser) (a : Point) (e : Term) : Prop extends ResultOf w r m p fee fed q a e where
  advanceOn : Productive w p a

def Return (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (fee fed : Nat)
    (q : Parser) (a : Point) (es : List Term) : Prop :=
  Trip w r m p q a ∧ Paid m p q a fee (amounts es + bonus p a fed) ∧ Productive w p a

theorem ResultOf.weaker {price reserve : Nat} (h : ResultOf w r m p fee fed q a e)
    (more : fee ≤ price) (less : reserve ≤ fed) :
    ResultOf w r m p price reserve q a e := by
  refine ⟨h.toTrip,h.placed,?_⟩
  have b := h.paid
  unfold Paid bonus at *
  split <;> split at b <;> omega

theorem ResultOf.allow {price : Nat} (h : ResultOf w r m p fee fed q a e)
    (grant : Allows w m p xs price)
    (fits : ys.length+n+fee ≤ xs.length+price+amount e+bonus p a fed) :
    Allows w q a ys n :=
  grant.after h.paid h.forward h.limit (by omega)

theorem Finished.merge {price due k l : Nat} {x : Term}
    (h : Finished w r m p fee fed q a e)
    (g : ResultOf w r q a (amount e + k) l y b x)
    (budget : fee + k ≤ price) (one : due ≤ fed) (two : due ≤ l) :
    Finished w r m p price due y b x := by
  have left := h.forward
  have right := g.forward
  refine ⟨⟨h.toTrip.trans g.toTrip,g.placed,?_⟩,fun valid => (h.advanceOn valid).trans_le right⟩
  apply h.paid.trans g.paid left right
  unfold bonus
  split_ifs <;> omega

theorem progression (h : (w.s.word p.index).kind ≠ .EndOfFile) :
    positionOf (advancePoint w p) = positionOf p + 1 := by
  simp [positionOf,advancePoint,Point.advance,h];omega

theorem fromWord (h : Live w r p m)
    (k : (w.s.word p.index).kind ≠ .EndOfFile) :
    Trip w r m p (Machine.take m (w.s.word p.index)) (advancePoint w p) :=
  Trip.fromReader h (h.toAt.advance k) (Ends.read w p)

end

end RustM3.Driver
