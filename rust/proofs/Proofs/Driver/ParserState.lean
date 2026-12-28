import Proofs.Driver.Source
import Proofs.Endpoint
import Proofs.Driver.Recovery

/-! The production page supplies payloads and in-bounds numeral IDs at every literal site. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar

section

variable {w : SourceFile} {t u : raw.Tree}

open RustM3.Lex

def PayloadOk (count : Nat) (x : Token) : Prop :=
  (x.kind = .Number → ∃ j, x.payload = .Number j ∧ j.val < count) ∧
  (x.kind = .StringLiteral → ∃ loc, x.payload = .Content loc)

theorem symbolOther (i : Nat) (u : U16) (next : Option U16) :
    (Lex.symbol i u next).kind ≠ .Number ∧ (Lex.symbol i u next).kind ≠ .StringLiteral := by
  have oneKind : one u.val ≠ .Number ∧ one u.val ≠ .StringLiteral := by unfold one;split <;> simp
  have pairKind : Lex.pair u.val ≠ some .Number ∧ Lex.pair u.val ≠ some .StringLiteral := by unfold Lex.pair;split <;> simp
  simp only [Lex.symbol]
  split
  next k eq =>
    change k ≠ _ ∧ k ≠ _
    split at eq <;> grind
  split <;> exact oneKind

theorem tokenPayload {xs i l c n j u x} (shape : TokenAt x i l c (classify xs i n u))
    (length : n + (classify xs i n u).number.toList.length ≤ j) :
    PayloadOk j x := by
  have kind := shape.kind
  have payload := shape.payload
  unfold PayloadOk
  rw [kind]
  unfold RustM3.Lex.classify at payload length ⊢
  split
  next test =>
    rw [ite_eq_left test] at payload
    simp only [quoted] at payload
    cases h : x.payload <;> simp [h,data] at payload
    simp [quoted];split <;> simp_all
  next test =>
    rw [ite_eq_right test] at payload length
    split
    next yes =>
      rw [ite_eq_left yes] at payload length
      simp only [numeral] at payload length
      cases h : x.payload <;> simp [h,data] at payload
      simp [numeral];simp at length; omega
    split
    · simp only [reservedWord,keyword];split_ifs <;> simp
    have := symbolOther i u xs[i+1]?
    simp [this.1,this.2]

theorem payloads {xs i l c n ts ns ds} (g : Spells xs i l c n ts ns ds) :
    ∀ x ∈ ts, PayloadOk (n + ns.length) x := by
  induction g with
  | @eof _ _ _ t h =>
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    simp [PayloadOk,h.kind,eofAt]
  | lf _ _ ih | space _ _ _ ih => exact ih
  | token _ _ _ ok _ _ _ ih =>
    rw [List.length_append,←Nat.add_assoc]
    intro x mem
    rcases List.mem_cons.mp mem with rfl|e
    · exact tokenPayload ok (Nat.le_add_right _ _)
    exact ih x e

theorem member (w : SourceFile) (i : Nat) :
    w.s.word i ∈ w.initial.input.tape.tokens.val := by
  have inside := List.mem_of_getElem? (w.s.page.position i)
  rw [←w.start.location.visible,Layout.significant] at inside
  exact (List.mem_filter.mp inside).1

theorem valid (w : SourceFile) (i : Nat) : PayloadOk w.initial.numbers.val.length (w.s.word i) := by
  simpa using payloads w.start.lexical _ (member w i)

theorem situated (w : SourceFile) (i : Nat) : Location.Within w.text.val (w.s.word i) :=
  (Location.page w.start.lexical (by rfl)).1.1 _ (member w i)

end

/-! Shared invariants of the production parser. Every ordinary family has a retained first head and the source of its output diagnostic. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v : Reader}

def Certified (r : Mask) (t : raw.Tree) (d : declarations.Declarations) : Prop :=
  ∀ (i : Usize) (g : raw.Clauses), t.groups.val[i.val]? = some g → g.grouping = .Ordinary →
    ¬r (.group i) ∧ ∃ f k, ∃ h : Syntax.Head, ∃ s arms,
      d.families.val[i.val]? = some f ∧ f.facts.val[0]? = some k ∧
      k.first_binding = ((flattened h.parameters).filterMap patternName).head? ∧
      Saved r t (.branches g.branches.val) (.branches (.mk h s :: arms))

variable {m q y : Parser}

theorem Certified.anchors (h : Certified r m.tree m.declarations) : Depth.Anchors m := by
  intro i g head scope arms get tag read
  obtain ⟨_,f,k,h,s,cs,family,fact,loc,bs⟩ := h i g get tag
  have eq := Storage.unique read bs.read
  cases eq
  exact ⟨_,_,family,fact,loc⟩

theorem Certified.change {d : declarations.Declarations} (h : Certified r t d)
    (keep : Holds t r u) (groups : u.groups = t.groups) : Certified r u d := by
  intro i g get tag
  rw [groups] at get
  obtain ⟨free,f,k,h,s,cs,family,fact,loc,bs⟩ := h i g get tag
  exact ⟨free,f,k,h,s,cs,family,fact,loc,bs.after keep⟩

structure Live (w : SourceFile) (r : Mask) (p : Point) (m : Parser) : Prop
    extends At w r m.tree p m.input where
  numbers : m.numbers = w.initial.numbers
  holes : m.declarations.holes.val = p.holes
  assignments : m.declarations.assignments.val = p.assignments
  groups : m.declarations.families.val.length = m.tree.groups.val.length
  cert : Certified r m.tree m.declarations
  ownedSlots : ∀ k, r k → existsAt m.tree k

structure Base (m q : Parser) : Prop extends Extends m.tree q.tree where
  tables : Includes m.declarations.tables q.declarations.tables
  families : Includes m.declarations.families q.declarations.families

theorem Base.refl (m : Parser) : Base m m :=
  ⟨Extends.refl _,fun _ _ h => h,fun _ _ h => h⟩

theorem Base.trans (f : Base m q) (g : Base q y) : Base m y :=
  ⟨f.toExtends.trans g.toExtends,fun _ _ h => g.tables (f.tables h),
    fun _ _ h => g.families (f.families h)⟩

theorem Live.reading (h : Live w r p m) (change : At w r m.tree a v)
    (holes : a.holes = p.holes) (assignments : a.assignments = p.assignments) :
    Live w r a {m with input := v} :=
  ⟨change,h.numbers,h.holes.trans holes.symm,h.assignments.trans assignments.symm,
    h.groups,h.cert,h.ownedSlots⟩

theorem Live.next (h : Live w r p m) (k : (w.s.word p.index).kind ≠ .EndOfFile) :
    Live w r (advancePoint w p) (Machine.take m (w.s.word p.index)) :=
  h.reading (h.toAt.advance k) rfl rfl

end

/-! A size potential for the native vectors, counters, diagnostic journal and frame stack. -/

section

variable {w : SourceFile} {p a : Point} {z : Reader}

variable {m q y : Parser} {xs ys : List Action} {k fee : Nat}

/-- All allocations that survive a frame, and the complete untruncated
report count. Open variable-length bundles are accounted for separately
by the size of their contents. Assignment and hole serials are included
even for incomplete declarations. -/
def bill (m : Parser) (p : Point) :=
  m.tree.nodes.val.length + m.tree.bundles.val.length + m.tree.links.val.length +
  m.tree.bodies.val.length + m.tree.patterns.val.length + m.tree.groups.val.length +
  m.declarations.tables.val.length + p.holes + p.assignments + p.notes.length

/-- This potential bounds both intermediate storage and the result.
It is a proof over the actual units and machine widths. The loop
executes without a countdown or an auxiliary acceptance predicate. -/
def Allows (w : SourceFile) (m : Parser) (p : Point) (xs : List Action) (fee : Nat) :=
  w.ds.length + bill m p + xs.length + 768 * (w.s.page.words.length + 2097153 - positionOf p) + fee ≤ Usize.max

def Paid (m : Parser) (p : Point) (q : Parser) (a : Point) (fee result : Nat) :=
  bill q a + result ≤ bill m p + 768 * (positionOf a - positionOf p) + fee

theorem initialBudget (w : SourceFile) :
    Allows w w.initial {} [] 1000 := by
  have huge := platform
  have ds := w.lexical
  have n := w.start.short.trans w.start.bound
  have b : bill w.initial {} = 4 := by
    conv => lhs;rw [w.start.allocated]
    simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,Machine.blank,
      Machine.extend,Machine.noneDeclared,Arena.addBody,Arena.list,bill]
  unfold Allows
  rw [b]
  have atZero : positionOf {} = 0 := rfl
  rw [atZero,Nat.sub_zero,List.length_nil]
  have size := Nat.mul_le_mul_left 768 (Nat.add_le_add_right n 2097153)
  apply le_trans _ huge
  apply le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add ds (Nat.le_refl 4)) (Nat.le_refl 0)) size) (Nat.le_refl 1000))
  decide

theorem Allows.space (h : Allows w m p xs fee) (c : k ≤ fee) : Space w p k := by
  unfold Allows bill at h
  unfold Space;omega

theorem Allows.slots (h : Allows w m p xs fee) (c : k ≤ fee) : xs.length+k ≤ Usize.max := by
  unfold Allows at h;omega

theorem Allows.nodes (h : Allows w m p xs fee) (c : 0 < fee) :
    m.tree.nodes.val.length < Usize.max := by
  unfold Allows bill at h;omega

theorem Allows.small (h : Allows w m p xs fee) (c : ys.length+k ≤ xs.length+fee) :
    Allows w m p ys k := by
  unfold Allows at *;omega

theorem Allows.after {result cost : Nat} (h : Allows w m p xs fee)
    (used : Paid m p q a cost result) (pos : positionOf p ≤ positionOf a)
    (bound : a.index ≤ w.s.page.words.length)
    (c : ys.length+k+cost ≤ xs.length+fee+result) : Allows w q a ys k := by
  have high : positionOf a ≤ w.s.page.words.length + 2097153 := Nat.add_le_add bound (mark_bound a)
  unfold Paid at used; unfold Allows at *; omega

theorem Paid.trans {z : Point} {a₁ a₂ b₁ b₂ : Nat}
    (h : Paid m p q a a₁ a₂) (g : Paid q a y z b₁ b₂)
    (first : positionOf p ≤ positionOf a) (next : positionOf a ≤ positionOf z)
    (charges : a₁+b₁+k ≤ a₂+b₂+fee) : Paid m p y z fee k := by
  unfold Paid at *;omega

theorem Paid.same (m : Parser) (p : Point) (c : k ≤ fee) : Paid m p m p fee k := by
  simpa [Paid] using c

end

end RustM3.Driver
