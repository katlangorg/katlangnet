import Proofs.Driver.Source

/-! The cursor reads the significant word and the previous raw recovery site. Advancing consumes one nonterminal input token. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v : Reader}

theorem Cursor.current (h : Cursor w p v) : Reader.current v = .ok (w.s.word p.index) := by
  simpa only [Source.word,h.clock] using Recovery.current (r := v) h.real.toAligned

theorem Cursor.check (h : Cursor w p v) (k : Kind) :
    Reader.is v k = .ok (decide ((w.s.word p.index).kind = k)) := by
  rw [←h.clock]
  exact Recovery.check h.real.toAligned k

theorem Cursor.previous (h : Cursor w p v) :
    Reader.prev v = .ok (w.s.previous p.index) := by
  rw [←h.clock,h.real.previous h.le,Reader.prev,h.real.toAligned.previous]

theorem Cursor.line (h : Cursor w p v) : Reader.same_line v = .ok (w.s.same p.index) := by
  simp [Reader.same_line,h.current,h.previous,Source.same]

theorem Cursor.next (h : Cursor w p v) : Reader.next v = .ok (w.s.word (p.index+1)) := by
  simpa only [Source.word,h.clock] using Recovery.peek (r := v) h.real.toAligned h.le

theorem Cursor.before (h : Cursor w p v) :
    Reader.from v loc = .ok (across loc (w.s.previous p.index).span) := by
  simp [Reader.from,h.previous,reader.through,across]

theorem Cursor.continues (h : Cursor w p v) :
    layout.Tape.continues v.tape v.at = .ok (w.s.canContinue p.index) := by
  rw [h.real.canContinue _ h.le,h.clock]

theorem Cursor.spreads (h : Cursor w p v) :
    layout.Tape.spread v.tape v.at v.fill = .ok (w.s.spreads p.index p.used) := by
  rw [h.real.spreads _ _ h.le,h.clock,h.standIn]

theorem Cursor.advance (h : Cursor w p v) : Reader.advance v =
    .ok (w.s.word p.index,Recovery.consumed v (w.s.word p.index)) :=
  Recovery.move v _ h.current

theorem Cursor.more (_h : Cursor w p v) (k : (w.s.word p.index).kind ≠ .EndOfFile) :
    p.index < w.s.page.words.length := Nat.lt_of_not_ge (mt (w.s.page.final _).mpr k)

theorem faultWeight_eq (t : Token) : faultWeight t = (Recovery.fault t).toNat := by
  cases t with | mk k _ _ _ _ _ => cases k <;> simp [faultWeight,Recovery.fault]

theorem At.advance (h : At w r t p v) (k : (w.s.word p.index).kind ≠ .EndOfFile) :
    At w r t (p.advance (w.s.word p.index)) (Recovery.consumed v (w.s.word p.index)) := by
  have huge := platform
  have small := h.light
  have was := h.spent
  refine ⟨{h.toCursor with clock := ?_, limit := ?_, literal := ?_, spent := ?_},
    {h.toJournal with },h.live⟩
  · simp [Point.advance,Recovery.consumed,k,Layout.inc_val v.at (by have := h.clock;omega),h.clock]
  · simpa [Point.advance,k] using h.more k
  · simp only [Point.advance,Recovery.consumed,faultWeight_eq]
    cases Recovery.fault (w.s.word p.index)
    · simp [h.literal]
    · simp [Layout.inc_val v.recovered_literals (by have := h.literal;omega),h.literal]
  simp [Point.advance,k,faultWeight_eq]
  cases Recovery.fault (w.s.word p.index) <;> simp <;> omega

end

/-! Skipping and claiming a location. The reader accounts for literal faults and the lexer history remains bounded by source units. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {v : Reader}

theorem issues_length {xs i l c n ts ns ds} (g : Lex.Spells xs i l c n ts ns ds) :
    i + ds.length ≤ xs.length := by
  induction g with
  | eof => simp
  | lf _ _ ih | space _ _ _ ih => omega
  | @token i l c n u tok ts ns ds _ _ _ _ size _ _ ih =>
    simp [Lex.issues]
    cases tok.fault <;> simp <;> omega

theorem SourceFile.lexical (w : SourceFile) : w.ds.length ≤ 2097152 := by
  have := issues_length w.start.lexical
  have size := w.start.bound
  omega

theorem SourceFile.limitNest (w : SourceFile) : w.s.budget ≤ 8192 := by
  rw [w.start.location.limit]
  cases w.profile <;> simp only [ceiling] <;> omega

def advancePoint (w : SourceFile) (p : Point) := p.advance (w.s.word p.index)
def take (w : SourceFile) (p : Point) (v : Reader) :=
  Recovery.consumed v (w.s.word p.index)

def ownedBy (w : SourceFile) (p : Point) :=
  {p with owned := some (w.s.word p.index).span.start}

def claimOn (w : SourceFile) (p : Point) (v : Reader) :=
  {v with owned := some (w.s.word p.index).span.start}

theorem At.own (h : At w r t p v) :
    Reader.own v = .ok (claimOn w p v) ∧ At w r t (ownedBy w p) (claimOn w p v) :=
  ⟨by simp [Reader.own,h.current,claimOn],⟨{h.toCursor with owned := rfl},{h.toJournal with },h.live⟩⟩

theorem At.skip (h : At w r t p v) (next : (w.s.word p.index).kind ≠ .EndOfFile) :
    Reader.skip v = .ok (claimOn w (advancePoint w p) (take w p v)) ∧
    At w r t (ownedBy w (advancePoint w p)) (claimOn w (advancePoint w p) (take w p v)) := by
  obtain ⟨get,valid⟩ := (h.advance next).own
  exact ⟨by simp [Reader.skip,h.toCursor.advance,get,take,advancePoint],valid⟩

end

/-! Entering a production extends the right delimiter stack or emits the terminal nesting error. Leaving restores the prior level. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v : Reader}

open recovery

def down (p : Point) (k : Nat) (close : Option Kind) :=
  {p with nesting := p.nesting+k,expected := close.toList ++ p.expected}

def restore (parent child : Point) :=
  {child with nesting := parent.nesting,expected := parent.expected}

def raised (p : Point) (k : Nat) :=
  {p with nesting := p.nesting-k}

theorem At.enter (h : At w r t p v) (k : Usize) (fits : p.nesting + k.val ≤ w.s.budget) :
    Reader.enter v k = .ok (true,Recovery.under v k) ∧
    At w r t (down p k.val none) (Recovery.under v k) := by
  obtain ⟨step,val⟩ := Recovery.entered v k (by rwa [h.depth,h.budget])
  exact ⟨step,⟨{h.toCursor with
    depth := val.trans (by rw [h.depth];rfl)
    fits := fits
    covered := h.covered.trans (Nat.le_add_right _ _)},{h.toJournal with },h.live⟩⟩

theorem At.exit (h : At w r t p v) (k : Usize) (enough : p.expected.length+k.val ≤ p.nesting) :
    At w r t (raised p k.val) (Recovery.over v k) := by
  refine ⟨{h.toCursor with depth := ?_,fits := (Nat.sub_le _ _).trans h.fits,covered := ?_},
    {h.toJournal with },h.live⟩
  · rw [(Recovery.exit v k).2,h.depth];rfl
  change p.expected.length ≤ p.nesting-k.val
  omega

theorem At.begin (h : At w r t p v) (k : Usize) (end' : End) (positive : 0 < k.val)
    (fits : p.nesting + k.val ≤ w.s.budget) :
    ∃ o, Reader.begin v end' k = .ok (true,{Recovery.under v k with owed := o}) ∧
    At w r t (down p k.val (some (Recovery.expected end'))) {Recovery.under v k with owed := o} := by
  obtain ⟨cs,ok,eq⟩ := h.opens
  have bound := h.covered
  have valid : cs.length < Usize.max := by
    have := platform
    have max := w.limitNest
    rw [←eq,List.length_map] at bound
    omega
  obtain ⟨o,step,opened⟩ := Recovery.begin ok valid k end' (by rwa [h.depth,h.budget])
  have g := (h.enter k fits).2
  refine ⟨o,step,{g.toCursor with opens := ⟨_,opened,by simp [down,eq]⟩,covered := ?_},
    {h.toJournal with },h.live⟩
  simp [down];omega

structure Halt (w : SourceFile) (r : Mask) (t : raw.Tree) (p : Point) (v : Reader) : Prop
    extends Journal w r t p v where
  tape : v.tape = w.initial.input.tape
  dead : v.stopped = true
  bad : p.notes.any isError = true

theorem At.stop (h : At w r t p v) (site : source.Span) (why : Problem)
    (room : Space w p) (simple : Plain why := by trivial)
    (normal : reserved (Grammar.report why site simple) = false := by rfl) :
    ∃ n, Reader.error v why site = .ok {v with notes := n} ∧
      Halt w r t (said p (Grammar.report why site simple)) {v with notes := n,stopped := true} := by
  obtain ⟨n,get,ok⟩ := h.issue room why site simple normal
  exact ⟨n,get,⟨{ok.toJournal with },h.tape,rfl,by simp [said,Grammar.report,isError]⟩⟩

theorem At.deep (h : At w r t p v) (k : Usize) (above : w.s.budget < p.nesting+k.val)
    (room : Space w p) :
    ∃ n, Reader.enter v k = .ok (false,{v with notes := n,stopped := true}) ∧
      Halt w r t (said p (Grammar.report .Nesting (w.s.word p.index).span))
        {v with notes := n,stopped := true} := by
  obtain ⟨n,get,ok⟩ := h.stop (w.s.word p.index).span .Nesting room
  have short : v.maximum.val - v.nesting.val < k.val := by
    rw [h.budget,h.depth]
    have := h.fits
    omega
  exact ⟨n,by simp [Reader.enter,lift,sub_val,short,Reader.here,h.current,get],ok⟩

end

end RustM3.Driver
