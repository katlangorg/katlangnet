import Proofs.Driver.Step

/-! The three grammatical conclusions of delimiter recovery agree on the surrounding scope. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar

section

variable {w : SourceFile} {p a : Point}

open recovery

def inner (p : Point) (k : Usize) (rest : List Kind) :=
  {p with expected := rest,nesting := p.nesting-k.val}

structure Ends (p a : Point) : Prop where
  progress : p.index ≤ a.index
  filled : mark p.used ≤ mark a.used
  notified : p.notes.length ≤ a.notes.length
  cost : a.notes.length ≤ p.notes.length+1
  opens : a.expected = p.expected
  level : a.nesting = p.nesting
  holes : a.holes = p.holes
  assignments : a.assignments = p.assignments

theorem Ends.refl (p : Point) : Ends p p :=
  ⟨le_rfl,le_rfl,le_rfl,Nat.le_succ _,rfl,rfl,rfl,rfl⟩

theorem Ends.read (w : SourceFile) (p : Point) : Ends p (advancePoint w p) := by
  refine ⟨?_,le_rfl,le_rfl,Nat.le_succ _,rfl,rfl,rfl,rfl⟩
  simp [advancePoint,Point.advance];split <;> omega

theorem Ends.err (p : Point) (msg : Message) : Ends p (said p msg) :=
  ⟨le_rfl,le_rfl,by simp [said],by simp [said],rfl,rfl,rfl,rfl⟩

theorem Ends.ignore (w : SourceFile) (p : Point) (msg : Message) :
    Ends p (ownedBy w (advancePoint w (said p msg))) :=
  ⟨(Ends.read w (said p msg)).progress,le_rfl,by simp [ownedBy,advancePoint,Point.advance,said],
    by simp [ownedBy,advancePoint,Point.advance,said],rfl,rfl,rfl,rfl⟩

theorem takes {k : Kind} (h : (AtEnd w p).kind = k) :
    Read w (closer w.s k) p (advancePoint w p) () := by
  unfold Read closer
  refine Derives.view ?_
  unfold AtEnd at h
  dsimp only [join]
  rw [ite_eq_left h]
  exact .view (.pass (.value _ _))

theorem wrong {k : Kind} (h : (AtEnd w p).kind ≠ k)
    (taken : terminal (AtEnd w p).kind = true ∧ (AtEnd w p).kind ≠ .EndOfFile ∧
      (AtEnd w p).kind ∉ p.expected) :
    Read w (closer w.s k) p (ownedBy w (advancePoint w (Missed w p k))) () := by
  unfold Read closer
  refine Derives.view ?_
  simp only [AtEnd] at h taken
  dsimp only [join]
  rw [ite_eq_right h]
  refine .view (.pass ?_)
  dsimp only [join]
  rw [ite_eq_left (by simpa [Bool.and_eq_true,and_assoc,bne_iff_ne] using taken)]
  exact discard _ _

theorem takeWrong (k : Kind) : k ∈ [Kind.RParen,.RBracket,.RBrace] ↔
    terminal k = true ∧ k ≠ .EndOfFile := by
  cases k <;> simp [terminal]

end

/-! The extracted closer both derives the right grammar result and restores the cursor invariant needed by its caller. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

open recovery

theorem At.finish {e : End} (h : At w r t p v)
    (k : Usize) (promised : p.expected = Recovery.expected e :: rest)
    (enough : rest.length+k.val ≤ p.nesting) (room : Space w p) :
    let a := inner p k rest
    ∃ b z, Reader.finish v e k = .ok z ∧ Read w (closer w.s (Recovery.expected e)) a b () ∧
      At w r t b z ∧ Ends a b := by
  let a := inner p k rest
  obtain ⟨cs,ok,eq⟩ := released h.toCursor promised
  obtain ⟨o,leave,held⟩ := Recovery.pop ok
  let u := {Recovery.over v k with owed := o}
  have before : At w r t a u := by
    refine ⟨{h.toCursor with
      opens := ⟨cs,held,eq⟩
      depth := ?_
      fits := (Nat.sub_le _ _).trans h.fits
      covered := ?_},{h.toJournal with },h.live⟩
    · change (Recovery.over v k).nesting.val = p.nesting-k.val
      rw [(Recovery.exit v k).2,h.depth]
    change rest.length ≤ p.nesting-k.val
    omega
  have act := Recovery.expect held e (AtEnd w a)
  have get : Reader.current u = .ok (AtEnd w a) := before.current
  have want : End.kind e = .ok (Recovery.expected e) := by cases e <;> rfl
  simp only [Reader.finish,(Recovery.exit v k).1,bind_ok,show (Recovery.over v k).owed = v.owed from rfl,
    leave,←show u = {Recovery.over v k with owed := o} from rfl,get,act,Recovery.close]
  by_cases same : (AtEnd w a).kind = Recovery.expected e
  · have read := before.toCursor.advance
    exact ⟨advancePoint w a,take w a u,by rw [ite_eq_left same]; simp [read,take],takes same,
      before.advance (by change (AtEnd w a).kind ≠ _;rw [same];exact expected_ne e),Ends.read w a⟩
  rw [ite_eq_right same]
  let tag := Problem.Expected (Recovery.expected e) (AtEnd w a).kind
  obtain ⟨n,getN,valid⟩ := before.issue room tag (AtEnd w a).span
  have saidAt : Reader.here u tag = .ok {u with notes := n} := by simp [Reader.here,get,getN]
  unfold tag at saidAt
  simp only [want,bind_ok,saidAt]
  by_cases bad : (AtEnd w a).kind ∈ [Kind.RParen,.RBracket,.RBrace] ∧
      (AtEnd w a).kind ∉ cs.map Recovery.expected
  · obtain ⟨terminal,nonend⟩ := (takeWrong _).mp bad.1
    have own : (AtEnd w a).kind ∉ a.expected := by rw [show a.expected = rest from rfl,←eq];exact bad.2
    have skip := valid.skip nonend
    exact ⟨_,_,by rw [ite_eq_left bad];exact skip.1,wrong same ⟨terminal,nonend,own⟩,
      skip.2,Ends.ignore w a _⟩
  have no : ¬ (terminal (AtEnd w a).kind = true ∧ (AtEnd w a).kind ≠ .EndOfFile ∧
      (AtEnd w a).kind ∉ a.expected) := by
    rw [takeWrong,eq,and_assoc] at bad
    exact bad
  exact ⟨_,_,by rw [ite_eq_right bad],handling same no,valid,Ends.err a _⟩

end

/-! Substitution can use a bad token at most once and respects an optional line constraint. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {v : Reader}

def filled (p : Point) (o : Option Token) : Point := match o with
  | none => p
  | some x => {p with used := some x.span.start}

def replacement (w : SourceFile) (p : Point) (l : Option Line) : Option Token :=
  Recovery.substitute (w.s.missed p.index) p.used l

theorem substitute (w : SourceFile) (p : Point) (l : Option Line) :
    Read w (Grammar.substitute w.s l) p (filled p (replacement w p l)) (replacement w p l) := by
  refine Derives.view ?_
  simp only [join,replacement,Recovery.substitute]
  cases missed : w.s.missed p.index with
  | none => exact .value _ _
  | some bad =>
    by_cases valid : p.used.any (fun n => decide (bad.span.start.val ≤ n.val)) ||
        l.any (fun n => decide (n ≠ bad.line))
    · have deny : Recovery.substitute (some bad) p.used l = none := by
        cases u : p.used <;> cases l <;>
          simp [u,Recovery.substitute,Option.filter,eqval] at valid ⊢ <;> grind
      unfold Recovery.substitute at deny
      rw [deny]
      simp only [ite_eq_left valid]
      exact .value _ _
    have found : Recovery.substitute (some bad) p.used l = some bad := by
      cases u : p.used <;> cases l <;>
        simp [u,Recovery.substitute,Option.filter,eqval] at valid ⊢ <;> grind
    unfold Recovery.substitute at found
    rw [found]
    simp only [ite_eq_right valid]
    exact .pass (.value _ _)

theorem At.fill (h : At w r t p v) (l : Option Line) :
    let o := replacement w p l
    Reader.stand_in v l = .ok (o,Recovery.fillIn v o) ∧
    At w r t (filled p o) (Recovery.fillIn v o) := by
  constructor
  · have get := Recovery.recovered (r := v) h.real.toAligned l
    simp only [replacement,←h.clock,h.real.missed h.le,←h.standIn]
    exact get
  cases replacement w p l with
  | none => exact h
  | some => exact ⟨{h.toCursor with standIn := rfl},{h.toJournal with },h.live⟩

theorem subCost (p : Point) (o : Option Token) :
    (filled p o).notes = p.notes ∧ (filled p o).index = p.index := by
  cases o <;> exact ⟨rfl,rfl⟩

end

/-! A repeated separator complaint is suppressed at an already-owned site. An intervening rejected unit can discharge the complaint only once. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v z : Reader}

def marked (p : Point) (item : Token) :=
  {p with separated := some item.span.start}

theorem At.mark (h : At w r t p v) (item : Token) :
    At w r t (marked p item) (Recovery.marked v item) :=
  ⟨{h.toCursor with separated := rfl},{h.toJournal with },h.live⟩

theorem At.separator (h : At w r t p v) (item : Token) (what : Problem)
    (room : Space w p) (simple : Plain what := by trivial)
    (usual : reserved (Grammar.report what item.span simple) = false := by rfl) :
    ∃ b z, Reader.unseparated v item what = .ok z ∧
      Read w (separate w.s item what simple) p b () ∧ At w r t b z ∧
      b.index = p.index ∧ Ends p b := by
  obtain ⟨log,stable,held,space⟩ := h.trace room
  have act := Recovery.separated h.real.toAligned held space item what
  dsimp only at act
  rw [h.owned,h.separated] at act
  by_cases same : p.owned = some item.span.start ∨ p.separated = some item.span.start
  · rw [ite_eq_left same] at act
    refine ⟨p,v,act,?_,h,rfl,Ends.refl _⟩
    refine Derives.view ?_
    dsimp only [join]
    rw [ite_eq_left same];exact .value _ _
  rw [ite_eq_right same,←h.real.missed h.le,h.clock,h.standIn] at act
  have m := h.mark item
  by_cases current : (w.s.word p.index).span.start = item.span.start
  · have here := current
    change (w.s.page.word p.index).span.start = item.span.start at current
    rw [ite_eq_left current] at act
    have read := substitute w (marked p item) none
    cases rep : replacement w (marked p item) none with
    | some x =>
      change Recovery.substitute (w.s.missed p.index) p.used none = some x at rep
      rw [rep] at act
      have valid := (m.fill none).2
      have eq : replacement w (marked p item) none = some x := rep
      rw [eq] at valid read
      refine ⟨_,_,act,?_,valid,rfl,⟨le_rfl,mark_step rep,le_rfl,Nat.le_succ _,rfl,rfl,rfl,rfl⟩⟩
      refine Derives.view ?_
      dsimp only [join]
      rw [ite_eq_right same]
      refine Derives.pass ?_
      dsimp only [join]
      rw [ite_eq_left here]
      exact thenDo read (.value _ _)
    | none =>
      have noneAt := rep
      change Recovery.substitute (w.s.missed p.index) p.used none = none at rep
      rw [rep] at act
      rw [noneAt] at read
      obtain ⟨n,get,kept⟩ := act
      simp only [Recovery.reports,h.live,Bool.false_eq_true,ite_false] at kept
      let d := Grammar.report what item.span simple
      have logged : Journal w r t (said (marked p item) d) {Recovery.marked v item with notes := n} :=
        m.toJournal.snoc (msg := d) stable (fun _ _ => .recorded (.plain simple))
          kept (by simp [d,usual]) m.first rfl rfl
      refine ⟨said (marked p item) d,_,get,?_,⟨{m.toCursor with },logged,h.live⟩,rfl,?_⟩
      · refine Derives.view ?_
        dsimp only [join]
        rw [ite_eq_right same]
        refine Derives.pass ?_
        dsimp only [join]
        rw [ite_eq_left here]
        exact thenDo read (.view (.pass (.value _ _)))
      exact ⟨le_rfl,le_rfl,by simp [said,marked],by simp [said,marked],rfl,rfl,rfl,rfl⟩
  have here := current
  change (w.s.page.word p.index).span.start ≠ item.span.start at current
  rw [ite_eq_right current] at act
  obtain ⟨n,get,kept⟩ := act
  simp only [Recovery.reports,h.live,Bool.false_eq_true,ite_false] at kept
  let d := Grammar.report what item.span simple
  have logged : Journal w r t (said (marked p item) d) {Recovery.marked v item with notes := n} :=
    m.toJournal.snoc (msg := d) stable (fun _ _ => .recorded (.plain simple))
      kept (by simp [d,usual]) m.first rfl rfl
  refine ⟨said (marked p item) d,_,get,?_,⟨{m.toCursor with },logged,h.live⟩,rfl,?_⟩
  · refine Derives.view ?_
    dsimp only [join]
    rw [ite_eq_right same]
    refine Derives.pass ?_
    dsimp only [join]
    rw [ite_eq_right here]
    exact .view (.pass (.value _ _))
  exact ⟨le_rfl,le_rfl,by simp [said,marked],by simp [said,marked],rfl,rfl,rfl,rfl⟩

end

end RustM3.Driver
