import Proofs.Driver.Atoms
import Proofs.Names.Spelling

/-! Composition of cursor motion and a finite number of reader reports. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine patterns

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v : Reader}

/-- Movement of the reader before any syntax item has been stored. -/
structure Motion (p a : Point) (k : Nat) : Prop where
  progress : p.index ≤ a.index
  filled : mark p.used ≤ mark a.used
  cost : a.notes.length ≤ p.notes.length+k
  opens : a.expected = p.expected
  level : a.nesting = p.nesting
  holes : a.holes = p.holes
  assignments : a.assignments = p.assignments

variable {b : Point} {i j k : Nat} {m : Parser}

theorem Motion.stay (p : Point) : Motion p p 0 :=
  ⟨le_rfl,le_rfl,le_rfl,rfl,rfl,rfl,rfl⟩

theorem Ends.motion (h : Ends p a) : Motion p a 1 :=
  ⟨h.progress,h.filled,h.cost,h.opens,h.level,h.holes,h.assignments⟩

theorem Motion.consume (w : SourceFile) (p : Point) : Motion p (advancePoint w p) 0 :=
  ⟨(Ends.read w p).progress,le_rfl,le_rfl,rfl,rfl,rfl,rfl⟩

theorem Motion.report (p : Point) (d : Message) : Motion p (said p d) 1 :=
  ⟨le_rfl,le_rfl,by simp [said],rfl,rfl,rfl,rfl⟩

theorem Motion.trans (x : Motion p a i) (y : Motion a b j) : Motion p b (i+j) :=
  ⟨x.progress.trans y.progress,x.filled.trans y.filled,
    y.cost.trans (by have := x.cost;omega),y.opens.trans x.opens,y.level.trans x.level,
    y.holes.trans x.holes,y.assignments.trans x.assignments⟩

theorem Motion.weaken (h : Motion p a i) (le : i ≤ j) : Motion p a j :=
  {h with cost := h.cost.trans (Nat.add_le_add_left le _)}

theorem Motion.forward (h : Motion p a i) : positionOf p ≤ positionOf a :=
  Nat.add_le_add h.progress h.filled

theorem Motion.bill (h : Motion p a i) (m : Parser) : Driver.bill m a ≤ Driver.bill m p+i := by
  have := h.cost
  simp [Driver.bill,h.holes,h.assignments];omega

theorem Motion.space (h : Motion p a i) (budget : Space w p j) (enough : i+k ≤ j) :
    Space w a k := by
  have := h.cost
  unfold Space at *;omega

theorem Motion.trip (h : Motion p a i) (live : Live w r p m)
    (after : At w r m.tree a v) : Trip w r m p {m with input := v} a :=
  ⟨live.reading after h.holes h.assignments,{(Base.refl m) with },h.progress,h.filled,h.opens,h.level⟩

end

/-! Binding names use ordinal UTF-16 spelling. Reserved load reports retain the first source offset and do not damage a clause head. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

theorem spellingAt (w : SourceFile) (s : source.Span) :
    w.s.spelling s = unitsAt w.text s := by
  simp [Source.spelling,w.start.location.units,unitsAt,List.drop_take]

theorem spellsAt (w : SourceFile) (s : source.Span) (word : String)
    (ord : s.start.val ≤ s.end.val) (bound : s.end.val ≤ w.text.val.length) :
    w.s.spells s word = true ↔ Names.digits (unitsAt w.text s) = Names.digits (Encoding.units word) := by
  rw [Source.spells,spellingAt,decide_eq_true_iff,w.start.location.units]
  simp only [ord,bound,true_and]
  exact ⟨congrArg Names.digits,Names.digits_inj⟩

theorem At.binding (h : At w r t p v) (space : Space w p) (s : source.Span)
    (ord : s.start.val ≤ s.end.val) (bound : s.end.val ≤ w.text.val.length) :
    ∃ a z, Reader.binding v w.text s = .ok z ∧ Read w (Grammar.binding w.s s) p a () ∧
      At w r t a z ∧ Ends p a ∧ a.index = p.index := by
  obtain ⟨log,stable,held,room⟩ := h.trace space
  have check := Recovery.binding held room w.text s ord bound
  have eq : w.s.spells s "load" = true ↔
      (unitsAt w.text s).map UScalar.val = [108,111,97,100] := spellsAt w s "load" ord bound
  unfold Grammar.binding
  split
  next yes =>
    rw [ite_eq_left (eq.mp yes)] at check
    obtain ⟨n,step,kept⟩ := check
    let a := {p with reserved := p.reserved.or (some s.start)}
    let b := said a (Grammar.report .ReservedLoad s)
    let z := {Recovery.reserve v s with notes := n,reserved := Layout.inc v.reserved}
    have order : v.reserved.val < Usize.max := by
      rw [h.count]
      have := List.countP_le_length (p := reserved) (l := p.notes)
      unfold Space at space;omega
    refine ⟨b,z,step,.view (.pass (.view (.pass (.value _ _)))),
      ⟨{h.toCursor with },?_,h.live⟩,⟨le_rfl,le_rfl,?_,?_,rfl,rfl,rfl,rfl⟩,rfl⟩
    · simp only [Recovery.reports,h.live,Bool.false_eq_true,ite_false] at kept
      exact h.toJournal.snoc (msg := Grammar.report .ReservedLoad s) stable
        (fun _ _ => .recorded (.plain (p := .ReservedLoad) trivial)) kept (Layout.inc_val _ order)
        (by simp [b,a,said,z,Recovery.reserve,h.first]) rfl rfl
    · simp [b,a,said]
    simp [b,a,said]
  next no =>
    rw [ite_eq_right (mt eq.mpr no)] at check
    exact ⟨p,v,check,.value _ _,h,.refl _,rfl⟩

end

end RustM3.Driver
