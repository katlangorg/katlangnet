import Proofs.Driver.WritePatterns
import Proofs.Driver.PatternSite
import Proofs.Fragment.Head
import Proofs.Driver.Atoms

/-! Progress and allocation bounds for one pattern and one list. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine patterns

section

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {m q : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs : List Action}
  {ps qs : List Pat} {fee fed : Nat}

def pieces (ps : List Pat) := 5 * (flattened ps).length

theorem pieces_append (ps qs : List Pat) :
    pieces (ps++qs) = pieces ps + pieces qs := by
  simp [pieces,flat_append,Nat.mul_add]

theorem pieces_single (p : Pat) :
    pieces [p] = 5 + 5 * (descendants p).length := by simp [pieces,flattened,Nat.mul_add];omega

theorem pieces_cons (p : Pat) (ps : List Pat) :
    pieces (p::ps) = pieces [p] + pieces ps := pieces_append [p] ps

structure Wrote (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (id : raw.Patterns)
    (vs : Vec raw.Pattern) (fee fed : Nat) (q : Parser) (a : Point) (ps : List Pat) : Prop
    extends Live w (writable r m q) a q where
  batch : Batch m id vs q ps
  progress : p.index ≤ a.index
  filled : mark p.used ≤ mark a.used
  opensBack : a.expected = p.expected
  depthBack : a.nesting = p.nesting
  productive : Grammar.boundary (w.s.word p.index).kind = false → p.index < a.index
  ordered : InOrder w p a ps
  paid : Paid m p q a fee (pieces ps + bonus p a fed)

theorem Wrote.forward (h : Wrote w r m p id vs fee fed q a ps) :
    positionOf p ≤ positionOf a :=
  Nat.add_le_add h.progress h.filled

abbrev WroteOne (w : SourceFile) (r : Mask) (m : Parser) (p : Point)
    (id : raw.Patterns) (vs : Vec raw.Pattern) (q : Parser) (a : Point) (x : Pat) :=
  Wrote w r m p id vs 24 350 q a [x]

structure Into (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (id : raw.Patterns)
    (vs : Vec raw.Pattern) : Prop extends Live w r p m where
  slot : r (.patterns id)
  index : m.tree.patterns.val[id.val]? = some vs

def PatAtoms (w : SourceFile) (i : Nat) :=
  ∀ ⦃r p m xs id vs⦄, i ≤ positionOf p → Into w r m p id vs →
    Allows w m p xs (vs.val.length+24) →
    Runs w m p (.Pattern (.Atom id)::xs) (part .pattern) xs (WroteOne w r m p id vs)

def PatLists (w : SourceFile) (i : Nat) :=
  ∀ ⦃r p m xs id vs⦄, i ≤ positionOf p → Into w r m p id vs →
    Allows w m p xs (vs.val.length+56) →
    Runs w m p (Fragment.tasks id xs) (part .patterns) xs (Wrote w r m p id vs 56 160)

end

/-! A new parameter list reserves one level. Its actual recursive child slots form the immediately following interval. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point}

variable {m q y : Parser} {xs : List Action} {ps : List Pat}

structure NewLevel (w : SourceFile) (r : Mask) (m : Parser) (p : Point)
    (q : Parser) (a : Point) (ps : List Pat) : Prop extends Trip w (writable r m q) m p q a where
  stored : Levels q.tree m.tree.patterns.val.length (ps::restLevels ps)
  size : q.tree.patterns.val.length = m.tree.patterns.val.length+1+(restLevels ps).length
  ordered : InOrder w p a ps
  paid : Paid m p q a 57 (pieces ps)

theorem NewLevel.saved (h : NewLevel w r m p q a ps) (initial : Live w r p m) :
    Saved r q.tree (.level (Arena.fresh m.tree.patterns)) (.patterns ps) := by
  apply Levels.saved
  · rw [Arena.index];exact h.stored
  intro i active
  rw [Arena.index]
  exact initial.ownedSlots _ active

def patternInside (s : Source) (p : Point) (close : Kind) : Judgement (List Pat) :=
  if (s.word p.index).kind = close then pure [] else part .patterns

theorem newLevel {i : Nat} (rec' : PatLists w i) (lo : i ≤ positionOf p)
    (h : Live w r p m) (close : Kind)
    (budget : Allows w m p xs 57) (room : m.tree.patterns.val.length < Usize.max) :
    let k := Arena.fresh m.tree.patterns
    Runs w (longer m room) p
      (if (w.s.word p.index).kind = close then xs else Fragment.tasks k xs)
      (patternInside w.s p close) xs (NewLevel w r m p) := by
  let k := Arena.fresh m.tree.patterns
  let q := longer m room
  have start : q.tree.patterns.val.length = m.tree.patterns.val.length+1 := by
    simp [q,longer,Arena.list]
  obtain ⟨live,base,fresh,get,price⟩ := startLevel h room
  dsimp only [patternInside]
  have atNext : q.tree.patterns.val.length = k.val+1 := by rw [start,Arena.index]
  by_cases nil : (w.s.word p.index).kind = close
  · rw [ite_eq_left nil,ite_eq_left nil]
    apply pureRun
    have top := (Batch.nil (m := q) get).seal atNext
    change Levels _ (Arena.fresh m.tree.patterns).val _ at top
    rw [Arena.index] at top
    exact ⟨⟨writable.single live start,base,le_rfl,le_rfl,rfl,rfl⟩,top,start,.nil le_rfl,
      by simp [Paid,price,pieces,flattened]⟩
  rw [ite_eq_right nil,ite_eq_right nil]
  have grant : Allows w q p xs ((alloc.vec.Vec.new raw.Pattern).val.length+56) := by
    unfold Allows at *
    simp [q,price,alloc.vec.Vec.new];omega
  apply (rec' lo ⟨live,.inr rfl,get⟩ grant).map
  intro y a ps done
  have top := done.batch.seal atNext
  rw [Arena.index] at top
  refine ⟨⟨writable.first done.toLive start,done.batch.toApart.restore base fresh,done.progress,done.filled,
    done.opensBack,done.depthBack⟩,top,?_,done.ordered,?_⟩
  · rw [done.batch.size,start]
  have cost := done.paid
  unfold Paid at *
  omega

end

end RustM3.Driver
