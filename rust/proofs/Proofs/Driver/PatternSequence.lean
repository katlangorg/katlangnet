import Proofs.Driver.ReplacePatterns
import Proofs.Driver.Recovery
import Proofs.Driver.Meta

/-! A progressing pattern and its separator fund the rest of the same level. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine patterns

section

variable {w : SourceFile} {r : Mask} {p a : Point} {z : Reader}

variable {m q y : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {item : Pat}
  {ps : List Pat} {b c : Point}

theorem oneList (got : WroteOne w r m p id vs q a item) :
    Wrote w r m p id vs 56 160 q a [item] := by
  refine ⟨got.toLive,got.batch,got.progress,got.filled,got.opensBack,got.depthBack,
    got.productive,got.ordered,?_⟩
  have before := got.paid
  unfold Paid bonus at *
  split <;> split at before <;> omega

theorem listMore (got : WroteOne w r m p id vs q a item)
    (end' : Ends a b) (move : p.index < b.index) (z : Reader) :
    Paid m p {q with input := z} b 56 (pieces [item] + 230) := by
  have price := got.paid
  have last : positionOf a ≤ positionOf b := Nat.add_le_add end'.progress end'.filled
  have first := got.forward
  have strict : positionOf p < positionOf b :=
    Nat.add_lt_add_of_lt_of_le move (got.filled.trans end'.filled)
  have increase : bill q b ≤ bill q a + 1 := by
    have := end'.cost
    simp [bill,end'.holes,end'.assignments];omega
  rw [Paid,billInput]
  unfold Paid bonus at price
  split at price <;> omega

theorem listJoin {as' : Vec raw.Pattern}
    (h : Into w r m p id vs)
    (got : WroteOne w r m p id vs q a item)
    (ok : At w (writable r m q) q.tree b z) (end' : Ends a b) (move : p.index < b.index)
    (get : q.tree.patterns.val[id.val]? = some as')
    (other : Wrote w (writable r m q) {q with input := z} b id as' 56 160 y c ps) :
    Wrote w r m p id vs 56 160 y c (item::ps) := by
  have aux : Batch q id as' y ps := {other.batch with }
  have le : positionOf p < positionOf b :=
    Nat.add_lt_add_of_lt_of_le move (got.filled.trans end'.filled)
  refine ⟨writable.step (q := q) other.toLive,Batch.append h.index got.batch get aux,move.le.trans other.progress,
    got.filled.trans (end'.filled.trans other.filled),other.opensBack.trans (end'.opens.trans got.opensBack),
    other.depthBack.trans (end'.level.trans got.depthBack),fun _ => move.trans_le other.progress,?_,?_⟩
  · have all := got.ordered.right (offset_between w end'.progress ok.limit)
    rw [show item::ps = [item] ++ ps from rfl,InOrder,flat_append]
    exact all.append other.ordered
  apply (listMore got end' move z).trans other.paid le.le other.forward
  rw [pieces_cons,bonus,ite_eq_left (le.trans_le other.forward)]
  omega

end

/-! Comma admission and the missing-comma diagnostic preserve patterns beyond a recovery point. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p a : Point} {z : Reader}

variable {m q : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs : List Action}
  {item : Pat}

def stopPattern (s : Source) (i : Nat) : Bool :=
  !(s.same i) || !beginsPattern (s.word i).kind ||
    ((s.word i).kind == .Star && !Layout.unary (s.word (i+1)).kind)

theorem tailPattern (h : Live w r p m)
    (nc : (w.s.word p.index).kind ≠ .Comma) (s : parser.Stack) :
    dispatch w.text {m with stack := s} (.Pattern (.More id)) =
      if stopPattern w.s p.index then .ok {m with stack := s}
      else (do
        let z ← Reader.unseparated m.input (w.s.word p.index) .UnseparatedPattern
        Parser.pattern_item {m with stack := s,input := z} id) := by
  simp [dispatch,Parser.parse_pattern,h.current,h.line,h.toCursor.next,
    Layout.sameKind,nc,patBegins,Layout.unaryStart,stopPattern]
  split_ifs <;> first | rfl | grind

theorem finishPatterns (h : Live w r p m) (nc : (w.s.word p.index).kind ≠ .Comma)
    (last : stopPattern w.s p.index = true) :
    Steps w.text m (.Pattern (.More id)::xs) m xs := by
  apply Steps.keep h.live
  intro s _
  rw [tailPattern h nc,ite_eq_left last]

theorem morePatterns (h : Live w r p m)
    (room : xs.length+2 ≤ Usize.max)
    (read : ∀ s, dispatch w.text {m with stack := s} (.Pattern (.More id)) =
      Parser.pattern_item {m with stack := s,input := z} id) :
    Steps w.text m (.Pattern (.More id)::xs) {m with input := z} (Fragment.tasks id xs) := by
  apply Steps.single h.live
  intro s rest
  obtain ⟨u,put,stack⟩ := Fragment.schedule (m := {m with stack := s,input := z}) rest id room
  exact ⟨u,stack,(read s).trans put⟩

theorem moreMoves (got : WroteOne w r m p id vs q a item)
    (next : stopPattern w.s a.index = false) : p.index < a.index := by
  by_contra no
  have eq := Nat.le_antisymm got.progress (Nat.le_of_not_gt no)
  simp [stopPattern] at next
  apply no
  apply got.productive
  rw [eq]
  exact beginningLive next.2.1

end

/-! All separators between written patterns and progress to the next atom. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {z : Reader}

variable {m q y : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs : List Action}
  {item : Pat} {ps : List Pat} {b c : Point}

theorem patAgain {i : Nat} (rec' : PatLists w (i+1)) (lo : i ≤ positionOf p)
    (h : Into w r m p id vs) (budget : Allows w m p xs (vs.val.length+56))
    (got : WroteOne w r m p id vs q a item)
    (ok : At w (writable r m q) q.tree b z) (end' : Ends a b) (move : p.index < b.index)
    (read : ∀ s, dispatch w.text {q with stack := s} (.Pattern (.More id)) =
      Parser.pattern_item {q with stack := s,input := z} id) :
    Runs w q b (.Pattern (.More id)::xs)
      (do let more ← part .patterns; pure (item::more)) xs (Wrote w r m p id vs 56 160) := by
  obtain ⟨as',_,get,_⟩ := got.batch.level
  have move' : positionOf p < positionOf b :=
    Nat.add_lt_add_of_lt_of_le move (got.filled.trans end'.filled)
  have pay := listMore got end' move z
  have grant : Allows w {q with input := z} b xs (as'.val.length+56) := by
    apply budget.after pay move'.le ok.limit
    rw [got.batch.length get,List.length_singleton]
    omega
  have into : Into w (writable r m q) {q with input := z} b id as' :=
    ⟨got.reading ok end'.holes end'.assignments,.inl h.slot,get⟩
  apply Runs.earlier _ (morePatterns got.toLive (budget.slots (by omega)) read)
  apply (rec' (toNext lo move') into grant).seq
  intro y c ps done
  exact .done (Steps.refl _ _ _) (.value _ _) (listJoin h got ok end' move get done)

theorem patListsRule {i : Nat} (rec' : PatLists w (i+1)) (atom : PatAtoms w i) :
    PatLists w i := by
  intro r p m xs id vs lo h budget
  have grant : Allows w m p (.Pattern (.More id)::xs) (vs.val.length+24) :=
    budget.small (by simp;omega)
  apply Runs.child
  change Runs _ _ _ _ (Grammar.patterns w.s) _ _
  unfold Grammar.patterns
  apply (atom lo h grant).seq
  intro q a item got
  apply follows (pos _ _)
  dsimp only
  by_cases comma : (w.s.word a.index).kind = .Comma
  · rw [ite_eq_left comma]
    have ne : (w.s.word a.index).kind ≠ .EndOfFile := by simp [comma]
    apply follows (eat _ _)
    apply patAgain rec' lo h budget got (got.toAt.advance ne) (Ends.read _ _)
      (by change p.index < (advancePoint w a).index;rw [consumedIndex ne];have := got.progress;omega)
    intro s
    simp [dispatch,Parser.parse_pattern,got.current,Layout.sameKind,comma,got.toCursor.advance]
  rw [ite_eq_right comma]
  cases stop : stopPattern w.s a.index with
  | true =>
    unfold stopPattern at stop
    rw [ite_eq_left stop]
    exact .done (finishPatterns got.toLive comma stop) (.value _ _) (oneList got)
  | false =>
    have inc := moreMoves got stop
    have reserve : Allows w q a xs 1 :=
      grant.after got.paid got.forward got.limit (by simp [pieces_single];omega)
    obtain ⟨b,z,get,read,ok,same,end'⟩ :=
      got.separator (w.s.word a.index) .UnseparatedPattern (reserve.space le_rfl)
    have no := Bool.eq_false_iff.mp stop
    unfold stopPattern at no
    rw [ite_eq_right no]
    apply follows read
    apply patAgain rec' lo h budget got ok end' (by omega)
    intro s
    rw [tailPattern got.toLive comma,stop,ite_eq_right (by decide : ¬ false = true),get,bind_ok]

end

/-! Well-foundedness of the entire pattern language on a lexed source. -/

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v : Reader}

theorem positionBound (h : Cursor w p v) :
    positionOf p ≤ w.s.page.words.length + 2097153 :=
  Nat.add_le_add h.limit (mark_bound p)

/-- The first coordinate counts consumed significant tokens. The second
counts units through the last substitution, even if a closer is left for
a parent. Pattern dispatch and pattern-list continuation are acyclic at
one position. -/
theorem allPatterns (w : SourceFile) (i : Nat) : PatAtoms w i ∧ PatLists w i := by
  by_cases here : i ≤ w.s.page.words.length + 2097153
  · have next := allPatterns w (i+1)
    have atom := patAtomRule next.1 next.2
    exact ⟨atom,patListsRule next.2 atom⟩
  constructor <;> intro r p m xs id vs lo h _ <;>
    exact False.elim (here (lo.trans (positionBound h.toCursor)))
termination_by w.s.page.words.length + 2097154 - i
decreasing_by omega

end

end RustM3.Driver
