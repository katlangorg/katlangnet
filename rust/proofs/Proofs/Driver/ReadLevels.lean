import Proofs.Driver.ReplacePatterns
import Proofs.Driver.Progress

/-! Meta is contextual. A same-line starter must follow its exact spelling before a second atom is scheduled. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar Machine patterns

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {z : Reader}

variable {m start : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs ys : List Action}
  {frame : Action}

theorem patternSize (get : t.patterns.val[id.val]? = some vs) :
    raw.Tree.arity t id = .ok (Arena.fresh vs) := by
  simp [raw.Tree.arity,raw.Tree.pattern_list,readAt,get,eqval,Arena.fresh]

def metaBytes := Array.to_slice (Array.make 4#usize [109#u8,101#u8,116#u8,97#u8])

theorem testsMeta (w : SourceFile) (i : Nat) :
    reader.spells w.text (w.s.word i).span metaBytes =
      .ok (w.s.spells (w.s.word i).span "meta") := by
  rw [Recovery.ordinal _ _ _ (situated w i).1 (situated w i).2.1]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,spellsAt w _ _ (situated w i).1 (situated w i).2.1]
  rfl

def asMeta (w : SourceFile) (p : Point) :=
  let a := advancePoint w p
  w.s.spells (w.s.word p.index).span "meta" && w.s.same a.index && beginsPattern (w.s.word a.index).kind

def metaTop (p : Point) (w : SourceFile) (id : raw.Patterns) (vs : Vec raw.Pattern) : Action :=
  .Pattern (.Meta id (Arena.fresh vs) (w.s.word p.index).span)

theorem startMeta (h : Into w r m p id vs) (budget : Allows w m p ys (vs.val.length+23))
    (identToken : (w.s.word p.index).kind = .Identifier) (use' : asMeta w p = true)
    (live : start.input.stopped = false)
    (entry : Invokes w start frame xs m ys (fun y => Parser.identifier_pattern y w.text id)) :
    Steps w.text start (frame::xs) (Machine.take m (w.s.word p.index))
      (.Pattern (.Atom id) :: metaTop p w id vs :: ys) := by
  simp only [asMeta,Bool.and_eq_true] at use'
  obtain ⟨⟨word,same⟩,more⟩ := use'
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := by simp [identToken]
  have next := h.toAt.advance ne
  have room := budget.slots (k := 2) (by omega)
  apply entry.step live
  intro s rest
  obtain ⟨u,put,stack⟩ := Machine.push rest (metaTop p w id vs) (by omega)
  obtain ⟨z,get,done⟩ := Machine.push stack (.Pattern (.Atom id)) (by simp;omega)
  simp only [metaTop] at put
  dsimp only [advancePoint] at same more
  refine ⟨z,done,?_⟩
  have spells := testsMeta w p.index
  unfold metaBytes at spells
  simp [Parser.identifier_pattern,h.toCursor.advance,lift,spells,word,next.line,same,
    next.current,patBegins,more,patternSize h.index,Parser.schedule_pattern,put,get,Machine.take]

end

/-! Level counts delimit the encoded rows and bound the traversal of the actual vector. -/

section

open diagnostics lexer reader Grammar parser signatures

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {a : Point} {v : Reader}

variable {ps qs : List Pat} {x : Pat} {i : Nat}

variable {ns : List Word} {h : Head} {future : List Pat} {start direct nested outer : Bool}
  {id : Usize} {vs : Vec raw.Pattern} {reserve : Nat}

theorem shapeLength (s : Source) (names : List Word) (i : Nat) (ps : List Pat) :
    (rowShape s names i ps).length = ps.length := by
  induction ps generalizing i <;> simp [rowShape, *]

structure LevelDone (s : Source) (ns : List Word) (start direct nested outer : Bool)
    (ps : List Pat) (h : Head) (id : Usize) (qs : List Pat) (h' : Head) : Prop where
  fact : Examined s start (direct || (outer && qs.any matchesCollect))
    (nested || (!outer && qs.any metaBinder)) (ps++qs) h'
  root : h'.root = h.root
  code : ∃ a b, Row (rowShape s ns (id.val-h.root.val+1) qs) a b ∧
    Names.digits h'.shape.symbols.val = Names.digits h.shape.symbols.val ++ (qs.length::a) ∧
    Names.digits h'.shape.coefficients.val = Names.digits h.shape.coefficients.val ++ b

theorem readLevel (cells : Cells (id.val+1) vs.val qs)
    (site : t.patterns.val[id.val]? = some vs)
    (before : h.root.val ≤ id.val) (flag : outer = decide (id = h.root))
    (ok : Examined w.s start direct nested ps h)
    (usable : ∀ x ∈ repair false false qs, guardAt w 0 w.text.val.length x)
    (complete : ns = classOf w.s (ps ++ (repair false false qs ++ future)))
    (space : FitsHead h ps (1+outlay (repair false false qs) + reserve)) :
    ∃ h' u v, Head.level h w.text w.initial.numbers.deref t id = .ok (h',u) ∧ Patch t id u ∧
      u.patterns.val[id.val]? = some v ∧ Cells (id.val+1) v.val (repair false false qs) ∧
      LevelDone w.s ns start direct nested outer ps h id (repair false false qs) h' ∧
      h'.excess = (h.excess || tooMany qs) ∧
      FitsHead h' (ps ++ repair false false qs) reserve := by
  let n := Arena.fresh vs
  have room := space.symbols
  obtain ⟨v,push,eq⟩ := RustM2.push h.shape.symbols n (by omega)
  let k := {h.shape with symbols := v}
  let initial := {h with shape := k}
  have fit : FitsHead initial ps (outlay (repair false false qs) + reserve) := by
    obtain ⟨_,_,_⟩ := space
    constructor
    · omega
    · simp [initial,k,eq];omega
    · change h.shape.coefficients.val.length + _ ≤ Usize.max;omega
  have active : Examined w.s start direct nested ps initial := ok.change h.excess k
  obtain ⟨r,q,pats,rs,step,same,get,sets,rows,done,flagged,paid⟩ :=
    checkCells (h := initial) (prev := []) (count := n) (idx := 0#usize) cells site rfl rfl
      (Arena.index vs) (before.trans (Nat.le_succ _)) flag active usable complete fit
  obtain ⟨a,b,recorded,sy,co⟩ := done.code
  refine ⟨r,q,pats,?_,same,get,sets.symm ▸ rows,⟨done.fact,done.root,a,b,?_,?_,co⟩,?_,paid⟩
  · rw [Head.level,patternSize site,bind_ok,push,bind_ok]
    exact step
  · rw [show id.val-h.root.val+1 = id.val+1-initial.root.val by
      change id.val-h.root.val+1 = id.val+1-h.root.val;omega]
    exact recorded
  · simp [sy,initial,k,eq,Names.digits,n,Arena.index,cells.length,repair_length]
  simpa [initial,excessAfter,tooMany] using flagged

end

/-! The first row records direct parameters. Subsequent rows contribute only nested marks. -/

section

open diagnostics lexer reader Grammar parser signatures

variable {u : raw.Tree} {a : Point} {v : Reader}

variable {ps qs : List Pat} {data : List (List Pat)} {i : Nat}

variable {s : Source} {ns : List Word} {h h' h'' : Head} {start direct nested outer : Bool}
  {idx : Usize}

def onTop (outer : Bool) (data : List (List Pat)) :=
  outer && data.head?.any (fun row => row.any matchesCollect)

def insideMeta (outer : Bool) (data : List (List Pat)) :=
  (if outer then data.tail else data).flatten.any metaBinder

structure ExaminedLevels (s : Source) (names : List Word) (start direct nested outer : Bool)
    (ps : List Pat) (h : Head) (i : Nat) (data : List (List Pat)) (h' : Head) : Prop where
  fact : Examined s start (direct || onTop outer data)
    (nested || insideMeta outer data) (ps++data.flatten) h'
  root : h'.root = h.root
  code : ∃ a b, Matrix (tableShape s names i data) a b ∧
    Names.digits h'.shape.symbols.val = Names.digits h.shape.symbols.val ++ a ∧
    Names.digits h'.shape.coefficients.val = Names.digits h.shape.coefficients.val ++ b

theorem doneLevels (a : Examined s start direct nested ps h) :
    ExaminedLevels s ns start direct nested outer ps h i [] h :=
  ⟨by cases outer <;> simpa [onTop,insideMeta] using a,rfl,[],[],.nil,by simp,by simp⟩

theorem joinLevels
    (first : LevelDone s ns start direct nested outer ps h idx qs h')
    (rest : ExaminedLevels s ns start (direct || (outer && qs.any matchesCollect))
      (nested || (!outer && qs.any metaBinder)) false (ps ++ qs) h'
      (idx.val-h.root.val+1) data h'') :
    ExaminedLevels s ns start direct nested outer ps h (idx.val-h.root.val) (qs::data) h'' := by
  obtain ⟨a,b,c,sy,co⟩ := first.code
  obtain ⟨u,v,d,more,last⟩ := rest.code
  refine ⟨?_,rest.root.trans first.root,_,_,.cons c d,?_,?_⟩
  · cases outer <;> simpa [onTop,insideMeta,Bool.or_assoc] using rest.fact
  · rw [more,sy,shapeLength,List.append_assoc,List.cons_append]
  rw [last,co,List.append_assoc]

end

/-! Only the fresh consecutive interval of a completed head may change. -/

section

open diagnostics lexer reader Grammar parser signatures

variable {t u : raw.Tree} {v : Reader}

variable {ps : List Pat} {data : List (List Pat)} {x : Pat} {i j : Nat}

variable {id : raw.Patterns} {v' : raw.Tree} {vs : Vec raw.Pattern}

/-- An interval of modified lists within the current head. -/
structure Swept (t : raw.Tree) (i : Nat) (u : raw.Tree) : Prop where
  form : u = {t with patterns := u.patterns}
  height : u.patterns.val.length = t.patterns.val.length
  before : ∀ ⦃j : raw.Patterns⦄ ⦃xs⦄, t.patterns.val[j.val]? = some xs →
    j.val < i → u.patterns.val[j.val]? = some xs

theorem Swept.refl (t : raw.Tree) (i : Nat) : Swept t i t :=
  ⟨rfl,rfl,fun _ _ get _ => get⟩

theorem Swept.next (first : Patch t id u) (tail : Swept u (id.val+1) v') :
    Swept t id.val v' := by
  refine ⟨?_,tail.height.trans first.height,?_⟩
  · conv => lhs;rw [tail.form,first.form]
  intro j x get le
  exact tail.before (first.away get (by rintro rfl;omega)) (by omega)

theorem Swept.trans (first : Swept t i u) (tail : Swept u i v') : Swept t i v' := by
  refine ⟨?_,tail.height.trans first.height,fun _ _ get le => tail.before (first.before get le) le⟩
  conv => lhs;rw [tail.form,first.form]

theorem Patch.later (patch : Patch t id u) (levels : Levels t (id.val+1) data) :
    Levels u (id.val+1) data := by
  intro j ps at'
  obtain ⟨v,get,read⟩ := levels at'
  have bound := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp get).choose t.patterns.property
  let k := Usize.ofNatCore (id.val+1+j) (by simp [Usize.max,Usize.numBits] at bound ⊢;omega)
  have size : k.val = id.val+1+j := rfl
  exact ⟨v,patch.away (j := k) get (by intro eq;rw [eq] at size;omega),read⟩

theorem Levels.split (h : Levels t i (ps::data)) :
    ∃ vs, t.patterns.val[i]? = some vs ∧ Cells (i+1) vs.val ps ∧ Levels t (i+1) data := by
  obtain ⟨v,get,read⟩ := h (j := 0) rfl
  refine ⟨v,get,read,?_⟩
  intro j xs here
  rw [show i+1+j = i+(j+1) by omega]
  exact h (j := j+1) here

end

end RustM3.Driver
