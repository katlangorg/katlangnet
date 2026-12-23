import Proofs.Driver.AssignmentHead

/-! A target slot stores only bindings, in encounter order. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.assignments

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v : Reader}

variable {s : Source} {word : Word} {b : Syntax.Arm} {m q : Parser}

variable {next : Items}

open Machine (Steps dispatch)

variable {bs : List raw.Binding} {k : raw.Patterns}

/-- Every slot in a deconstruction head is a binding. Indexing and the
presence of a first and last target are consequences of this layout. -/
def NamesAt (t : raw.Tree) (k : raw.Patterns) (bs : List raw.Binding) : Prop :=
  ∃ vs, t.patterns.val[k.val]? = some vs ∧ vs.val = bs.map raw.Pattern.Bind

theorem NamesAt.more (h : NamesAt t k bs) (later : Extends t u) : NamesAt u k bs := by
  obtain ⟨vs,get,eq⟩ := h
  exact ⟨vs,later.patterns get,eq⟩

theorem Live.appendName (h : Live w r p m)
    (open' : r (.patterns k)) (words : NamesAt m.tree k bs)
    (bound : bs.length ≤ p.index) (b : raw.Binding) :
    ∃ t, raw.Tree.push_pattern m.tree k (.Bind b) = .ok t ∧
      Live w r p {m with tree := t} ∧ Apart (.patterns k) m {m with tree := t} ∧
      NamesAt t k (bs++[b]) ∧ bill {m with tree := t} p = bill m p := by
  obtain ⟨vs,get,eq⟩ := words
  have room : vs.val.length < Usize.max := by
    have := platform
    have := h.light
    rw [eq,List.length_map];omega
  let next := Arena.snoc vs (.Bind b) room
  obtain ⟨after,apart,cost⟩ := changeLevel h open' next
  exact ⟨_,Arena.pushPattern get (.Bind b) room,after,apart,
    ⟨next,changedLevel get,by simp [next,Arena.list,eq]⟩,cost⟩

def assignmentMemory (m : Parser) (v : Reader) (t : raw.Tree) :=
  {m with input := v,tree := t}

def scanTarget (w : SourceFile) (m : Parser) (k : raw.Patterns) := do
  let (b,q) ← Parser.assignment_target m w.text
  let t ← raw.Tree.push_pattern q.tree k (.Bind b)
  Parser.assignment_loop q.input t q.numbers q.declarations q.stack q.result w.text k

def targetResult (m : Parser) (v : Reader) (t : raw.Tree) :=
  Result.ok (v,t,m.numbers,m.declarations,m.stack,m.result)

structure TargetsDone (w : SourceFile) (r : Mask) (m : Parser) (p : Point)
    (k : raw.Patterns) (prior : List raw.Binding)
    (bs : List raw.Binding) (a : Point) (v : Reader) (t : raw.Tree) : Prop
    extends Live w r a (assignmentMemory m v t) where
  toApart : Apart (.patterns k) m (assignmentMemory m v t)
  run : ∀ stack, scanTarget w {m with stack := stack} k =
    targetResult {m with stack := stack} v t
  derivation : Read w (part .targets) p a (bs.map assignmentPat)
  input : ∀ b ∈ bs, insideText w b
  stored : NamesAt t k (prior++bs)
  existsName : bs ≠ []
  moved : Motion p a (3*bs.length)
  tokens : p.index + bs.length ≤ a.index
  endAt : (w.s.word a.index).kind = .Equals
  paid : bill (assignmentMemory m v t) a ≤ bill m p + 3*bs.length

end

/-! The next token alone chooses whether deconstruction continues. -/

section

variable {w : SourceFile} {p a : Point}

variable {ps : List Pat} {x : Pat}

variable {s : Source} {more : List Group} {word : Word} {m : Parser}

open Machine (Steps dispatch)

variable {k : raw.Patterns} {c : Point}

theorem finishTargets (h : Cursor w p m.input) (end' : (w.s.word p.index).kind = .Equals)
    (k : raw.Patterns) (stack : Stack) :
    Parser.assignment_loop m.input m.tree m.numbers m.declarations stack m.result w.text k =
      targetResult {m with stack := stack} m.input m.tree := by
  rw [Parser.assignment_loop]
  simp [h.check,end',targetResult]

theorem nextTargets (h : Cursor w p m.input) (more : (w.s.word p.index).kind = .Comma)
    (k : raw.Patterns) (stack : Stack) :
    Parser.assignment_loop m.input m.tree m.numbers m.declarations stack m.result w.text k =
      scanTarget w {m with stack := stack,input := take w p m.input} k := by
  rw [Parser.assignment_loop]
  simp [h.check,more,h.advance,scanTarget,take];rfl

theorem singleTarget (h : Read w (targetItem w.s) p a x)
    (end' : (w.s.word a.index).kind = .Equals) :
    Read w (part .targets) p a [x] := by
  apply ask
  change Read w (targets w.s) _ _ _
  unfold targets
  apply Read.seq h
  apply Read.seq (look _ _)
  rw [ite_eq_left (show (w.s.word a.index).kind ≠ .Comma by simp [end'])]
  exact .value _ _

theorem twoTargets (h : Read w (targetItem w.s) p a x)
    (more : (w.s.word a.index).kind = .Comma)
    (rest : Read w (part .targets) (advancePoint w a) c ps) :
    Read w (part .targets) p c (x::ps) := by
  apply ask
  change Read w (targets w.s) _ _ _
  unfold targets
  apply Read.seq h
  apply Read.seq (look _ _)
  rw [ite_eq_right (not_not.mpr more)]
  apply Read.seq (eat _ _)
  exact rest.seq (.value _ _)

end

/-! Termination and token accounting for nonempty target lists. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {s : Source} {more : List Group} {word : Word} {b : Syntax.Arm} {m q y : Parser}

variable {next : Items}

open Machine (Steps dispatch)

variable {act : Judgement Items}

variable {id : source.Span}

variable {bs : List raw.Binding} {k : raw.Patterns} {c d : Point}

set_option maxHeartbeats 1300000 in
/-- Every loop iteration consumes at least the identifier. A comma
requires another target by the independent suffix analysis. -/
theorem scanBindings (m : Parser) (p : Point) (prior : List raw.Binding)
    (h : Live w r p m) (room : Space w p (3*(w.s.page.words.length-p.index)))
    (test : Layout.target (w.s.label p.index) = true) (opened : r (.patterns k))
    (words : NamesAt m.tree k prior) (bound : prior.length ≤ p.index) :
    ∃ bs a v t, TargetsDone w r m p k prior bs a v t := by
  obtain ⟨id,_⟩ := bindingWord (roleAt w _) test
  have lt : p.index < w.s.page.words.length := by
    have ne : (w.s.word (nameStart w.s p.index)).kind ≠ .EndOfFile := by simp [id]
    have := Nat.lt_of_not_ge (mt (w.s.page.final _).mpr ne)
    unfold nameStart at this;omega
  obtain ⟨b,z,a,one,read,ok,cost,moved,last,valid⟩ :=
    assignmentWord h.toAt ((Motion.stay _).space room (by omega)) test
  have after := h.reading ok cost.holes cost.assignments
  obtain ⟨u,push,live,apart,targets,charge⟩ := after.appendName opened words (bound.trans moved.le) b
  let q := assignmentMemory m z u
  have base : Apart (.patterns k) m q := ⟨apart.toHolds,apart.tables,apart.families⟩
  have spent : bill q a ≤ bill m p+3 := charge.le.trans (cost.bill m)
  have readOne := fun stack => one {m with stack := stack}
  rcases last with last|⟨more,next⟩
  · refine ⟨[b],a,z,u,live,base,?_,singleTarget read last,by simpa,targets,by simp,cost,moved,last,spent⟩
    intro stack
    have run := finishTargets (m := q) ok.toCursor last k stack
    simp only [q,assignmentMemory] at run
    have act := readOne stack
    dsimp only at act
    simp only [scanTarget,act,push,bind_tc_ok]
    exact run
  have ne : (w.s.word a.index).kind ≠ .EndOfFile := by simp [more]
  let d := advancePoint w a
  let y := assignmentMemory m (take w a z) u
  have adv : d.index = a.index+1 := consumedIndex ne
  have active : Live w r d y := live.next ne
  have forward := cost.trans (Motion.consume w a)
  change Layout.target (w.s.label (a.index+1)) = true at next
  rw [←adv] at next
  obtain ⟨bs,c,v,t,tail⟩ := scanBindings y d (prior++[b]) active
    (forward.space room (by change 3+3*(w.s.page.words.length-d.index) ≤ _;omega))
    next opened targets (by simp;omega)
  have budget := tail.paid
  have also : bill y d = bill q a := rfl
  change Motion p d 3 at forward
  refine ⟨b::bs,c,v,t,tail.toLive,base.trans (y := assignmentMemory m v t)
    ⟨tail.toApart.toHolds,tail.toApart.tables,tail.toApart.families⟩,
    ?_,twoTargets read more tail.derivation,?_,?_,by simp,
    (forward.trans tail.moved).weaken (by simp;omega),?_,tail.endAt,?_⟩
  · intro stack
    have right := nextTargets (m := q) ok.toCursor more k stack
    have visit := right.trans (tail.run stack)
    simp only [q,assignmentMemory] at visit
    have act := readOne stack
    simp only at act
    simp only [scanTarget,act,push,bind_tc_ok]
    exact visit
  · simp [valid];exact tail.input
  · simpa only [List.append_assoc,List.singleton_append] using tail.stored
  · have := tail.tokens
    simp;omega
  · change bill (assignmentMemory m v t) c ≤ _ at budget
    simp;omega
termination_by w.s.page.words.length-p.index
decreasing_by
  change w.s.page.words.length - d.index < w.s.page.words.length - p.index
  omega

end

/-! Target lookup, whole-head source spans and an isolated binder rewrite. -/

section

variable {r : Mask} {t u : raw.Tree} {v : Reader}

variable {b : Syntax.Arm}

open Machine (Steps dispatch)

variable {loc : source.Span}

variable {bs cs : List raw.Binding} {a' : raw.Binding} {k : raw.Patterns}

theorem NamesAt.arity (h : NamesAt t k bs) :
    ∃ n, raw.Tree.arity t k = .ok n ∧ n.val = bs.length := by
  obtain ⟨vs,get,eq⟩ := h
  exact ⟨Arena.fresh vs,by simp [raw.Tree.arity,raw.Tree.pattern_list,readAt,get,Arena.fresh,Slice.len,deref_val],
    by simp [Arena.index,eq]⟩

theorem NamesAt.read (h : NamesAt t k bs) {n : Usize}
    (loc : bs[n.val]? = some a') :
    Tree.binding_at t k n = .ok a' := by
  obtain ⟨vs,get,eq⟩ := h
  have item : vs.val[n.val]? = some (.Bind a') := by simp [eq,loc]
  simp [Tree.binding_at,Fragment.selected get item]

theorem NamesAt.sealed (h : NamesAt t k bs) (free : ¬r (.patterns k)) :
    Saved r t (.level k) (.patterns (bs.map assignmentPat)) := by
  obtain ⟨vs,get,eq⟩ := h
  intro u hold
  apply Reads.level (hold.patterns get free)
  rw [eq]
  clear get eq free
  induction bs with
  | nil => exact .patterns_nil
  | cons _ _ ih => exact .patterns_cons .bind ih

theorem NamesAt.span (h : NamesAt t k bs) (filled : bs ≠ []) :
    ∃ span, Tree.target_span t k = .ok span ∧ targetCover (bs.map assignmentPat) = some span := by
  obtain ⟨n,size,len⟩ := h.arity
  have last : bs[(core.num.Usize.saturating_sub n 1#usize).val]? = some (bs.getLast filled) := by
    rw [sub_val,len,show (1#usize).val = 1 by rfl,←List.getLast?_eq_getElem?]
    exact List.getLast?_eq_some_getLast _
  have finalName := h.read last
  have tail : (bs.map assignmentPat).getLast? = some (assignmentPat (bs.getLast filled)) := by
    rw [List.getLast?_map,List.getLast?_eq_some_getLast filled];rfl
  match bs with
  | [] => contradiction
  | b::rest =>
    have first := h.read (n := 0#usize) (a' := b) rfl
    simp only [Tree.target_span,first,size,lift,bind_ok,finalName,targetCover,tail,List.head?_map,
      List.head?_cons,Option.map_some,assignmentPat]
    cases b.binder <;> simp [Storage.binding,reader.through,across]

theorem NamesAt.rebind (h : NamesAt t k (bs++a'::cs)) {n : Usize} (pos : n.val = bs.length)
    (b : raw.Binding) :
    ∃ u, raw.Tree.rebind t k n b = .ok u ∧ Patch t k u ∧ NamesAt u k (bs++b::cs) := by
  obtain ⟨vs,get,eq⟩ := h
  rw [List.map_append,List.map_cons] at eq
  obtain ⟨u,v,run,patch,at',replaced⟩ := retyped get eq (show n.val = (bs.map raw.Pattern.Bind).length by simp [pos]) b
  exact ⟨u,run,patch,v,at',by simp [replaced]⟩

end

end RustM3.Driver
