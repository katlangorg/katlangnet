import Proofs.Driver.NumberKeys
import Proofs.Driver.Operands
import Proofs.Driver.PatternScope
import Proofs.Driver.Progress
import Proofs.Fragment.Collectors

/-! Concatenating the item facts and key streams preserves the summary of the entire row. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar parser signatures

variable {u : raw.Tree} {a : Point} {v z : Reader}

variable {ps qs : List Pat} {x : Pat} {i : Nat}

variable {s : Source} {ns : List Word} {h h' h'' : Head} {start direct nested outer : Bool}
  {seen : Bool}

structure Received (s : Source) (ns : List Word) (start direct nested outer : Bool)
    (ps : List Pat) (h : Head) (i : Nat) (qs : List Pat) (h' : Head) : Prop where
  fact : Examined s start (direct || (outer && qs.any matchesCollect))
    (nested || (!outer && qs.any metaBinder)) (ps++qs) h'
  root : h'.root = h.root
  code : ∃ a b, Row (rowShape s ns i qs) a b ∧
    Names.digits h'.shape.symbols.val = Names.digits h.shape.symbols.val ++ a ∧
    Names.digits h'.shape.coefficients.val = Names.digits h.shape.coefficients.val ++ b

theorem receivedNone (e : Examined s start direct nested ps h) :
    Received s ns start direct nested outer ps h i [] h :=
  ⟨by simpa using e,rfl,[],[],.nil,by simp,by simp⟩

theorem receivedMore (x : Pat) (flag : Bool)
    (now : Contribution s ns start direct nested outer ps {h with excess := flag} i x h')
    (later : Received s ns start (direct || (outer && matchesCollect x))
      (nested || (!outer && metaBinder x)) outer (ps++[x]) h' (i+(sublevels x).length) qs h'') :
    Received s ns start direct nested outer ps h i (x::qs) h'' := by
  obtain ⟨a,b,c,sy,co,_⟩ := now.code
  obtain ⟨u,v,d,more,last⟩ := later.code
  refine ⟨?_,later.root.trans now.root,_,_,.cons c d,?_,?_⟩
  · have eq (k m y z : Bool) : ((m || (k && y)) || (k && z)) = (m || (k && (y || z))) := by
      cases k <;> simp [Bool.or_assoc]
    simpa only [List.append_assoc,List.singleton_append,List.any_cons,eq] using later.fact
  · rw [more,sy,List.append_assoc]
  rw [last,co,List.append_assoc]

def excessAfter (seen : Bool) (qs : List Pat) :=
  decide (1 < (if seen then 1 else 0)+qs.countP matchesCollect)

theorem excessiveStep (seen : Bool) (x : Pat) (xs : List Pat) :
    excessAfter seen (x::xs) =
      (seen && matchesCollect x || excessAfter (seen || matchesCollect x) xs) := by
  unfold excessAfter
  cases seen <;> cases test : matchesCollect x <;>
    simp [test]

end

/-! Frame sharing for the generated subhandlers, preserving the caller's exact suffix. -/

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point}

variable {m q y : Parser} {xs ys : List Action} {b : Point}

/-- A single dispatch has reached a handler with a specific stack
suffix. This allows subhandlers of Unary, Postfix and Scope to share
reduction rules without an extra machine instruction. -/
def Invokes (w : SourceFile) (m : Parser) (frame : Action) (xs : List Action)
    (q : Parser) (ys : List Action) (op : Handler) :=
  ∀ s, Pending s xs → ∃ t, Pending t ys ∧ dispatch w.text {m with stack := s} frame =
    op {q with stack := t}

variable {op next : Handler} {frame : Action} {zs : List Action}

theorem Applies.invoke (h : Applies w m frame op) : Invokes w m frame xs m xs op :=
  fun s rest => ⟨s,rest,h s⟩

theorem Invokes.change (h : Invokes w m frame xs q ys op)
    (step : ∀ t, op {q with stack := t} = next {y with stack := t}) :
    Invokes w m frame xs y ys next := by
  intro s rest
  obtain ⟨t,stack,eq⟩ := h s rest
  exact ⟨t,stack,eq.trans (step t)⟩

theorem Invokes.step (h : Invokes w m frame xs q ys op) (live : m.input.stopped = false)
    (step : ∀ s, Pending s ys → ∃ t, Pending t zs ∧ op {q with stack := s} = .ok {y with stack := t}) :
    Steps w.text m (frame::xs) y zs := by
  apply Steps.single live
  intro s rest
  obtain ⟨t,stack,eq⟩ := h s rest
  obtain ⟨u,last,end'⟩ := step t stack
  exact ⟨u,last,eq.trans end'⟩

theorem Invokes.keep (h : Invokes w m frame xs q ys op) (live : m.input.stopped = false)
    (step : ∀ t, op {q with stack := t} = .ok {y with stack := t}) :
    Steps w.text m (frame::xs) y ys :=
  h.step live fun t stack => ⟨t,stack,step t⟩

theorem Invokes.finish (h : Invokes w m frame xs q ys op) (live : m.input.stopped = false)
    (act : Step) (size : ys.length < Usize.max)
    (step : ∀ t, op {q with stack := t} = Parser.expression {y with stack := t} act) :
    Steps w.text m (frame::xs) y (.Expr act::ys) := by
  apply h.step live
  intro s stack
  obtain ⟨t,put,ok⟩ := Machine.push stack (.Expr act) size
  exact ⟨t,ok,by rw [step];simp [Parser.expression,put]⟩

theorem Makes.invoked {fee fed ch wt : Nat} {rule : Judgement Term}
    (made : Makes w r q p op rule ch wt) (live : m.input.stopped = false)
    (h : Invokes w m frame xs q ys op) (budget : ch+wt ≤ fee) :
    Runs w m p (frame :: xs) rule ys (ResultOf w r q p fee fed) := by
  cases made with
  | made step read trip ready pos cost mass =>
    refine .done (h.keep live step) read ⟨trip,ready,?_⟩
    simp [Paid,bonus,pos];omega
  | @stop y b step quit halted nums =>
    exact .halt (h.keep (y := y) live step) quit halted nums

end

/-! One pattern frame consumes a unit of nesting and releases it on return. -/

section

open diagnostics lexer reader Grammar Machine patterns

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point}

variable {m q start : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs ys : List Action}
  {item : Pat} {frame : Action} {rule : Judgement Pat} {act : Handler}

def PatRun (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (id : raw.Patterns)
    (vs : Vec raw.Pattern) (ys : List Action) (rule : Judgement Pat) (act : Handler) :=
  ∀ ⦃start : Parser⦄ ⦃frame xs⦄, start.input.stopped = false → Invokes w start frame xs m ys act →
    Runs w start p (frame :: xs) rule ys (WroteOne w r m p id vs)

theorem PatRun.via {next : Handler} (result : PatRun w r m p id vs ys rule next)
    (change : ∀ s, act {m with stack := s} = next {m with stack := s}) :
    PatRun w r m p id vs ys rule act :=
  fun _ _ _ h entry => result h (entry.change change)

theorem exitPattern (h : Live w r p m)
    (done : Wrote w r (enterOne m) (nested p) id vs 24 350 q a [item]) :
    WroteOne w r m p id vs {q with input := Recovery.over q.input 1#usize} (restore p a) item := by
  have level : a.nesting = p.nesting+1 := done.depthBack
  have opens : a.expected = p.expected := done.opensBack
  have enough := h.covered
  have reset := done.toAt.exit 1#usize (by simp [level,opens];omega)
  have eq : raised a (1#usize).val = restore p a := by simp [raised,restore,level,opens]
  rw [eq] at reset
  exact ⟨done.toLive.reading reset rfl rfl,⟨{done.batch.toApart with },done.batch.level,done.batch.size,done.batch.stored⟩,
    done.progress,done.filled,rfl,rfl,done.productive,done.ordered,done.paid⟩

theorem weightedPattern (h : Into w r m p id vs) (budget : Allows w m p xs (vs.val.length+24))
    (normal : Into w r (enterOne m) (nested p) id vs →
      PatRun w r (enterOne m) (nested p) id vs (.Exit::xs) rule
        (fun a => Parser.atom a w.text id)) :
    Runs w m p (.Pattern (.Atom id) :: xs) (weighted w.s 1 none rule) xs (WroteOne w r m p id vs) := by
  unfold weighted
  apply Runs.inspect
  dsimp only [join]
  by_cases high : p.nesting+1 > w.s.budget
  · rw [ite_eq_left high]
    obtain ⟨n,get,halted⟩ := h.deep 1#usize (by simpa using high) (budget.space (by omega))
    exact .halt (Steps.keep (q := {m with input := {m.input with notes := n,stopped := true}}) h.live (fun s _ => by
      simp [dispatch,Parser.parse_pattern,get])) (failOn w _ _ _) halted h.numbers
  rw [ite_eq_right high]
  apply Runs.pass
  have fits := Nat.le_of_not_gt high
  have invoke : Invokes w m (.Pattern (.Atom id)) xs (enterOne m) (.Exit::xs)
      (fun a => Parser.atom a w.text id) := by
    intro s stack
    obtain ⟨t,put,rest⟩ := Machine.push stack .Exit (budget.slots (k := 1) (by omega))
    have step := (h.toAt.enter 1#usize (by simpa using fits)).1
    exact ⟨t,rest,by simp [dispatch,Parser.parse_pattern,step,put,enterOne]⟩
  apply (normal ⟨h.downOne fits,h.slot,h.index⟩ h.live invoke).seq
  intro q a item done
  exact .done (Machine.exit done.live) (.view (.pass (.value _ _))) (exitPattern h.toLive done)

end

/-! Direct patterns store one cell and preserve all other pattern lists. -/

section

open diagnostics lexer reader Grammar Machine patterns

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v : Reader}

variable {m start : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs ys : List Action}
  {x : raw.Pattern} {item : Pat} {frame : Action} {rule : Judgement Pat} {act : Handler}

theorem putPlain (h : Into w r m p id vs) (room : vs.val.length < Usize.max)
    (value : Label m.tree.patterns.val.length x item) (leaf : sublevels item = [])
    (short : descendants item = [])
    (location : guardAt w (offset w p.index) (offset w a.index) item)
    (motion : Motion p a 6) (advance : Grammar.boundary (w.s.word p.index).kind = false → p.index < a.index)
    (after : At w r m.tree a v) :
    ∃ t, raw.Tree.push_pattern m.tree id x = .ok t ∧
      WroteOne w r m p id vs {m with input := v,tree := t} a item := by
  obtain ⟨t,put,done,batch,cost⟩ := putLeaf (motion.trip h.toLive after).toLive h.slot h.index room value leaf
  refine ⟨t,put,untouchedLevels done (by rw [batch.size];simp [restLevels,leaf]),⟨{batch.toApart with },batch.level,batch.size,batch.stored⟩,motion.progress,motion.filled,motion.opens,motion.level,advance,
    inOrderOne motion.progress after.limit location short,?_⟩
  have bound := motion.bill m
  change bill {m with input := v,tree := t} a = bill m a at cost
  rw [Paid,cost,pieces_single,short,List.length_nil]
  unfold bonus
  split <;> omega

theorem plainPat (h : Into w r m p id vs) (room : vs.val.length < Usize.max)
    (value : Label m.tree.patterns.val.length x item) (leaf : sublevels item = [])
    (short : descendants item = [])
    (location : guardAt w (offset w p.index) (offset w a.index) item)
    (motion : Motion p a 6) (advance : p.index < a.index)
    (after : At w r m.tree a v)
    (read : Read w rule p a item)
    (step : ∀ t, raw.Tree.push_pattern m.tree id x = .ok t → ∀ s,
      act {m with stack := s} = .ok {m with stack := s,input := v,tree := t}) :
    PatRun w r m p id vs ys rule act := by
  intro start frame xs live entry
  obtain ⟨t,put,wrote⟩ := putPlain h room value leaf short location motion (fun _ => advance) after
  exact .done (entry.keep live (step t put)) read wrote

theorem Into.room {fee : Nat} (budget : Allows w m p xs (vs.val.length+fee)) (price : 0 < fee) :
    vs.val.length < Usize.max := by unfold Allows at budget;omega

end

/-! Pattern literals retain exact numeric indices, source extents and string contents. -/

section

open diagnostics lexer reader Grammar Machine patterns

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point}

variable {m : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {ys : List Action} {item : Pat}

def InnerPat (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (id : raw.Patterns)
    (vs : Vec raw.Pattern) (ys : List Action) :=
  PatRun w r m p id vs ys (bodyPat w.s (w.s.word p.index)) (fun a => Parser.atom a w.text id)

theorem consumedIndex (ne : (w.s.word p.index).kind ≠ .EndOfFile) :
    (advancePoint w p).index = p.index+1 := by simp [advancePoint,Point.advance,ne]

theorem literalPattern (h : Into w r m p id vs) (room : vs.val.length < Usize.max)
    (k : (w.s.word p.index).kind = .Number ∨ (w.s.word p.index).kind = .StringLiteral ∨
      (w.s.word p.index).kind = .KeywordTrue ∨ (w.s.word p.index).kind = .KeywordFalse) :
    InnerPat w r m p id vs ys := by
  have ne : (w.s.word p.index).kind ≠ .EndOfFile := by rcases k with k|k|k|k <;> simp [k]
  have progress : p.index < (advancePoint w p).index := by rw [consumedIndex ne];omega
  have motion := (Motion.consume w p).weaken (by decide : 0 ≤ 6)
  have after := h.toAt.advance ne
  let loc := (w.s.word p.index).span
  unfold InnerPat
  rcases k with k|k|k
  · obtain ⟨n,data,small⟩ := (valid w p.index).1 k
    apply plainPat (item := .num false n.val loc) h room
      (Label.number (i := n)) rfl rfl small motion progress after
    · simp only [bodyPat,k]
      apply Read.seq (eat _ _)
      simp [numeric,data]
      exact .value _ _
    intro t put s
    simp [Parser.atom,h.current,k,h.toCursor.advance,patterns.number,data,
      core.option.Option.is_some,loc,put]
  · obtain ⟨s,data⟩ := (valid w p.index).2 k
    apply plainPat (item := .string s loc) h room (Label.text (txt := s)) rfl rfl
      (contentRange w progress after.limit k data) motion progress after
    · simp [bodyPat,k,data,loc]
      exact .view (.pass (.value _ _))
    intro t put stack
    simp [Parser.atom,h.current,k,h.toCursor.advance,data,loc,put]
  let b := ((w.s.word p.index).kind == .KeywordTrue)
  apply plainPat (item := .boolean b loc) h room (Label.boolean (b := b)) rfl rfl
    trivial motion progress after
  · rcases k with k|k <;> simp [bodyPat,k,b,loc] <;> exact .view (.pass (.value _ _))
  intro t put stack
  have no : (Kind.KeywordFalse == Kind.KeywordTrue) = false := rfl
  rcases k with k|k <;> simp [b,k,loc,no] at put <;>
    simp [Parser.atom,h.current,k,h.toCursor.advance,Layout.sameKind,put]

end

/-! Contextual meta reclassifies only a plain fixed binder. The rewritten cell remains in its exact slot. -/

section

open diagnostics lexer reader Grammar Machine patterns

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v : Reader}

variable {m q y : Parser} {id : raw.Patterns} {vs : Vec raw.Pattern} {xs : List Action}
  {x : raw.Pattern} {item : Pat} {loc : source.Span}

theorem oneCell {i : Nat} {xs : List raw.Pattern} (cells : Cells i xs [item]) :
    ∃ x, xs = [x] ∧ Label i x item := by
  cases cells with
  | cons head more =>
    cases more
    exact ⟨_,rfl,head⟩

theorem batchOne (batch : Batch m id vs q [item]) :
    ∃ v x, q.tree.patterns.val[id.val]? = some v ∧ v.val = vs.val ++ [x] ∧
      Label m.tree.patterns.val.length x item ∧ v.val[(Arena.fresh vs).val]? = some x := by
  obtain ⟨v,xs,get,list,cells⟩ := batch.level
  obtain ⟨x,rfl,label⟩ := oneCell cells
  exact ⟨v,x,get,list,label,by simp [list,Arena.index]⟩

theorem fixedShape {i : Nat} (h : Label i x (.bind loc .fixed)) :
    x = .Bind ⟨loc,.Fixed⟩ := by
  cases x with
  | Bind b =>
    cases b with
    | mk id form => cases form <;> cases h;rfl
  | _ => cases h

theorem metaOrder (h : InOrder w p a [.bind loc .fixed]) :
    InOrder w p a [.bind loc .metaRef] := by
  change Trail _ _ _ [_] at h
  cases h with
  | cons le check tail => exact .cons le check tail

theorem setLast {α : Type} (xs : List α) (x y : α) : (xs++[x]).set xs.length y = xs++[y] := by
  induction xs <;> simp [*]

theorem promoteFixed (h : WroteOne w r m p id vs q a (.bind loc .fixed))
    (active : r (.patterns id)) (keyword : source.Span) :
    ∃ t, Steps w.text q (.Pattern (.Meta id (Arena.fresh vs) keyword)::xs) {q with tree := t} xs ∧
      WroteOne w r m p id vs {q with tree := t} a (.bind loc .metaRef) := by
  obtain ⟨v,x,get,list,label,last⟩ := batchOne h.batch
  obtain rfl := fixedShape label
  let b : raw.Binding := ⟨loc,.Meta⟩
  let val := write v (Arena.fresh vs) (.Bind b)
  obtain ⟨live,apart,price⟩ := changeLevel h.toLive (.inl active) val
  have item : val.val = vs.val ++ [.Bind b] := by
    unfold val
    rw [write_val,list,Arena.index,setLast]
  refine ⟨_,Steps.keep h.live ?_,?_,⟨h.batch.toApart.trans apart,
    ⟨val,[.Bind b],changedLevel get,item,.cons (.bind (b := b)) .nil⟩,?_,Levels.nil _ _⟩,
    h.progress,h.filled,h.opensBack,h.depthBack,h.productive,metaOrder h.ordered,?_⟩
  · intro s _
    have rebound := Fragment.rebind get last b
    simp [dispatch,Parser.parse_pattern,Fragment.selected get last,rebound,b,val,
      Fragment.replaceBinding,Fragment.withParams,setLevel]
  · apply live.restrict
    rintro k (old|⟨j,rfl,lo,hi⟩)
    · exact .inl old
    rw [setLevel_size] at hi
    exact .inr ⟨j,rfl,lo,hi⟩
  · rw [setLevel_size];exact h.batch.size
  rw [Paid,price]
  exact h.paid

end

end RustM3.Driver
