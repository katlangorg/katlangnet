import Proofs.Driver.OpenNormalize

/-! The forward and reverse loops consume exactly the consecutive outer member edges. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.opens

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point}

variable {m q : Parser} {e : Term} {f : Syntax.Form} {n target : raw.Node} {path : Vec raw.Node}
  {id : source.Span} {site : Syntax.Site}

variable {args : Option (List Term)} {recv fb : raw.Node}

theorem canReduce (w : SourceFile) (e : Term) : CanReduce w e := by
  induction e using dotSteps.induct with
  | case1 recv id args fb site ih => exact reduceDot ih _ _ _ _
  | case2 e notDot =>
    intro r p m path n h saved _ slack _
    obtain ⟨f,s⟩ := e
    apply nonDot h saved _ (slack.room (pathPositive _))
    intro recv id args fb eq
    subst f
    exact notDot _ _ _ _ _ rfl

theorem normalize (h : Live w r p m)
    (saved : Saved r m.tree (.node n) (.term e)) (small : Bounded e)
    (slack : Slack w m p (amount e + 512)) :
    let pair := normalized (locAt w p) e
    ∃ q target, (∀ stack, Parser.normalize_open {m with stack := stack} n =
      .ok (target,{q with stack := stack})) ∧
      Live w r (logged p pair.1) q ∧ Base m q ∧
      Saved r q.tree (.node target) (.term pair.2) ∧
      bill q (logged p pair.1) + amount pair.2 ≤ bill m p + amount e + 512 := by
  have limit := small.limit.2
  obtain ⟨q,target,path,done,price⟩ := canReduce w e (path := alloc.vec.Vec.new _)
    h saved small (slack.still (by unfold pathCost;omega)) (by simpa using limit)
  refine ⟨q,target,?_,done.toLive,done.toBase,done.saved,by omega⟩
  intro t
  change advancePath _ _ _ = _
  rw [done.run,Parser.normalize_open_loop1]
  have zero : Arena.fresh (alloc.vec.Vec.new raw.Node) = 0#usize :=
    UScalar.eq_of_val_eq (by simp [Arena.index])
  simp [zero]

end

/-! Target checking walks to the receiver beneath argumentless member edges. -/

section

variable {w : SourceFile} {r : Mask} {a : Point}

variable {x : Pat}

variable {m y : Parser} {e : Term} {f : Syntax.Form} {n target : raw.Node} {path : Vec raw.Node}
  {id : source.Span} {site : Syntax.Site}

variable {recv fb : raw.Node} {arg : Option raw.Bundle} {span written : Option source.Span}
  {d : Usize}

/-- Check only the leftmost receiver of an argumentless path, including
a base exposed by marker recovery. -/
theorem firstTarget (m : Parser)
    (saved : Saved r m.tree (.node n) (.term e)) :
    ∃ node, Saved r m.tree (.node node) (.term (leftmost e)) ∧
      ∀ stack, Parser.check_target_loop {m with stack := stack} n =
        .ok (m.input,m.tree,m.numbers,m.declarations,stack,m.result,node) := by
  induction e using leftmost.induct generalizing n with
  | case1 recv id fb site ih =>
    obtain ⟨x,arg,y,span,written,d,hit,_,test,receiver,_⟩ := dotParts saved
    have none' : arg = none := by cases arg <;> first | rfl | contradiction
    subst arg
    obtain ⟨node,left,step⟩ := ih receiver
    refine ⟨node,by rw [leftmost];exact left,?_⟩
    intro stack
    rw [Parser.check_target_loop,hit,bind_ok]
    simpa using step stack
  | case2 e notEmpty =>
    have eq : leftmost e = e := by rw [leftmost.eq_def];split <;> grind
    refine ⟨n,by rw [eq];exact saved,?_⟩
    intro stack
    obtain ⟨f,s⟩ := e
    obtain ⟨⟨form,span,written,d⟩,hit,_,read⟩ := saved.cell
    dsimp only at read
    rw [Parser.check_target_loop,hit,bind_ok]
    cases read.read <;> try rfl
    cases ‹Reads _ (.optional _) (.optional _)› with
    | absent => exact (notEmpty _ _ _ _ rfl).elim
    | present _ => rfl

def testStart (w : SourceFile) (m : Parser) (n : raw.Node) (e : Term) : Result Parser :=
  match e.form with
  | .capture _ => Parser.open_error m .CapturedOpen n
  | .resolve _ | .block _ => .ok m
  | _ => if isLoad w.s e then .ok m else Parser.open_error m (.BadOpen n) n

set_option maxHeartbeats 1600000 in
theorem testFirst (m : Parser)
    (h : Saved r m.tree (.node target) (.term e))
    (loop : Parser.check_target_loop m n =
      .ok (m.input,m.tree,m.numbers,m.declarations,m.stack,m.result,target))
    (w : SourceFile) : Parser.check_target m w.text n = testStart w m target e := by
  have load := recognizeLoad (m := m) h.read w
  obtain ⟨f,s⟩ := e
  obtain ⟨⟨form,span,written,d⟩,hit,_,read⟩ := h.cell
  dsimp only at read
  simp only [Parser.check_target,loop,bind_ok]
  cases m
  cases read.read <;> simp [testStart,hit,load,Syntax.Expression.form]

end

/-! Only a permitted load, resolve or block passes the open-form check. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {m : Parser} {e : Term} {f : Syntax.Form} {n target : raw.Node} {loc : source.Span}
  {site : Syntax.Site} {ms : List Message}

def targetErrors (s : Source) (loc : source.Span) (a : Term) : List Message :=
  match a.form with
  | .capture _ => [complain loc a .CapturedOpen]
  | .resolve _ | .block _ => []
  | _ => if isLoad s a then []
    else [⟨.badOpen a,some (a.site.extent.getD loc),.Error⟩]

theorem checkFirst (h : Live w r p m)
    (saved : Saved r m.tree (.node n) (.term e)) (space : Space w p) :
    let ms := targetErrors w.s (locAt w p) e
    ∃ z, (∀ stack, testStart w {m with stack := stack} n e =
      .ok {m with input := z,stack := stack}) ∧ Live w r (logged p ms) {m with input := z} ∧
      ms.length ≤ 1 := by
  obtain ⟨f,s⟩ := e
  have bad : ∃ z, (∀ stack, Parser.open_error {m with stack := stack} (.BadOpen n) n =
      .ok {m with input := z,stack := stack}) ∧ Live w r
        (logged p [⟨.badOpen (.mk f s),some (s.extent.getD (locAt w p)),.Error⟩]) {m with input := z} :=
    noteTarget h saved space (why := .BadOpen n) (fun _ hold => .bad (saved hold)) rfl
  have capture := noteTarget h saved space (why := .CapturedOpen) (detail := .simple .CapturedOpen (by trivial))
    (fun _ _ => .plain (by trivial)) rfl
  have empty : Live w r (logged p []) m := by simpa [logged] using h
  obtain ⟨z,run,ok⟩ := bad
  obtain ⟨v,step,valid⟩ := capture
  cases f <;> first
    | exact ⟨m.input,fun _ => rfl,empty,Nat.zero_le _⟩
    | exact ⟨v,step,valid,le_rfl⟩
    | (simp only [testStart,targetErrors,Syntax.Expression.form]
       split <;> first
         | exact ⟨m.input,fun _ => rfl,empty,Nat.zero_le _⟩
         | exact ⟨z,run,ok,le_rfl⟩)

theorem checkOpenTarget (h : Live w r p m)
    (saved : Saved r m.tree (.node n) (.term e)) (space : Space w p) :
    let ms := checkTarget w.s (locAt w p) e
    ∃ z, (∀ stack, Parser.check_target {m with stack := stack} w.text n =
      .ok {m with input := z,stack := stack}) ∧ Live w r (logged p ms) {m with input := z} ∧
      ms.length ≤ 1 := by
  obtain ⟨target,valid,loop⟩ := firstTarget m saved
  obtain ⟨z,step,active,size⟩ := checkFirst h valid space
  refine ⟨z,?_,active,size⟩
  intro t
  exact (testFirst {m with stack := t} valid (loop t) w).trans (step t)

end

/-! Safe consecutive access to a suffix of a stored item vector. -/

section

variable {r : Mask} {t u : raw.Tree} {v : Reader}

variable {data : List (List Pat)} {x : Pat} {i j : Nat}

variable {e : Term} {es os : List Term} {n : raw.Node}

variable {src : raw.Bundle} {k : Usize} {ns : List raw.Node}

theorem rowMember (read : Reads t (.nodes ns) (.rows es)) (mem : es[i]? = some e) :
    ∃ n, ns[i]? = some n ∧ Reads t (.node n) (.term e) := by
  have found := Depth.item (Depth.nodePairs read) mem
  exact found

structure Scanning (r : Mask) (t : raw.Tree) (src : raw.Bundle) (k : Usize)
    (es : List Term) : Prop where
  open' : ∃ v, t.bundles.val[src.val]? = some v ∧ v.val.length = k.val + es.length ∧
    ∀ j e, es[j]? = some e → ∃ n, v.val[k.val + j]? = some n ∧ Saved r t (.node n) (.term e)

theorem WrittenItems.scan (h : WrittenItems r t src (os++es))
    (index : k.val = os.length) : Scanning r t src k es := by
  obtain ⟨v,pos,read⟩ := h
  refine ⟨v,pos,by rw [items_equal read.read,List.length_append,index],?_⟩
  intro j e mem
  have item : (os++es)[k.val+j]? = some e := by
    rw [index,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,mem]
  obtain ⟨n,here,_⟩ := rowMember read.read item
  refine ⟨n,here,?_⟩
  intro u hold
  obtain ⟨_,at',hit⟩ := rowMember (read hold) item
  rw [here] at at';cases at';exact hit

theorem Scanning.done (h : Scanning r t src k []) :
    raw.Tree.item t src k = .ok none := by
  obtain ⟨v,pos,size,_⟩ := h.open'
  have data : Fragment.Fields t src v.val := ⟨v,pos,rfl⟩
  rw [data.item,List.getElem?_eq_none (by simp [size])]

theorem Scanning.read (h : Scanning r t src k (e::es)) :
    ∃ n, raw.Tree.item t src k = .ok (some n) ∧ Saved r t (.node n) (.term e) := by
  obtain ⟨v,pos,_,read⟩ := h.open'
  obtain ⟨n,hit,item⟩ := read 0 e rfl
  have data : Fragment.Fields t src v.val := ⟨v,pos,rfl⟩
  rw [Nat.add_zero] at hit
  exact ⟨n,by rw [data.item,hit],item⟩

theorem Scanning.next (h : Scanning r t src k (e::es)) :
    Scanning r t src (core.num.Usize.saturating_add k 1#usize) es := by
  obtain ⟨v,pos,len,read⟩ := h.open'
  have more : k.val < Usize.max := by
    have := v.property
    rw [List.length_cons] at len;omega
  have step : (core.num.Usize.saturating_add k 1#usize).val = k.val+1 := by
    exact Layout.inc_val k more
  refine ⟨v,pos,?_,?_⟩
  · rw [step];rw [List.length_cons] at len;omega
  intro i x mem
  rw [step,Nat.add_assoc,Nat.add_comm 1 i]
  exact read (i+1) x mem

theorem Scanning.keep (h : Scanning r t src k es) (keep : Holds t r u)
    (same : ∀ x, t.bundles.val[src.val]? = some x → u.bundles.val[src.val]? = some x) :
    Scanning r u src k es := by
  obtain ⟨v,pos,size,read⟩ := h.open'
  refine ⟨v,same _ pos,size,?_⟩
  intro i x mem
  obtain ⟨n,get,ok⟩ := read i x mem
  exact ⟨n,get,ok.after keep⟩

end

end RustM3.Driver
