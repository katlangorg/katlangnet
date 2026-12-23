import Proofs.Fragment.Expressions
import Proofs.Substitution

/-! The partially filled argument bundle grows in written order. Its existing arguments survive the private allocations and the append performed for the next argument. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

section

variable {p : Page} {m q : Parser} {i j k l : Nat} {text : Text} {xs : List Action}

open parser.expression

variable {room : Space m} {y z : Parser} {past next : List syntax.Argument} {ts : List Tok}

theorem snocPair {α β : Type} {R : α → β → Prop} {aa : List α} {bs : List β}
    (pairs : List.Forall₂ R aa bs) {x y} (last : R x y) :
    List.Forall₂ R (aa ++ [x]) (bs ++ [y]) := by
  induction pairs with
  | nil => exact .cons last .nil
  | cons h _ ih => exact .cons h ih

def out (m : Parser) := Arena.fresh m.tree.bundles

structure Course (p : Page) (m : Parser) (room : Space m) (q : Parser) (i : Nat)
    (past : List syntax.Argument) : Prop extends At p q i, Grows m q where
  range : p.words.length ≤ 4096
  kept : ∃ ns, Enclosure m q room ns ∧ ns.length ≤ i ∧
    ∀ t, Retained q.tree t (out m) → List.Forall₂ (Argument t) ns past

theorem Course.start (a : At p y i) (env : Enclosure m y room []) (g : Grows m y)
    (range : p.words.length ≤ 4096) : Course p m room y i [] :=
  ⟨a,g,range,[],env,Nat.zero_le _,fun _ _ => .nil⟩

theorem Course.earlier (h : Course p m room q i past) :
    (out m).val < q.tree.bundles.val.length := by
  obtain ⟨_,env,_⟩ := h.kept
  obtain ⟨_,get,_⟩ := env.fields
  exact (List.getElem?_eq_some_iff.mp get).choose

theorem Course.build (h : Course p m room q i past)
    {n : raw.Node} {u : syntax.Argument} (path : Trip q y (i+k) k)
    (bound : i+k ≤ p.words.length) (pos : 0 < k)
    (item : Secure y.tree (out m) n u) :
    ∃ (v : Vec raw.Node) (cap : v.val.length < Usize.max),
      y.tree.bundles.val[(out m).val]? = some v ∧
      Course p m room (deposit y (out m) (Arena.snoc v n cap)) (i+k) (past++[u]) := by
  obtain ⟨ns,env,count,ok⟩ := h.kept
  obtain ⟨v,get,contents⟩ := env.fields
  have cap : v.val.length < Usize.max := by rw [contents];have := h.range;have := RustM2.room;omega
  have write := (env.later path.toGrows).deposit (path.bundles _ _ get) (Arena.snoc v n cap)
  rw [Arena.list,contents] at write
  have moved := h.toAt.travel path (Nat.le_add_right _ _) bound
  refine ⟨v,cap,path.bundles _ _ get,moved.deposit _ _,
    (h.toGrows.trans path.toGrows).writeOut (Arena.index _).ge _,h.range,
    ns++[n],write,by simp;omega,?_⟩
  intro t keep
  have tail := (Retained.write _ _ _).trans keep
  exact snocPair (ok t ((path.toGrows.retain _).trans tail)) (item t tail)

theorem Course.consume (h : Course p m room q i past) (ne : (p.word i).kind ≠ .EndOfFile) :
    Course p m room (Machine.take q (p.word q.input.at.val)) (i+1) past := by
  obtain ⟨bound,eq⟩ := h.toAt.next ne
  have jump : Trip q (Machine.take q (p.word q.input.at.val)) (i+1) 1 := by
    refine ⟨.reader (.refl _) _,?_,?_,?_⟩
    · change charge q ≤ charge q + 4*1;omega
    · simp only [Machine.take,h.toAt.advance ne];exact eq
    simp only [Machine.take,h.toAt.advance ne]
  obtain ⟨ns,env,size,ok⟩ := h.kept
  exact ⟨h.toAt.travel jump (Nat.le_succ _) bound,h.toGrows.trans jump.toGrows,h.range,
    ns,env.later jump.toGrows,by omega,ok⟩

inductive Cut where
  | comma | close

def Cut.kind : Cut → Kind
  | .comma => .Comma
  | .close => .RParen

def Cut.extra : Cut → Nat
  | .comma => 1
  | .close => 0

def Cut.after (m : Parser) (xs : List Action) : Cut → List Action
  | .comma => .Expr (.List (out m) .Many)::xs
  | .close => xs

theorem Cut.separator (c : Cut) : Separator c.kind := by
  cases c <;> simp [Separator,kind]

theorem At.comma (a : At p m i) (sep : (p.word i).kind = .Comma) :
    Reader.continues m.input = .ok true := by
  rw [readContinuation a.clean.toAligned a.le]
  simp only [follows,a.head]
  simp [a.clock,sep,continues,sameLine,crosses,alone,starts,declares]

structure Distance (y z : Parser) (n : Nat) : Prop where
  cost : charge z ≤ charge y + 4*n
  returns : z.input = {y.input with «at» := z.input.at}

theorem Distance.trans (h : Distance y q i) (e : Distance q z j) : Distance y z (i+j) := by
  refine ⟨?_,?_⟩
  · have := h.cost;have := e.cost;omega
  rw [e.returns]
  conv => lhs;rw [h.returns]

theorem fullArg {u : syntax.Argument} (h : RustM2.Argument ts u) : 0 < ts.length := by
  cases h with
  | one leaf => exact leafLength leaf
  | spread => simp

theorem serve (h : Course p m room q i past)
    {u : syntax.Argument} (written : RustM2.Argument ts u)
    (seg : Segment p i l ts) (c : Cut) (fin : (p.word (i+ts.length)).kind = c.kind)
    (len : i+ts.length ≤ p.words.length)
    (fits : (q.input.nesting.val+2+2*ts.length : Nat) ≤ q.input.maximum.val)
    (storage : charge q + 4*ts.length ≤ Usize.max)
    (space : (xs.length+8*ts.length+11 : Nat) ≤ Usize.max) :
    ∃ z, Steps text q (.Expr (.List (out m) .Many)::xs) z (c.after m xs) ∧
      Course p m room z (i+ts.length+c.extra) (past++[u]) ∧ Distance q z ts.length := by
  have begin := rows (xs := xs) (text := text) h.live (out m) .Many (by omega)
  obtain ⟨y,n,parse,path,last,item⟩ := readArg (text := text) (xs := .Expr (.More (out m) .Many)::xs)
    written seg h.toAt h.earlier len (by rw [fin];exact c.separator)
    fits storage (by simp;omega)
  obtain ⟨v,cap,get,all⟩ := h.build path len (fullArg written) item
  let z := deposit y (out m) (Arena.snoc v n cap)
  have a := h.toAt.travel path (Nat.le_add_right _ _) len
  have cost : charge z ≤ charge q + 4*ts.length := by
    rw [show charge z = charge y from depositCharge _ _ _];exact path.cost

  cases c with
  | close =>
    have cl : (p.word y.input.at.val).kind = .RParen := by rw [a.clock,fin];rfl
    have post := putLast (text := text) (xs := xs) a.clean.toAligned a.live last (out := out m)
      get cap .Many (by simp [cl]) (by simp [cl]) (.inl (by simp [cl,starts]))
    exact ⟨z,begin.trans (parse.trans post),all,cost,path.returns⟩
  | comma =>
    have sep : (p.word (i+ts.length)).kind = .Comma := fin
    have post := Machine.comma (text := text) (xs := xs) a.clean.toAligned a.live last (out := out m)
      get cap .Many (by omega) (by rw [a.clock,sep]) (a.comma sep)
    have ne : (p.word (i+ts.length)).kind ≠ .EndOfFile := by simp [sep]
    refine ⟨_,begin.trans (parse.trans post),all.consume ne,cost,?_⟩
    change consumed y.input (p.word y.input.at.val) =
      {q.input with «at» := (consumed y.input (p.word y.input.at.val)).at}
    rw [a.advance ne,path.returns]

theorem ordered {args : List syntax.Argument} (h : Course p m room q i past)
    (written : Sep RustM2.Argument ts args)
    (seg : Segment p i l ts) (c : Cut) (fin : (p.word (i+ts.length)).kind = c.kind)
    (len : i+ts.length ≤ p.words.length)
    (fits : (q.input.nesting.val+2+2*ts.length : Nat) ≤ q.input.maximum.val)
    (storage : charge q + 4*ts.length ≤ Usize.max)
    (space : (xs.length+8*ts.length+11 : Nat) ≤ Usize.max) :
    ∃ z, Steps text q (.Expr (.List (out m) .Many)::xs) z (c.after m xs) ∧
      Course p m room z (i+ts.length+c.extra) (past++args) ∧ Distance q z ts.length := by
  induction written generalizing q i past with
  | one arg => exact serve h arg seg c fin len fits storage space
  | @more left a sep right args arg _ ih =>
    obtain ⟨prefix',rest⟩ := seg.append
    obtain ⟨mark,remaining⟩ := rest.cons
    simp only [List.length_append,List.length_cons] at fin len fits storage space ⊢
    obtain ⟨y,one,cursor,d⟩ := serve (text := text) (xs := xs) h arg prefix' .comma
      (shown mark).1 (by omega) (by omega) (by omega) (by omega)
    simp only [Cut.extra] at cursor
    have endEq : i+left.length+1+right.length = i+(left.length+(right.length+1)) := by omega
    obtain ⟨z,tail,result,cost⟩ := ih cursor remaining (by rw [endEq];exact fin)
      (by omega) (by rw [d.returns];dsimp only;omega)
      (by have := d.cost;omega) (by omega)

    have both := d.trans cost
    refine ⟨z,one.trans tail,?_,⟨by have := both.cost;omega,both.returns⟩⟩
    simp only [endEq,List.append_assoc,List.singleton_append] at result
    exact result

theorem firstArg {a : syntax.Argument} (arg : RustM2.Argument ts a) (seg : Segment p i l ts) :
    Lead (p.word i).kind := by
  cases arg with
  | one leaf => exact lead leaf seg
  | spread leaf _ => exact lead leaf seg.append.1

theorem firstInList {args : List syntax.Argument} (s : Sep RustM2.Argument ts args)
    (seg : Segment p i l ts) : Lead (p.word i).kind := by
  cases s with
  | one arg => exact firstArg arg seg
  | more arg _ => exact firstArg arg seg.append.1

theorem enterList (a : At p y i) (env : Enclosure m y room [])
    (start : Lead (p.word i).kind) (space : xs.length+2 ≤ Usize.max) :
    Steps text y (.Body (.Scope (localScope m .Parentheses))::xs) y
      (.Expr (.List (out m) .Many)::localFrames m xs) :=
  startRow (text := text) (xs := xs) a.clean.toAligned a.live (localScope m .Parentheses) a.head (by rw [a.clock];exact start.start)
    (.inl rfl) env.scope space

end

/-! A trailing comma inside a call reports the owed right parenthesis once, emits a placeholder and returns the closer to its owner. -/

section

variable {p : Page} {m q : Parser} {i : Nat} {text : Text} {xs : List Action}

open parser.expression parser.grammar diagnostics

variable {ds : List Diagnostic} {cap : Nat}

theorem noFill (a : At p m i) (line : Option Line) :
    Reader.stand_in m.input line = .ok (none,m.input) := by
  have item := recovered (r := m.input) a.clean.toAligned line
  simpa [substitute,fillIn,Aligned.missed,(a.clean.clear _).1] using item

theorem afterComma (a : At p m i) (cl : (p.word i).kind = .RParen)
    (comma : (p.word (i-1)).kind = .Comma) :
    Parser.recover_operand m = .ok (false,m) := by
  simp [Parser.recover_operand,current a.clean.toAligned,Reader.prev,a.clean.toAligned.previous,
    a.clean.left,a.clock,cl,comma,layout.closer,startsAt,sameKind,noFill a,a.silent]

theorem missing (a : At p m i) (cl : (p.word i).kind = .RParen)
    (comma : (p.word (i-1)).kind = .Comma) (owed : 0 < m.input.owed.paren.val)
    (kept : Retains m.input.notes ds cap) (bound : ds.length < Usize.max)
    (space : m.tree.nodes.val.length < Usize.max) :
    let s := (p.word i).span
    ∃ bag, Retains bag (ds ++ [Fault (.Unexpected .RParen) s]) cap ∧
      Steps text m (.Expr .Primary::xs)
        (yieldAt {m with input := {m.input with notes := bag}} .Placeholder s 0#usize space) xs := by
  obtain ⟨bag,add,retained⟩ := Recovery.error kept bound (.Unexpected .RParen) (p.word i).span
  refine ⟨bag,by simpa [reports,a.live,report,Fault] using retained,?_⟩

  apply Steps.keep a.live
  intro st _
  have ok : At p {m with stack := st} i :=
    ⟨a.clean,a.clock,a.bound,a.live,a.fill,a.nested,a.quiet⟩
  have guard := afterComma ok cl comma
  simp [dispatch,Parser.parse_expression,Parser.primary,need a.clean.toAligned,guard,
    current a.clean.toAligned,a.clock,cl,Parser.unexpected,Owed.owns,UScalar.lt_equiv,
    owed,layout.closer,add,Parser.placeholder,Parser.yield_node,Arena.emit m.tree _ _ _ space,
    yieldAt]

def notesAt (q : Parser) (n : Notices) := {q with input := {q.input with notes := n}}

theorem At.notes (a : At p m i) (n : Notices) : At p (notesAt m n) i :=
  ⟨a.clean,a.clock,a.bound,a.live,a.fill,a.nested,a.quiet⟩

theorem At.yielded (a : At p m i) (f : raw.Form) (s : Span) (depth : Usize)
    (room : m.tree.nodes.val.length < Usize.max) : At p (yieldAt m f s depth room) i :=
  ⟨a.clean,a.clock,a.bound,a.live,a.fill,a.nested,a.quiet⟩

def Placeholder (t : raw.Tree) (n : raw.Node) (s : Span) :=
  Node t n .Placeholder s s

theorem missingExpression (a : At p m i) (cl : (p.word i).kind = .RParen)
    (comma : (p.word (i-1)).kind = .Comma) (owed : 0 < m.input.owed.paren.val)
    (kept : Retains m.input.notes ds cap) (bound : ds.length < Usize.max)
    (size : m.tree.nodes.val.length < Usize.max)
    (fit : m.input.nesting.val+2 ≤ m.input.maximum.val) (space : xs.length+6 ≤ Usize.max) :
    let s := (p.word i).span
    ∃ bag, Retains bag (ds ++ [Fault (.Unexpected .RParen) s]) cap ∧
      Steps text m (.Expr (.Expression 0#usize)::xs)
        (yieldAt (notesAt m bag) .Placeholder s 0#usize size) xs := by
  have start := primary (text := text) (xs := xs) a.clean.toAligned a.live 0#usize
    (by simp [a.clock,cl]) (by simp [a.clock,cl]) fit space
  obtain ⟨raised,_,back⟩ := a.raised fit
  obtain ⟨n,hist,item⟩ := missing (text := text) (xs := tails 0#usize xs)
    raised cl comma owed kept bound size
  have before := (raised.notes n).yielded .Placeholder (p.word i).span 0#usize size
  have stop := endItem (text := text) (xs := xs) before.clean.toAligned before.le before.live
    (n := Arena.fresh m.tree.nodes) rfl (by rw [before.clock,cl];simp [Machine.Boundary]) 0#usize
  refine ⟨n,hist,?_⟩

  have eq : release (yieldAt (notesAt (liftTwo m) n) .Placeholder (p.word i).span 0#usize size) =
      yieldAt (notesAt m n) .Placeholder (p.word i).span 0#usize size :=
    congrArg (fun r => yieldAt (notesAt {m with input := r} n) .Placeholder
      (p.word i).span 0#usize size) (congrArg Parser.input back)
  rw [eq] at stop
  exact start.trans (item.trans stop)

variable {room : Space m} {args : List syntax.Argument}

def Filled (m : Parser) (room : Space m) (q : Parser) (args : List syntax.Argument)
    (issue : Option Span) : Prop :=
  ∃ ns more, Enclosure m q room (ns ++ more) ∧
    (∀ t, Retained q.tree t (out m) → List.Forall₂ (Argument t) ns args) ∧
    match issue with
    | none => more = []
    | some s => ∃ n, more = [n] ∧ Placeholder q.tree n s

theorem Course.done (h : Course p m room q i args) : Filled m room q args none := by
  obtain ⟨ns,env,_,ok⟩ := h.kept
  exact ⟨ns,[],by simpa using env,ok,rfl⟩

theorem Filled.fields {issue : Option Span} (h : Filled m room q args issue) :
    ∃ ns, Enclosure m q room ns := by
  obtain ⟨_,_,env,_⟩ := h
  exact ⟨_,env⟩

theorem Filled.clean (h : Filled m room q args none) : Actuals q.tree (out m) args := by
  obtain ⟨ns,more,env,all,no⟩ := h
  change more = [] at no
  subst more
  exact ⟨ns,by simpa [out] using env.fields,all _ (.refl _ _)⟩

theorem finishMissing (h : Course p m room q i args) (cl : (p.word i).kind = .RParen)
    (comma : (p.word (i-1)).kind = .Comma) (owed : 0 < q.input.owed.paren.val)
    (kept : Retains q.input.notes ds cap) (bound : ds.length < Usize.max)
    (size : charge q + 4 ≤ Usize.max)
    (fit : q.input.nesting.val+2 ≤ q.input.maximum.val) (space : xs.length+8 ≤ Usize.max) :
    let s := (p.word i).span
    ∃ z, Steps text q (.Expr (.List (out m) .Many)::localFrames m xs) z xs ∧
      At p z i ∧ Filled m room z args (some s) ∧ Grows m z ∧ charge z = charge q + 1 ∧
      z.input = {q.input with notes := z.input.notes} ∧
      Retains z.input.notes (ds ++ [Fault (.Unexpected .RParen) s]) cap := by
  let s := (p.word i).span
  have limit := (enough size).2
  have read := rows (xs := localFrames m xs) (text := text) h.live (out m) .Many
    (by simp [localFrames];omega)
  obtain ⟨bag,ok,parsed⟩ := missingExpression (text := text)
    (xs := .Expr (.More (out m) .Many)::localFrames m xs) h.toAt cl comma owed kept bound
    limit fit (by simp [localFrames];omega)
  let y := yieldAt (notesAt q bag) .Placeholder s 0#usize limit
  let n := Arena.fresh q.tree.nodes
  have a : At p y i := (h.toAt.notes bag).yielded _ _ _ _
  obtain ⟨ns,env,count,preserved⟩ := h.kept
  obtain ⟨v,get,fields⟩ := env.fields

  have cap' : v.val.length < Usize.max := by
    rw [fields];have := h.bound;have := h.range;have := RustM2.room;omega
  let u := Arena.snoc v n cap'
  let z := deposit y (out m) u
  have b : At p z i := a.deposit _ _
  obtain ⟨step,cost⟩ := At.node (notesAt q bag) .Placeholder s 0#usize limit
  have g : Grows q y := ((Grows.refl q).reader _).trans step
  have filled : Enclosure m z room (ns++[n]) := by
    have result := (env.later g).deposit get u
    rwa [show u.val = ns ++ [n] by rw [Arena.list,fields]] at result
  have post : Steps text y (.Expr (.More (out m) .Many)::localFrames m xs)
      z (localFrames m xs) := by
    apply putLast a.clean.toAligned a.live (n := n) rfl get cap' .Many
    · simp [a.clock,cl]
    · simp [a.clock,cl]
    exact .inl (by simp [a.clock,cl,starts])
  have close := b.stopInner (text := text) (xs := xs) filled cl true
  have saved : Retained q.tree z.tree (out m) := (g.retain _).trans (.write _ _ _)
  exact ⟨z,read.trans (parsed.trans (post.trans close)),b,
    ⟨ns,[n],filled,fun t later => preserved t (saved.trans later),n,rfl,0#usize,Arena.newest _ _ limit⟩,
    (h.toGrows.trans g).writeOut (Arena.index _).ge u,(depositCharge _ _ _).trans cost,rfl,ok⟩

end

/-! Empty, nonempty and trailing-comma supply all arrive at the matching closer. The exact diagnostic list follows the grammar alternative. -/

section

variable {p : Page} {m q : Parser} {i k l : Nat} {text : Text} {xs : List Action}

open parser.expression diagnostics

variable {room : Space m} {args : List syntax.Argument} {ts : List Tok} {issue : Option Span}
  {ds : List Diagnostic} {cap : Nat} {s : Span} {y : Parser}

def extra : Option Span → List Diagnostic
  | none => []
  | some loc => [Fault (.Unexpected .RParen) loc]

structure Served (p : Page) (m : Parser) (room : Space m) (q y : Parser)
    (i k : Nat) (args : List syntax.Argument) (issue : Option Span) (ds : List Diagnostic) (cap : Nat)
    : Prop extends At p y (i+k), Grows m y where
  tree : Filled m room y args issue
  bill : charge y ≤ charge q + 4*k
  result : y.input = {q.input with «at» := y.input.at, notes := y.input.notes}
  saved : Retains y.input.notes (ds ++ extra issue) cap

theorem service (a : At p q i) (env : Enclosure m q room []) (g : Grows m q)
    (range : p.words.length ≤ 4096) (items : Args s ts args issue)
    (seg : Segment p i l ts)
    (cl : (p.word (i+ts.length)).kind = .RParen) (span : (p.word (i+ts.length)).span = s)
    (owed : 0 < q.input.owed.paren.val)
    (kept : Retains q.input.notes ds cap) (bound : ds.length < Usize.max)
    (fits : (q.input.nesting.val+2+2*ts.length : Nat) ≤ q.input.maximum.val)
    (storage : charge q + 4*ts.length ≤ Usize.max)
    (space : (xs.length+8*ts.length+12 : Nat) ≤ Usize.max) :
    ∃ z, Steps text q (.Body (.Scope (localScope m .Parentheses))::xs) z xs ∧
      Served p m room q z i ts.length args issue ds cap := by

  have first := Course.start a env g range
  have len : i+ts.length < p.words.length := lt_of_not_ge (mt (p.final _).mpr (by simp [cl]))
  cases items with
  | nil =>
    exact ⟨q,a.stopInner env cl false,a,g,first.done,le_rfl,rfl,by simpa [extra] using kept⟩
  | some terms =>
    have start := enterList (text := text) (xs := xs) a env (firstInList terms seg) (by omega)
    obtain ⟨z,run,final,d⟩ := ordered (text := text) (xs := localFrames m xs)
      first terms seg .close cl len.le fits storage (by simp [localFrames];omega)
    simp only [Cut.extra,Nat.add_zero,List.nil_append] at final
    obtain ⟨ns,ready⟩ := final.done.fields
    have close := final.toAt.stopInner (text := text) (xs := xs) ready cl true
    refine ⟨z,start.trans (run.trans close),final.toAt,final.toGrows,final.done,d.cost,?_,?_⟩
    · rw [d.returns]
    rw [d.returns];simpa [extra] using kept
  | @trailing ts args comma terms =>
    obtain ⟨part,end'⟩ := seg.append
    have sep : (p.word (i+ts.length)).kind = .Comma := (shown end'.cons.1).1
    have start := enterList (text := text) (xs := xs) a env (firstInList terms part) (by omega)
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,←Nat.add_assoc]
      at cl span len
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at fits storage space ⊢
    obtain ⟨y,run,final,d⟩ := ordered (text := text) (xs := localFrames m xs)
      first terms part .comma sep (by omega) (by omega) (by omega)
      (by simp [localFrames];omega)
    simp only [Cut.extra,List.nil_append] at final
    obtain ⟨z,finish,atZ,built,more,bill,path,log⟩ := finishMissing (xs := xs) (text := text)
      final cl (by rwa [Nat.add_sub_cancel]) (by rw [d.returns];exact owed)
      (ds := ds) (cap := cap) (by rw [d.returns];exact kept) bound
      (by have := d.cost;omega) (by rw [d.returns];dsimp only;omega) (by omega)
    rw [span] at log built
    refine ⟨z,start.trans (run.trans finish),?_,more,built,?_,?_,log⟩
    · rw [←Nat.add_assoc];exact atZ
    · have := d.cost;omega
    rw [path,d.returns]

end

end RustM3.Fragment
