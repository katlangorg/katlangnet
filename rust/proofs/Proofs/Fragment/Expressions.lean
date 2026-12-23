import Proofs.Fragment.Cursor

/-! The old literals and references are leaves of the production primary expression grammar. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

section

variable {p : Page} {m q : Parser} {i j l : Nat} {text : Text} {xs : List Action}

structure Budget (p : Page) (m : Parser) (i count : Nat) (xs : List Action) : Prop
    extends At p m i where
  end' : i+count ≤ p.words.length
  plain : (p.word (i+count)).kind ≠ .Tilde
  fits : m.input.nesting.val + 2*count ≤ m.input.maximum.val + 2
  storage : charge m + 4*count ≤ Usize.max
  stack : xs.length + 8*count + 6 ≤ Usize.max

def Reading (p : Page) (tokens : List Tok) (arg : Bool) (e : syntax.Expression) :=
  ∀ {i l} {m : Parser} {text : Text} {xs : List Action},
    Segment p i l tokens → Budget p m i tokens.length xs →
    ∃ q n, Steps text m (.Expr .Primary::.Expr .Postfix::xs) q (.Expr .Postfix::xs) ∧
      Done m q i tokens.length arg e n

theorem truth (p : Page) (arg value : Bool) (s : Span) :
    Reading p [⟨.Boolean value,s⟩] arg ⟨.Literal (.Boolean value),s⟩ := by
  intro i l m text xs seg b
  obtain ⟨kind,span,_⟩ := shown seg.cons.1
  have good : Atomic (p.word m.input.at.val) (.Boolean value) := by
    rw [b.clock]
    cases value
    · exact .no kind
    exact .yes kind
  have space := (enough (m := m) b.storage).2
  have ne : (p.word i).kind ≠ .EndOfFile := by cases value <;> simp [kind,printed]
  refine ⟨_,_,atomic b.clean.toAligned b.live b.toAt.silent good space,
    b.toAt.leaf ne _ space,rfl,(Arena.index _).ge,.literal ?_⟩
  have e : (p.word m.input.at.val).span = s := by rw [b.clock,span]
  rw [←e]
  exact Arena.newest _ _ space

def namedNode (t : raw.Tree) (n : raw.Node) (s : Span) :=
  t.nodes.val[n.val]? = some ⟨.Resolve s,some s,some s,0#usize⟩

theorem readName (a : At p m i) {s : Span} (word : (p.word i).kind = .Identifier)
    (span : (p.word i).span = s) (plain : (p.word (i+1)).kind ≠ .Tilde)
    (storage : charge m + 4 ≤ Usize.max) :
    ∃ q n, Steps text m (.Expr .Primary::xs) q xs ∧ Trip m q (i+1) 1 ∧
      q.result = some n ∧ namedNode q.tree n s ∧ m.tree.nodes.val.length ≤ n.val := by
  have space := (enough storage).2
  have w : (p.word m.input.at.val).kind = .Identifier := by rw [a.clock,word]
  have next : (p.word (m.input.at.val+1)).kind ≠ .Tilde := by rw [a.clock];exact plain
  refine ⟨_,_,identifier a.clean.toAligned a.live a.silent w next space,
    a.leaf (by simp [word]) _ space,rfl,?_,(Arena.index _).ge⟩
  have e : (p.word m.input.at.val).span = s := by rw [a.clock,span]
  rw [←e];exact Arena.newest _ _ space

theorem parameter (p : Page) (s : Span) : Reading p [⟨.Name,s⟩] false ⟨.Reference s,s⟩ := by
  intro i l m text xs seg b
  obtain ⟨kind,span,_⟩ := shown seg.cons.1
  obtain ⟨q,n,run,path,done,named,fresh⟩ := readName (text := text) (xs := .Expr .Postfix::xs)
    b.toAt kind span b.plain b.storage
  exact ⟨q,n,run,path,done,fresh,.refer named⟩

theorem At.stopInner (a : At p q j) {ns : List raw.Node} {room : Space m}
    (env : Enclosure m q room ns) (cl : (p.word j).kind = .RParen)
    (used : Bool) :
    Steps text q (.Body (.Scope {localScope m .Parentheses with items := used})::xs) q xs := by
  apply completeInner a.clean.toAligned a.live _ (by simp [localScope,frame]) _ env.table rfl
  rw [a.clock,cl];simp [closer]

theorem At.previous (a : At p q j) (cl : (p.word j).kind = .RParen) :
    a.clean.toAligned.left (inc q.input.at).val = p.word j := by
  rw [a.clean.left,(a.next (by simp [cl])).2,Nat.add_sub_cancel]

theorem Grows.reader (g : Grows m q) (r : Reader) : Grows m {q with input := r} :=
  ⟨g.nodes,g.bundles,g.bodies,g.tables,g.links,g.patterns,g.groups,g.families,g.holes,
    g.assignments,g.numbers⟩

theorem nilGroup (p : Page) (arg : Bool) (u v : Span) :
    Reading p [⟨.Open,u⟩,⟨.Close,v⟩] arg ⟨.Literal .Empty,RustM2.extent u v⟩ := by
  intro i l m text xs seg b
  obtain ⟨o,other⟩ := seg.cons
  obtain ⟨op,left,_⟩ := shown o
  obtain ⟨cl,right,_⟩ := shown other.cons.1
  change (p.word i).kind = .LParen at op
  change (p.word (i+1)).kind = .RParen at cl
  have fit : m.input.nesting.val + (2#usize).val ≤ m.input.maximum.val := by
    have := b.fits;simp at this ⊢;omega
  have storage := b.storage
  have space := b.stack
  simp at storage space
  obtain ⟨room,size⟩ := enough (m := m) (by omega)
  let r := opening m.input 2#usize
  let q := inside m r false room
  have a : At p q (i+1) := b.toAt.opened op _ fit (by decide) _
  obtain ⟨env,g,eq⟩ := enclosure m r room
  have first := Machine.group (xs := .Expr .Postfix::xs) (text := text)
    b.clean.toAligned b.live b.toAt.silent (by rw [b.clock,op]) room
    (by simp;omega) (b.toAt.begin op _ fit)
  have last := b.toAt.finish a _ fit (by decide) rfl cl
  have middle := a.stopInner (text := text)
    (xs := .Expr (.Body .Group (Arena.fresh m.tree.bodies) m.input.at)::.Expr .Postfix::xs)
    env cl false
  let e := RustM2.extent u v
  have parse : raw.Tree.group q.tree (Arena.fresh m.tree.bodies)
      ⟨(p.word m.input.at.val).span.start,(a.clean.toAligned.left (inc q.input.at).val).span.end⟩ =
      .ok (Arena.fresh q.tree.nodes,
        {q.tree with nodes := Arena.snoc q.tree.nodes ⟨.Empty,some e,some e,0#usize⟩ size}) := by
    rw [b.clock,left,a.previous cl,right,Arena.noSlots env.scope env.opens rfl env.fields]
    exact Arena.emit q.tree _ _ _ size

  let endReader := {m.input with «at» := inc q.input.at}
  let z := yieldAt {q with input := endReader} .Empty e 0#usize size
  have final : Steps text q
      (.Expr (.Body .Group (Arena.fresh m.tree.bodies) m.input.at)::.Expr .Postfix::xs)
      z (.Expr .Postfix::xs) :=
    finishGroup a.clean.toAligned a.live _ _ last rfl parse
  obtain ⟨step,cost⟩ := At.node {q with input := endReader} .Empty e 0#usize size
  refine ⟨z,Arena.fresh q.tree.nodes,first.trans (middle.trans final),
    ⟨⟨(g.reader endReader).trans step,?_,?_,rfl⟩,rfl,(Arena.index _).ge,.literal (Arena.newest _ _ size)⟩⟩
  · change charge z ≤ charge m + 4*2
    change charge z = charge q + 1 at cost
    change charge q = _ at eq
    omega
  · exact (a.next (by simp [cl])).2

theorem At.call (a : At p m i) (op : (p.word i).kind = .LParen)
    (same : (p.word i).line.val = (p.word (i-1)).line.val)
    (room : Space m) (space : xs.length+3 ≤ Usize.max)
    (fit : m.input.nesting.val + (1#usize).val ≤ m.input.maximum.val)
    {callee : raw.Node} {s : Span} (last : m.result = some callee)
    (nameAt : namedNode m.tree callee s) :
    Steps text m (.Expr .Postfix::xs) (inside m (opening m.input 1#usize) false room)
      (within m (.Arguments (.Call callee)) .Parentheses (.Expr .Postfix::xs)) := by
  apply Machine.call a.clean.toAligned a.live _ _ room space (a.begin op _ fit)
    last nameAt (Or.inl ⟨s,rfl⟩)
  · rw [a.clock,op]
  rw [a.clean.left,a.clock,same]

theorem At.endingCall (a : At p m i) (b : At p q j)
    (fit : m.input.nesting.val + (1#usize).val ≤ m.input.maximum.val)
    (path : q.input = {opening m.input 1#usize with «at» := q.input.at})
    (cl : (p.word j).kind = .RParen)
    {room : Space m} {ns} (env : Enclosure m q room ns)
    {callee : raw.Node} {s : Span} (nameAt : namedNode q.tree callee s)
    (storage : q.tree.nodes.val.length < Usize.max) :
    Steps text q (.Expr (.Body (.Arguments (.Call callee)) (Arena.fresh m.tree.bodies)
        m.input.at)::xs)
      (yieldAt {q with input := {m.input with «at» := inc q.input.at}}
        (.Call callee (Arena.fresh m.tree.bundles))
        (RustM2.extent s (p.word j).span) (inc 0#usize) storage) xs := by
  have look : a.clean.toAligned.left (inc q.input.at).val = p.word j := by
    rw [a.clean.left,(b.next (by simp [cl])).2,Nat.add_sub_cancel]
  have step := Machine.closeCall (xs := xs) (text := text) b.live _ m.input.at
    (a.finish b _ fit (by decide) path cl) a.clean.toAligned nameAt rfl
    (by change (0#usize).val < 256;decide) env.scope env.opens rfl storage
  dsimp only at step
  rw [look] at step
  exact step

theorem nullary (p : Page) (s u v : Span) :
    Reading p [⟨.Name,s⟩,⟨.Open,u⟩,⟨.Close,v⟩] true
      ⟨.Nullary s,RustM2.extent s v⟩ := by
  intro i l m text xs seg b
  obtain ⟨word,here⟩ := seg.cons
  obtain ⟨o,other⟩ := here.cons
  obtain ⟨kind,id,line⟩ := shown word
  obtain ⟨op,_,same⟩ := shown o
  obtain ⟨cl,right,_⟩ := shown other.cons.1
  change (p.word (i+1)).kind = .LParen at op
  change (p.word (i+1+1)).kind = .RParen at cl
  have storage := b.storage
  have space := b.stack
  have live := b.fits
  simp at storage space live
  obtain ⟨q,n,first,path,last,node,_⟩ := readName (text := text) (xs := .Expr .Postfix::xs)
    b.toAt kind id (by simp [op]) (by omega)
  have a := b.toAt.travel path (by omega) (by have := b.end';simp at this;omega)
  have fit : q.input.nesting.val + (1#usize).val ≤ q.input.maximum.val := by
    rw [path.returns];simp;omega
  have used := path.cost
  obtain ⟨room,size⟩ := enough (m := q) (by omega)
  have infix' := a.call (xs := xs) (text := text) op (by simp [same,line])
    room (by omega) fit last node
  let r := opening q.input 1#usize
  let y := inside q r false room
  have atEnd : At p y (i+1+1) := a.opened op _ fit (by decide) _
  obtain ⟨env,g,eq⟩ := enclosure q r room
  have pop := atEnd.stopInner (text := text)
    (xs := .Expr (.Body (.Arguments (.Call n)) (Arena.fresh q.tree.bodies)
      q.input.at)::.Expr .Postfix::xs) env cl false
  have close := a.endingCall (text := text) (xs := .Expr .Postfix::xs)
    atEnd fit rfl cl env (callee := n) (s := s) node size
  rw [right] at close
  let endReader := {q.input with «at» := inc y.input.at}
  let f := raw.Form.Call n (Arena.fresh q.tree.bundles)
  let z := yieldAt {y with input := endReader} f (RustM2.extent s v) (inc 0#usize) size
  obtain ⟨grow,cost⟩ := At.node {y with input := endReader} f (RustM2.extent s v)
    (inc 0#usize) size
  have trip : Trip q z (i+3) 2 := by
    refine ⟨(g.reader endReader).trans grow,?_,(atEnd.next (by simp [cl])).2,rfl⟩
    change charge z = charge y + 1 at cost
    change charge y = _ at eq
    omega
  have lt := (List.getElem?_eq_some_iff.mp node).choose
  exact ⟨z,Arena.fresh q.tree.nodes,first.trans (infix'.trans (pop.trans close)),
    path.trans trip,rfl,(path.nodes.larger.trans (Arena.index _).ge),
    .nullary (Arena.newest _ _ size) ⟨_,Arena.earlier node _ size⟩ env.fields
      (lt.trans_eq (Arena.index _).symm) (path.bundles.larger.trans (Arena.index _).ge)⟩

end

/-! A whole leaf enters and then leaves both expression levels, returning before a closing delimiter, a separator, EOF, or a new row. -/

section

variable {p : Page} {m q : Parser} {i j k l : Nat} {text : Text} {xs : List Action}

open parser.expression

variable {arg : Bool} {ts : List Tok} {e : syntax.Expression}

def Lead (k : Kind) :=
  k ∈ [Kind.LParen, .KeywordTrue, .KeywordFalse, .Identifier]

theorem lead (h : Leaf arg ts e) (s : Segment p i l ts) : Lead (p.word i).kind := by
  cases h with
  | @boolean a b u =>
    have w := (shown s.cons.1).1
    cases b <;> simp [w,Lead,printed]
  | empty | parameter | call =>
    have w := (shown s.cons.1).1
    simp [w,Lead,printed]
  | group _ =>
    rw [List.cons_append] at s
    have w := (shown s.cons.1).1
    simp [w,Lead,printed]

theorem Lead.start {k : Kind} (h : Lead k) : starts k = true := by
  simp [Lead] at h
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem Lead.plain {k : Kind} (h : Lead k) :
    k ≠ .KeywordNot ∧ k ≠ .Minus ∧ k ≠ .Tilde := by
  simp [Lead] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp

def liftTwo (m : Parser) := enterOne (enterOne m)

theorem At.raised (a : At p m i) (fit : m.input.nesting.val+2 ≤ m.input.maximum.val) :
    At p (liftTwo m) i ∧ (liftTwo m).input.nesting.val = m.input.nesting.val+2 ∧
    release (liftTwo m) = m := by
  have fit₁ : m.input.nesting.val+(1#usize).val ≤ m.input.maximum.val := by simp;omega
  have one := (entered m.input _ fit₁).2
  have fit₂ : (under m.input 1#usize).nesting.val+(1#usize).val ≤
      (under m.input 1#usize).maximum.val := by rw [one];simp [under];omega
  have two := (entered _ _ fit₂).2
  rw [one] at two
  have eq : (Fragment.liftTwo m).input.nesting.val = m.input.nesting.val+2 := by
    simpa [Fragment.liftTwo,enterOne,Nat.add_assoc] using two
  refine ⟨⟨a.clean,a.clock,a.bound,a.live,a.fill,?_,a.quiet⟩,eq,?_⟩
  · rw [eq];exact a.nested.trans (by omega)
  simp only [release,Fragment.liftTwo,enterOne,balanced _ _ fit₂,balanced _ _ fit₁]

theorem Trip.lower (h : Trip (liftTwo m) q j k) (restore : release (liftTwo m) = m) :
    Trip m (release q) j k := by
  refine ⟨⟨h.nodes,h.bundles,h.bodies,h.tables,h.links,h.patterns,h.groups,
    h.families,h.holes,h.assignments,h.numbers⟩,h.cost,h.clock,?_⟩
  have eq := congrArg Parser.input restore
  change (release q).input = {m.input with «at» := q.input.at}
  conv => rhs;rw [←eq]
  simp only [release]
  conv => lhs;rw [h.returns]
  rfl

def tailFrames (xs : List Action) :=
  Action.Expr .Power :: .Exit :: operators 0#usize xs

theorem readExpression (leaf : Leaf arg ts e) (read : Reading p ts arg e)
    (seg : Segment p i l ts) (a : At p m i)
    (len : i+ts.length ≤ p.words.length)
    (fin : Machine.Boundary (p.word (i+ts.length)).kind)
    (fits : (m.input.nesting.val+2*ts.length : Nat) ≤ m.input.maximum.val)
    (storage : charge m + 4*ts.length ≤ Usize.max)
    (space : (xs.length+8*ts.length+10 : Nat) ≤ Usize.max) :
    ∃ q n, Steps text m (.Expr (.Expression 0#usize)::xs) q xs ∧ Done m q i ts.length arg e n := by
  have pos := leafLength leaf
  have lead' := (lead leaf seg).plain
  have start := primary (text := text) (xs := xs) a.clean.toAligned a.live 0#usize
    (by rw [a.clock];exact lead'.1) (by rw [a.clock];exact lead'.2.1) (by omega) (by omega)
  obtain ⟨raised,depth,restore⟩ := a.raised (by omega)
  have noTilde : (p.word (i+ts.length)).kind ≠ .Tilde := by
    have := (Machine.boundary _ fin).1
    intro eq
    simp [postfixStart,eq] at this
  have budget : Budget p (liftTwo m) i ts.length (tailFrames xs) := by
    refine ⟨raised,len,noTilde,?_,storage,?_⟩
    · rw [depth];change _ ≤ m.input.maximum.val + 2;omega
    simp [tailFrames,operators];omega
  obtain ⟨q,n,main,d⟩ := read (text := text) seg budget
  have end' := raised.travel d.toTrip (Nat.le_add_right _ _) len
  have done := endItem (text := text) (xs := xs) end'.clean.toAligned end'.le end'.live d.last
    (by rw [end'.clock];exact fin) 0#usize
  exact ⟨_,n,start.trans (main.trans done),d.toTrip.lower restore,d.last,d.fresh,d.row⟩

variable {u v : Span} {n : raw.Node} {room : Space m} {y : Parser}

def localFrames (m : Parser) (xs : List Action) :=
  Action.Body (.Scope (occupied (localScope m .Parentheses))) :: xs

theorem enterRow (a : At p y i) (env : Enclosure m y room [])
    (start : starts (p.word i).kind = true) (space : xs.length+3 ≤ Usize.max) :
    Steps text y (.Body (.Scope (localScope m .Parentheses))::xs) y
      (.Expr (.Expression 0#usize)::.Expr (.More (Arena.fresh m.tree.bundles) .Many)::
        localFrames m xs) := by
  apply (startRow a.clean.toAligned a.live _ a.head (by rw [a.clock];exact start)
    (.inl rfl) env.scope (by omega)).trans
  exact rows a.live _ _ (by simp;omega)

theorem freshOutput (m : Parser) (r : Reader) (room : Space m) :
    (Arena.fresh m.tree.bundles).val < (inside m r false room).tree.bundles.val.length := by
  simp [inside,container,items,Arena.addBody,Arena.index,Arena.list]

theorem depositGroup (a : At p q j) (env : Enclosure m q room [])
    (done : q.result = some n) (cl : (p.word j).kind = .RParen)
    (g : Grows m q) {base : Nat}
    (lt : (Arena.fresh m.tree.bundles).val < base)
    (prod : Produced q.tree base arg n e) :
    ∃ z, Steps text q (.Expr (.More (Arena.fresh m.tree.bundles) .Many)::localFrames m xs)
      z xs ∧ At p z j ∧ Enclosure m z room [n] ∧ z.input = q.input ∧
      charge z = charge q ∧ Grows m z ∧ Produced z.tree m.tree.bundles.val.length arg n e := by
  obtain ⟨v,get,empty⟩ := env.fields
  have cap : v.val.length < Usize.max := by rw [empty,List.length_nil];have := RustM2.room;omega
  let out := Arena.fresh m.tree.bundles
  let u := Arena.snoc v n cap
  let z := deposit q out u
  have visit := a.deposit out u
  have stored : Enclosure m z room [n] := by
    have result := env.deposit get u
    rwa [show u.val = [n] by simp [u,Arena.list,empty]] at result
  have close := visit.stopInner (text := text) (xs := xs) stored cl true
  have last : Steps text q (.Expr (.More out .Many)::localFrames m xs) z (localFrames m xs) := by
    apply putLast a.clean.toAligned a.live done get cap .Many
    · simp [a.clock,cl]
    · simp [a.clock,cl]
    exact .inl (by simp [a.clock,cl,starts])
  exact ⟨z,last.trans close,visit,stored,rfl,depositCharge _ _ _,
    g.writeOut (Arena.index _).ge u,
    (prod.put out lt u).rebase ((Arena.index _).ge.trans lt.le)⟩

theorem finishSingle (a : At p m i) (b : At p q j) (env : Enclosure m q room [n])
    (op : (p.word i).span = u) (cl : (p.word j).kind = .RParen) (end' : (p.word j).span = v)
    (fit : m.input.nesting.val + (2#usize).val ≤ m.input.maximum.val)
    (path : q.input = {opening m.input 2#usize with «at» := q.input.at})
    (g : Grows m q) (space : q.tree.nodes.val.length < Usize.max)
    (row : Produced q.tree m.tree.bundles.val.length arg n e) :
    ∃ z, Steps text q (.Expr (.Body .Group (Arena.fresh m.tree.bodies) m.input.at)::xs)
      z xs ∧ Grows m z ∧ charge z = charge q + 1 ∧
      z.input = {m.input with «at» := inc q.input.at} ∧ z.result = some (Arena.fresh q.tree.nodes) ∧
      Produced z.tree m.tree.bundles.val.length arg (Arena.fresh q.tree.nodes) ⟨e.term,RustM2.extent u v⟩ := by
  let s := RustM2.extent u v
  obtain ⟨node,get,reg,prod⟩ := row.group s space
  have item := Arena.redundant env.scope env.opens rfl env.fields get reg s space
  let r := {m.input with «at» := inc q.input.at}
  have close : Reader.finish q.input .Paren 2#usize = .ok r :=
    a.finish b _ fit (by decide) path cl
  have same : r.tape = q.input.tape := by rw [path];rfl
  have loc : RustM2.extent (p.word m.input.at.val).span (b.clean.toAligned.left r.at.val).span = s := by
    change RustM2.extent (p.word m.input.at.val).span (b.clean.toAligned.left (inc q.input.at).val).span = _
    rw [a.clock,op,b.previous cl,end']
  have moved := g.appendNode (Arena.widened node s) space
  conv at item => lhs;arg 3;rw [←loc]
  refine ⟨_,finishGroup b.clean.toAligned b.live _ _ close same item,?_,?_,rfl,rfl,?_⟩

  · exact ⟨moved.nodes,moved.bundles,moved.bodies,moved.tables,moved.links,moved.patterns,
      moved.groups,moved.families,moved.holes,moved.assignments,moved.numbers⟩
  · simp [charge,Arena.list];omega
  · exact prod

theorem wrap (leaf : Leaf arg ts e) (read : Reading p ts arg e) (u v : Span) :
    Reading p (⟨.Open,u⟩ :: ts ++ [⟨.Close,v⟩]) arg ⟨e.term,RustM2.extent u v⟩ := by
  intro i l m text xs seg b
  rw [List.cons_append] at seg
  obtain ⟨first,rest⟩ := seg.cons
  obtain ⟨middle,end'⟩ := rest.append
  obtain ⟨op,left,_⟩ := shown first
  obtain ⟨cl,right,_⟩ := shown end'.cons.1
  change (p.word i).kind = .LParen at op
  change (p.word (i+1+ts.length)).kind = .RParen at cl
  have fit := b.fits
  have storage := b.storage
  have space := b.stack
  have len := b.end'
  simp only [List.length_append,List.length_cons,List.length_nil] at fit storage space len
  have fit' : m.input.nesting.val + (2#usize).val ≤ m.input.maximum.val := by simp;omega
  obtain ⟨room,_⟩ := enough (m := m) (by omega)
  let r := opening m.input 2#usize
  let y := inside m r false room
  have a : At p y (i+1) := b.toAt.opened op _ fit' (by decide) _
  obtain ⟨env,g,eq⟩ := enclosure m r room
  change charge y = _ at eq
  have start := Machine.group (xs := .Expr .Postfix::xs) (text := text)
    b.clean.toAligned b.live b.toAt.silent (by rw [b.clock,op]) room
    (by simp;omega) (b.toAt.begin op _ fit')
  let tail := Action.Expr (.Body .Group (Arena.fresh m.tree.bodies) m.input.at)::.Expr .Postfix::xs
  have begin := enterRow (xs := tail) (text := text) a env (lead leaf middle).start
    (by simp [tail];omega)
  have f : (y.input.nesting.val+2*ts.length : Nat) ≤ y.input.maximum.val := by
    change ((under m.input 2#usize).nesting.val + 2*ts.length : Nat) ≤ m.input.maximum.val
    rw [(entered _ _ fit').2];simp;omega

  obtain ⟨q,n,body,d⟩ := readExpression (text := text)
    (xs := .Expr (.More (Arena.fresh m.tree.bundles) .Many)::localFrames m tail)
    leaf read middle a (by omega) (by simp [cl,Machine.Boundary]) f (by omega)
    (by simp [tail,localFrames];omega)
  have atEnd := a.travel d.toTrip (Nat.le_add_right _ _) (by omega)
  obtain ⟨w,put,atW,built,path,cost,grown,item⟩ := depositGroup (xs := tail) (text := text)
    atEnd (env.later d.toGrows) d.last cl (g.trans d.toGrows)
    (freshOutput m r room) d.row
  have back : w.input = {opening m.input 2#usize with «at» := w.input.at} := by
    rw [path];exact d.returns
  have free : w.tree.nodes.val.length < Usize.max := by
    have := d.cost
    have spare : charge w < Usize.max := by omega
    unfold charge at spare;omega
  obtain ⟨z,close,more,spent,restored,result,prod⟩ := finishSingle (text := text)
    (xs := .Expr .Postfix::xs) b.toAt atW built left cl right fit' back grown free item
  refine ⟨z,Arena.fresh w.tree.nodes,start.trans (begin.trans (body.trans (put.trans close))),
    ⟨⟨more,?_,?_,?_⟩,result,by rw [Arena.index];exact grown.nodes.larger,prod⟩⟩
  · have := d.cost
    simp only [List.length_append,List.length_cons,List.length_nil];omega
  · rw [restored]
    simp only [List.length_append,List.length_cons,List.length_nil,(atW.next (by simp [cl])).2]
    omega
  rw [restored]

theorem readLeaf (p : Page) (h : Leaf arg ts e) : Reading p ts arg e := by
  induction h with
  | boolean => exact truth p _ _ _
  | parameter => exact parameter p _
  | empty => exact nilGroup p _ _ _
  | call => exact nullary p _ _ _
  | group child ih => exact wrap child ih _ _

end

/-! An attached star after a whole written argument and before its separator is a spread. Committing a sibling leaves all earlier argument subtrees accessible. -/

section

variable {p : Page} {m q : Parser} {i k l : Nat} {text : Text} {xs : List Action}

variable {arg : Bool} {ts : List Tok} {e : syntax.Expression} {n : raw.Node} {out : raw.Bundle}
  {t r : raw.Tree} {base : Nat}

theorem writtenEnd (leaf : Leaf arg ts e) (seg : Segment p i l ts) :
    (p.word (i+ts.length-1)).span.end = e.span.end ∧
    (p.word (i+ts.length-1)).line.val = l := by
  cases leaf with
  | boolean | parameter =>
    obtain ⟨_,eq,line⟩ := shown seg.cons.1
    simp [eq,line]
  | empty =>
    obtain ⟨_,eq,line⟩ := shown seg.cons.2.cons.1
    simp [eq,line,RustM2.extent]
  | call =>
    obtain ⟨_,eq,line⟩ := shown seg.cons.2.cons.2.cons.1
    simp [eq,line,RustM2.extent]
  | @group arg ts e u v _ =>
    rw [List.cons_append] at seg
    obtain ⟨_,eq,line⟩ := shown seg.cons.2.append.2.cons.1
    rw [show i+(Tok.mk .Open u :: ts ++ [Tok.mk .Close v]).length-1 = i+1+ts.length by
      simp only [List.length_append,List.length_cons,List.length_nil];omega]
    simp [eq,line,RustM2.extent]

def Separator (k : Kind) := k = .Comma ∨ k = .RParen

theorem Separator.finish {k : Kind} (h : Separator k) : Machine.Boundary k := by
  rcases h with rfl|rfl <;> simp [Machine.Boundary]

theorem At.star (a : At p m i) (star : (p.word i).kind = .Star)
    (end' : Separator (p.word (i+1)).kind)
    (touch : (p.word (i-1)).span.end = (p.word i).span.start) :
    (a.clean.toAligned.operand m.input.at.val m.input.fill).span.end.val =
      (p.word m.input.at.val).span.start.val ∧
    Reader.continues m.input = .ok true ∧ Reader.spread m.input = .ok true := by
  have access : a.clean.toAligned.operand m.input.at.val m.input.fill = p.word (i-1) := by
    simp [Aligned.operand,a.fill,a.clean.left,a.clock]
  refine ⟨by rw [access,a.clock,touch],?_,?_⟩
  · rw [readContinuation a.clean.toAligned a.le]
    simp only [follows,a.head]
    simp [a.clock,star,continues,sameLine,crosses,priority,alone,starts,declares]
  rw [Reader.spread,a.clean.toAligned.postfix a.le,access,a.clock]
  rcases end' with comma|close <;>
    simp_all [Layout.spread,unary,starts,endToken]

structure Retained (t r : raw.Tree) (out : raw.Bundle) : Prop where
  nodes : Keeps t.nodes r.nodes
  bundles : ∀ (i : Nat) v, out.val < i → t.bundles.val[i]? = some v → r.bundles.val[i]? = some v

theorem Retained.refl (t : raw.Tree) (out : raw.Bundle) : Retained t t out :=
  ⟨.refl _,fun _ _ _ get => get⟩

theorem Retained.trans {v : raw.Tree} (h : Retained t r out) (g : Retained r v out) :
    Retained t v out :=
  ⟨h.nodes.trans g.nodes,fun i x ne get => g.bundles i x ne (h.bundles i x ne get)⟩

theorem Grows.retain (h : Grows m q) (out : raw.Bundle) : Retained m.tree q.tree out :=
  ⟨h.nodes,fun i x _ get => h.bundles i x get⟩

theorem Retained.write (q : Parser) (out : raw.Bundle) (u : Vec raw.Node) :
    Retained q.tree (deposit q out u).tree out := by
  refine ⟨.refl _,?_⟩
  intro i x ne get
  simp [deposit,Arena.untouched _ _ _ _ ne.ne.symm,get]

theorem Produced.retained (prod : Produced t base arg n e) (g : Retained t r out)
    (small : out.val < base) : Expression r arg n e := by
  cases prod with
  | literal get => exact .literal ⟨_,g.nodes _ _ get⟩
  | refer get => exact .param ⟨_,g.nodes _ _ get⟩
  | nullary get c f _ large =>
    obtain ⟨chain,site⟩ := c
    obtain ⟨v,read,empty⟩ := f
    exact .call ⟨_,g.nodes _ _ get⟩ ⟨chain,g.nodes _ _ site⟩
      ⟨v,g.bundles _ _ (by omega) read,empty⟩

def Secure (t : raw.Tree) (out : raw.Bundle) (n : raw.Node) (a : syntax.Argument) :=
  ∀ r, Retained t r out → Argument r n a

theorem emitted (a : At p m i) (star : (p.word i).kind = .Star)
    (end' : Separator (p.word (i+1)).kind)
    (touch : (p.word (i-1)).span.end = (p.word i).span.start)
    (done : m.result = some n) (prod : Produced m.tree base true n e)
    (low : out.val < base) (room : charge m + 4 ≤ Usize.max) (space : xs.length < Usize.max) :
    ∃ q k, Steps text m (.Expr .Postfix::xs) q (.Expr .Postfix::xs) ∧ Trip m q (i+1) 1 ∧
      q.result = some k ∧ Secure q.tree out k ⟨e,true⟩ := by
  obtain ⟨u,get,span,small⟩ := prod.argument
  obtain ⟨attach,cont,role⟩ := a.star star end' touch
  have cap := (enough room).2
  have run := Machine.spread (text := text) a.clean.toAligned a.live space done get span small cap
    (by rw [a.clock,star]) attach cont role
  let t := p.word m.input.at.val
  let r := consumed m.input t
  let f := raw.Form.Spread n t.span
  let s := RustM2.extent e.span t.span
  let q := yieldAt {m with input := r} f s (inc u.chain) cap
  obtain ⟨growth,cost⟩ := At.node {m with input := r} f s (inc u.chain) cap
  have g : Grows m q := ((Grows.refl m).reader r).trans growth
  have ne : (p.word i).kind ≠ .EndOfFile := by simp [star]
  refine ⟨q,Arena.fresh m.tree.nodes,run,⟨g,?_,?_,?_⟩,rfl,?_⟩

  · change charge q = charge m + 1 at cost
    omega
  · simp only [q,yieldAt,r,t,a.advance ne];exact (a.next ne).2
  · simp only [q,yieldAt,r,t,a.advance ne]
  intro z keep
  have item : q.tree.nodes.val[(Arena.fresh m.tree.nodes).val]? =
      some ⟨f,some s,some s,inc u.chain⟩ := Arena.newest _ _ cap
  exact .spread (prod.retained ((g.retain out).trans keep) low)
    ⟨_,keep.nodes _ _ item⟩

variable {actual : syntax.Argument}

theorem readArg (written : RustM2.Argument ts actual) (seg : Segment p i l ts)
    (a : At p m i) (low : out.val < m.tree.bundles.val.length)
    (len : i+ts.length ≤ p.words.length)
    (fin : Separator (p.word (i+ts.length)).kind)
    (fits : (m.input.nesting.val+2+2*ts.length : Nat) ≤ m.input.maximum.val)
    (storage : charge m + 4*ts.length ≤ Usize.max)
    (space : (xs.length+8*ts.length+10 : Nat) ≤ Usize.max) :
    ∃ q n, Steps text m (.Expr (.Expression 0#usize)::xs) q xs ∧ Trip m q (i+ts.length) ts.length ∧
      q.result = some n ∧ Secure q.tree out n actual := by
  cases written with
  | one leaf =>
    obtain ⟨q,n,step,d⟩ := readExpression (text := text) leaf (readLeaf p leaf) seg a len
      fin.finish (by omega) storage space
    exact ⟨q,n,step,d.toTrip,d.last,fun _ g => .one (d.row.retained g low)⟩
  | @spread ts e marker leaf attached =>
    obtain ⟨part,rest⟩ := seg.append
    obtain ⟨star,here,_⟩ := shown rest.cons.1
    change (p.word (i+ts.length)).kind = .Star at star
    have touch : (p.word (i+ts.length-1)).span.end = (p.word (i+ts.length)).span.start := by
      rw [(writtenEnd leaf part).1,here,attached]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,←Nat.add_assoc]
      at fin len
    simp only [List.length_append,List.length_cons,List.length_nil] at fits storage space
    have plain := (lead leaf part).plain
    have start := primary (text := text) (xs := xs) a.clean.toAligned a.live 0#usize
      (by rw [a.clock];exact plain.1) (by rw [a.clock];exact plain.2.1) (by omega) (by omega)
    obtain ⟨raised,depth,restore⟩ := a.raised (by omega)
    have budget : Budget p (liftTwo m) i ts.length (tailFrames xs) := by
      refine ⟨raised,by omega,by simp [star],?_,?_,?_⟩
      · rw [depth];change _ ≤ m.input.maximum.val + 2;omega
      · change charge m + _ ≤ _;omega
      simp [tailFrames,operators];omega

    obtain ⟨q,n,expr,d⟩ := readLeaf p leaf (text := text) part budget
    have atStar := raised.travel d.toTrip (Nat.le_add_right _ _) (by omega)
    have bill : charge q ≤ charge m + 4*ts.length := d.cost
    obtain ⟨z,k,post,travel,last,proof⟩ := emitted (text := text) (xs := tailFrames xs)
      atStar star fin touch d.last d.row (out := out) low (by omega)
      (by simp [tailFrames,operators];omega)
    have atEnd := atStar.travel travel (by omega) len
    have done := endItem (text := text) (xs := xs) atEnd.clean.toAligned atEnd.le atEnd.live last
      (by rw [atEnd.clock];exact fin.finish) 0#usize
    refine ⟨_,k,start.trans (expr.trans (post.trans done)),?_,last,proof⟩
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,←Nat.add_assoc]
    exact (d.toTrip.trans travel).lower restore

end

end RustM3.Fragment
