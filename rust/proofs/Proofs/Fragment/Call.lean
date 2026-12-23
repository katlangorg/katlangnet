import Proofs.Fragment.Supply
import Proofs.Fragment.Tape

/-! An actual call retains its target, ordered arguments and any missing trailing argument when the enclosing row commits. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

section

variable {p : Page} {m q : Parser} {i k l : Nat} {text : Text} {xs : List Action}

open parser.expression diagnostics

variable {room : Space m} {args : List syntax.Argument} {ts : List Tok} {issue : Option Span}
  {ds : List Diagnostic} {cap : Nat} {s u v : Span} {y : Parser} {n : raw.Node} {t r : raw.Tree}
  {b : raw.Bundle}

def Supply (t : raw.Tree) (b : raw.Bundle) (args : List syntax.Argument)
    (issue : Option Span) : Prop :=
  ∃ ns more, Fields t b (ns++more) ∧ List.Forall₂ (Argument t) ns args ∧
    match issue with
    | none => more = []
    | some loc => ∃ k, more = [k] ∧ Placeholder t k loc

def Supplied (t : raw.Tree) (n : raw.Node) (s site : Span)
    (args : List syntax.Argument) (issue : Option Span) :=
  ∃ target b, Node t n (.Call target b) site site ∧ Name t target s ∧ Supply t b args issue

theorem Supplied.clean {a : syntax.Application}
    (h : Supplied t n a.callee a.site a.arguments.val none) : Invocation t n a := by
  obtain ⟨target,actual,call,idName,ns,more,fields,all,nil⟩ := h
  change more = [] at nil
  exact ⟨target,actual,call,idName,ns,by simpa [nil] using fields,all⟩

theorem Filled.preserved (f : Filled m room q args issue)
    (k : Retained q.tree t b) (lo : b.val < (out m).val) : Supply t (out m) args issue := by
  obtain ⟨ns,more,env,all,err⟩ := f
  obtain ⟨v,get,fields⟩ := env.fields
  have above : Retained q.tree t (out m) :=
    ⟨k.nodes,fun i x gt => k.bundles i x (lt_trans lo gt)⟩
  refine ⟨ns,more,⟨v,k.bundles _ _ lo get,fields⟩,all _ above,?_⟩
  cases issue with
  | none => exact err
  | some loc =>
    obtain ⟨n,eq,c,read⟩ := err
    exact ⟨n,eq,c,k.nodes _ _ read⟩

theorem At.owe (a : At p m i)
    (fit : m.input.nesting.val + (1#usize).val ≤ m.input.maximum.val) :
    0 < (opening m.input 1#usize).owed.paren.val := by
  change 0 < (inc m.input.owed.paren).val
  have sm := m.input.maximum.hmax
  have low := a.nested
  unfold inc
  rw [add_val _ _ (by simp [Usize.max,Usize.numBits] at sm fit ⊢;omega)]
  simp

theorem Grows.replace (h : Grows m q) (r u : Reader) :
    Grows {m with input := r} {q with input := u} :=
  ⟨h.nodes,h.bundles,h.bodies,h.tables,h.links,h.patterns,h.groups,h.families,h.holes,
    h.assignments,h.numbers⟩

theorem Trip.notes (h : Trip m q i k) (ns : Notices) : Trip (notesAt m ns) (notesAt q ns) i k := by
  refine ⟨h.toGrows.replace _ _,h.cost,h.clock,?_⟩
  simp only [notesAt]
  rw [h.returns]

theorem Served.close {id : raw.Node}
    (h : Served p m room (inside m (opening m.input 1#usize) false room)
      y (i+1) k args issue ds cap)
    (a : At p m i) (fit : m.input.nesting.val+(1#usize).val ≤ m.input.maximum.val)
    (cl : (p.word (i+1+k)).kind = .RParen) (span : (p.word (i+1+k)).span = v)
    (target : namedNode m.tree id s)
    (lower : b.val < m.tree.bundles.val.length)
    (storage : (charge m + 8 + 4*k : Nat) ≤ Usize.max) :
    ∃ z n, Steps text y
      (.Expr (.Body (.Arguments (.Call id)) (Arena.fresh m.tree.bodies) m.input.at)::xs)
      z xs ∧ Trip (notesAt m z.input.notes) z (i+1+k+1) (k+2) ∧
      Retains z.input.notes (ds ++ extra issue) cap ∧ z.result = some n ∧
      ∀ t, Retained z.tree t b → Supplied t n s (RustM2.extent s v) args issue := by
  obtain ⟨ns,env⟩ := h.tree.fields
  have eq := (enclosure m (opening m.input 1#usize) room).2.2
  have bill := h.bill
  have size := (enough (m := y) (by omega)).2
  have target' : namedNode y.tree id s := h.nodes _ _ target
  have room' : Space (notesAt m y.input.notes) := ⟨room.bundles,room.scope,room.table⟩
  have env' : Enclosure (notesAt m y.input.notes) y room' ns :=
    ⟨env.scope,env.table,env.opens,env.fields⟩
  have done := (a.notes y.input.notes).endingCall (text := text) (xs := xs)
    h.toAt fit h.result cl env' target' size
  rw [span] at done
  let r := {(notesAt m y.input.notes).input with «at» := inc y.input.at}
  let f := raw.Form.Call id (out m)
  let z := yieldAt {y with input := r} f (RustM2.extent s v) (inc 0#usize) size
  obtain ⟨growth,cost⟩ := At.node {y with input := r} f (RustM2.extent s v)
    (inc 0#usize) size
  have g : Grows y z := ((Grows.refl y).reader r).trans growth
  have path : Trip (notesAt m y.input.notes) z (i+1+k+1) (k+2) := by
    refine ⟨(h.toGrows.replace _ r).trans growth,?_,(h.toAt.next (by simp [cl])).2,rfl⟩
    change charge z = charge y + 1 at cost
    change charge z ≤ charge m + _
    omega
  refine ⟨z,Arena.fresh y.tree.nodes,done,path,h.saved,rfl,?_⟩
  intro t keep
  have preserved := (g.retain b).trans keep
  exact ⟨id,out m,⟨_,keep.nodes _ _ (Arena.newest _ _ size)⟩,
    ⟨_,preserved.nodes _ _ target'⟩,
    h.tree.preserved preserved (by rw [out,Arena.index];exact lower)⟩

theorem invocationTail (a : At p m i) (range : p.words.length ≤ 4096)
    (items : Args v ts args issue) (seg : Segment p i l (invocation s u ts v))
    (kept : Retains m.input.notes ds cap) (bound : ds.length < Usize.max)
    (lower : b.val < m.tree.bundles.val.length)
    (fits : (m.input.nesting.val+3+2*ts.length : Nat) ≤ m.input.maximum.val)
    (storage : (charge m + 12 + 4*ts.length : Nat) ≤ Usize.max)
    (space : xs.length+8*ts.length+14 ≤ Usize.max) :
    ∃ z n, Steps text m (.Expr .Primary::.Expr .Postfix::xs)
      z (.Expr .Postfix::xs) ∧ Trip (notesAt m z.input.notes) z (i+1+1+ts.length+1)
        (1+(ts.length+2)) ∧ Retains z.input.notes (ds ++ extra issue) cap ∧
      z.result = some n ∧
      ∀ t, Retained z.tree t b → Supplied t n s (RustM2.extent s v) args issue := by
  simp only [invocation,List.cons_append,List.nil_append] at seg
  obtain ⟨word,here⟩ := seg.cons
  obtain ⟨o,other⟩ := here.cons
  obtain ⟨kind,id,line⟩ := shown word
  obtain ⟨op,_,same⟩ := shown o
  obtain ⟨middle,end'⟩ := other.append
  obtain ⟨cl,right,_⟩ := shown end'.cons.1
  change (p.word (i+1)).kind = .LParen at op
  change (p.word (i+1+1+ts.length)).kind = .RParen at cl
  obtain ⟨q,n,first,path,last,node,_⟩ := readName (text := text) (xs := .Expr .Postfix::xs)
    a kind id (by simp [op]) (by omega)
  have size := (a.next (by simp [kind,printed])).1
  have atQ := a.travel path (by omega) size
  have fit : q.input.nesting.val + (1#usize).val ≤ q.input.maximum.val := by
    rw [path.returns];simp;omega
  have used := path.cost
  obtain ⟨room,_⟩ := enough (m := q) (by omega)
  have start := atQ.call (xs := xs) (text := text) op (by simp [same,line])
    room (by omega) fit last node
  let r := opening q.input 1#usize
  let y := inside q r false room
  have inside' : At p y (i+1+1) := atQ.opened op _ fit (by decide) _
  obtain ⟨env,g,eq⟩ := enclosure q r room
  let tail := Action.Expr (.Body (.Arguments (.Call n)) (Arena.fresh q.tree.bodies)
    q.input.at)::.Expr .Postfix::xs
  have save : Retains y.input.notes ds cap := by
    change Retains q.input.notes ds cap
    rw [path.returns];exact kept
  have fits' : (y.input.nesting.val+2+2*ts.length : Nat) ≤ y.input.maximum.val := by
    change ((under q.input 1#usize).nesting.val+2+2*ts.length : Nat) ≤ q.input.maximum.val
    rw [(entered _ _ fit).2,path.returns]
    simp;omega
  change charge y = _ at eq
  obtain ⟨w,run,supply⟩ := service (text := text) (xs := tail) inside' env g range items middle
    cl right (atQ.owe fit) save bound fits' (by omega) (by simp [tail];omega)
  obtain ⟨z,k,close,d,log,done,guarded⟩ := supply.close (xs := .Expr .Postfix::xs)
    (text := text) atQ fit cl right node (lower.trans_le path.bundles.larger) (by omega)
  exact ⟨z,k,first.trans (start.trans (run.trans close)),(path.notes _).trans d,log,done,guarded⟩

theorem readApplication (a : At p m i) (range : p.words.length ≤ 4096)
    (items : Args v ts args issue) (seg : Segment p i l (invocation s u ts v))
    (end' : i+1+1+ts.length+1 = p.words.length)
    (kept : Retains m.input.notes ds cap) (bound : ds.length < Usize.max)
    (lower : b.val < m.tree.bundles.val.length)
    (fits : (m.input.nesting.val+5+2*ts.length : Nat) ≤ m.input.maximum.val)
    (storage : (charge m + 12 + 4*ts.length : Nat) ≤ Usize.max)
    (space : xs.length+8*ts.length+18 ≤ Usize.max) :
    ∃ z n, Steps text m (.Expr (.Expression 0#usize)::xs) z xs ∧
      Trip (notesAt m z.input.notes) z p.words.length (1+(ts.length+2)) ∧
      Retains z.input.notes (ds ++ extra issue) cap ∧ z.result = some n ∧
      ∀ t, Retained z.tree t b → Supplied t n s (RustM2.extent s v) args issue := by
  have idName : (p.word i).kind = .Identifier := by
    simp only [invocation,List.cons_append] at seg
    exact (shown seg.cons.1).1
  have start := primary (text := text) (xs := xs) a.clean.toAligned a.live 0#usize
    (by simp [a.clock,idName]) (by simp [a.clock,idName]) (by omega) (by omega)
  obtain ⟨raised,depth,_⟩ := a.raised (by omega)
  have f : ((liftTwo m).input.nesting.val+3+2*ts.length : Nat) ≤ (liftTwo m).input.maximum.val := by
    rw [depth]
    change (m.input.nesting.val+2+3+2*ts.length : Nat) ≤ m.input.maximum.val
    omega
  obtain ⟨z,n,run,d,log,done,guarded⟩ := invocationTail (text := text) (xs := tailFrames xs)
    raised range items seg kept bound lower f storage (by simp [tailFrames,operators];omega)
  rw [end'] at d
  have pos := (raised.notes _).travel d a.bound (le_refl _)
  have eof : Machine.Boundary (p.word z.input.at.val).kind := by
    rw [pos.clock,(p.final _).mpr (le_refl _)]
    simp [Machine.Boundary]
  have finish := endItem (text := text) (xs := xs) pos.clean.toAligned pos.le pos.live
    done eof 0#usize
  have raiseAgain : (notesAt m z.input.notes).input.nesting.val+2 ≤
      (notesAt m z.input.notes).input.maximum.val := by
    change m.input.nesting.val+2 ≤ m.input.maximum.val
    omega
  have res := ((a.notes z.input.notes).raised raiseAgain).2.2
  have law : Trip (liftTwo (notesAt m z.input.notes)) z p.words.length (1+(ts.length+2)) := d
  exact ⟨_,_,start.trans (run.trans finish),law.lower res,log,done,guarded⟩

end

/-! The parent scope commits a single expression. Its declaration list and open targets are preserved. -/

section

variable {p : Page} {m q : Parser} {i : Nat} {text : Text} {xs : List Action}

open parser.declarations parser.expression

variable {b : raw.Body} {ds : List raw.Declaration} {s : raw.Scope} {n : raw.Node}
  {v : syntax.Literal}

/-- A scope may already have declarations, but no opens or previous rows. -/
structure Unfilled (m : Parser) (b : raw.Body) (s : raw.Scope)
    (ds : List raw.Declaration) : Prop where
  scope : m.tree.bodies.val[b.val]? = some s
  block : s.written_block = false
  decls : s.declarations.val = ds
  opens : Fields m.tree s.opens []
  separate : s.opens.val ≠ s.output.val
  fields : Fields m.tree s.output []

theorem Unfilled.grow (f : Unfilled m b s ds) (g : Grows m q) : Unfilled q b s ds := by
  obtain ⟨o,site,empty⟩ := f.opens
  obtain ⟨v,get,none⟩ := f.fields
  exact ⟨g.bodies _ _ f.scope,f.block,f.decls,⟨o,g.bundles _ _ site,empty⟩,
    f.separate,v,g.bundles _ _ get,none⟩

theorem Unfilled.low (f : Unfilled m b s ds) : s.output.val < m.tree.bundles.val.length := by
  obtain ⟨_,get,_⟩ := f.fields
  exact (List.getElem?_eq_some_iff.mp get).choose

theorem Unfilled.put (f : Unfilled m b s ds) {v : Vec raw.Node}
    (get : m.tree.bundles.val[s.output.val]? = some v) (empty : v.val = [])
    (cap : v.val.length < Usize.max) (n : raw.Node) :
    Scope (deposit m s.output (Arena.snoc v n cap)).tree b ds n := by
  obtain ⟨o,site,none⟩ := f.opens
  refine ⟨s,f.scope,f.block,⟨o,?_,none⟩,f.decls,_,Arena.written get _,?_⟩
  · simp [deposit,Arena.untouched _ _ _ _ f.separate,site]
  simp [Arena.list,empty]

theorem Unfilled.commit (f : Unfilled m b s ds) (a : At p m i)
    (done : m.result = some n) (mode : Lines)
    (last : (p.word i).kind ≠ .Comma ∧ (p.word i).kind ≠ .Semicolon)
    (stop : starts (p.word i).kind = false ∨
      mode = .One ∧ (p.word i).line.val ≠ (p.word (i-1)).line.val) :
    ∃ v, Steps text m (.Expr (.More s.output mode)::xs) (deposit m s.output v) xs ∧
      Scope (deposit m s.output v).tree b ds n := by
  obtain ⟨v,get,empty⟩ := f.fields
  have cap : v.val.length < Usize.max := by rw [empty];have := RustM2.room;simp;omega
  refine ⟨_,putLast a.clean.toAligned a.live done get cap mode ?_ ?_ ?_,f.put get empty cap n⟩
  · rw [a.clock];exact last.1
  · rw [a.clock];exact last.2
  rw [a.clean.left,a.clock];exact stop

def rowFrames (s : raw.Scope) (scope : ScopeState) :=
  [Action.Expr (.More s.output .Many),.Body (.Scope (occupied scope))]

theorem Unfilled.start {scope : ScopeState} (f : Unfilled m scope.body s ds) (a : At p m i)
    (begin : starts (p.word i).kind = true)
    (first : scope.items = false ∨ (p.word i).line.val ≠ (p.word (i-1)).line.val) :
    Steps text m [.Body (.Scope scope)] m
      (.Expr (.Expression 0#usize)::rowFrames s scope) := by
  have := RustM2.room
  apply (startRow a.clean.toAligned a.live scope a.head (by rw [a.clock];exact begin)
    (by rw [a.clean.left,a.clock];exact first) f.scope (by simp;omega)).trans
  exact rows a.live _ _ (by simp;omega)

theorem At.endKind (a : At p m p.words.length) :
    (p.word m.input.at.val).kind = .EndOfFile := by
  rw [a.clock];exact (p.final _).mpr (le_refl _)

end

/-! An expression row and every actual argument exclude declaration heads through the end of the document. -/

section

variable {p : Page} {i j k l : Nat}

def Quiet (ts : List Tok) : Prop := ∀ t ∈ ts, t.kind ≠ .Equal

variable {arg : Bool} {ts us : List Tok} {e : syntax.Expression}

theorem Quiet.append (left : Quiet ts) (right : Quiet us) : Quiet (ts ++ us) := by
  intro t mem
  rcases List.mem_append.mp mem with h|h
  · exact left t h
  exact right t h

theorem leafQuiet (h : Leaf arg ts e) : Quiet ts := by
  induction h with
  | group _ ih =>
    apply Quiet.append
    · simpa [Quiet] using ih
    simp [Quiet]
  | _ => simp [Quiet]

theorem argsQuiet {s args issue} (h : Args s ts args issue) : Quiet ts := by
  have item {ts a} (u : RustM2.Argument ts a) : Quiet ts := by
    cases u with
    | one e => exact leafQuiet e
    | spread e _ => exact (leafQuiet e).append (by simp [Quiet])
  have items {ts as'} (seq : Sep RustM2.Argument ts as') : Quiet ts := by
    induction seq with
    | one first => exact item first
    | more first _ ih =>
      apply (item first).append
      intro t mem
      rcases List.mem_cons.mp mem with rfl|e
      · simp
      exact ih t e
  cases h with
  | nil => simp [Quiet]
  | some seq => exact items seq
  | trailing seq => exact (items seq).append (by simp [Quiet])

theorem Quiet.tail (h : Quiet ts) (seg : Segment p i l ts)
    (len : i+ts.length = p.words.length) : NoDeclarations p i := by
  intro j lo
  by_cases eof : p.words.length ≤ j
  · simp [(p.final _).mpr eof]
  have lt : j-i < ts.length := by omega
  have get := List.getElem?_eq_getElem lt
  generalize ts[j-i] = t at get
  obtain ⟨k,s⟩ := t
  have ne := h _ (List.mem_of_getElem? get)
  have read := (shown (seg _ _ get)).1
  rw [Nat.add_sub_of_le lo] at read
  cases k <;> simp [read,printed] at ne ⊢
  rename_i b
  cases b <;> simp

end

/-! A literal or redundantly grouped root row consumes the entire source. -/

section

variable {p : Page} {m q : Parser} {l : Nat} {text : Text} {xs : List Action}

open parser.declarations parser.expression diagnostics

variable {r : Reader} {stack : Stack} {nums : Vec decimal.Magnitude} {ts : List Tok}
  {v : syntax.Literal} {u : Span} {n : raw.Node}

def baseScope := frame 0#usize 0#usize .Root

def baseBody := Arena.vacant 0#usize (Arena.fresh output.bundles) false

theorem unfilled (r : Reader) (nums : Vec decimal.Magnitude) (stack : Stack) :
    Unfilled (Machine.root r nums stack) 0#usize baseBody [] := by
  refine ⟨?_,rfl,rfl,⟨alloc.vec.Vec.new _,?_,rfl⟩,?_,alloc.vec.Vec.new _,?_,rfl⟩
  all_goals simp [Machine.root,setup,rootTree,baseBody,Arena.addBody,Arena.vacant,
    output,Arena.list,blank,Arena.index]

theorem blankTable (r : Reader) (nums : Vec decimal.Magnitude) (stack : Stack) :
    (Machine.root r nums stack).declarations.tables.val[(0#usize).val]? = some Machine.table := by
  simp [Machine.root,setup,Machine.extend,Arena.list,noneDeclared]

theorem baseCost (r : Reader) (nums : Vec decimal.Magnitude) (stack : Stack) :
    charge (Machine.root r nums stack) = 4 := by
  simp [charge,Machine.root,setup,Machine.extend,Arena.list,noneDeclared,rootTree,
    Arena.addBody,output,blank]

theorem literalRow (leaf : Leaf false ts ⟨.Literal v,u⟩)
    (seg : Segment p 0 l ts) (len : ts.length = p.words.length)
    (a : At p m 0) (range : p.words.length ≤ 4096)
    (empty : Unfilled m 0#usize baseBody [])
    (table : m.declarations.tables.val[(0#usize).val]? = some Machine.table)
    (cost : charge m = 4) (depth : m.input.nesting.val = 0)
    (max : m.input.maximum.val = 8192) :
    ∃ z, Steps text m [Machine.start] z [] ∧ z.input.notes = m.input.notes ∧
      At p z p.words.length ∧
      Root z.tree 0#usize (.Literal v) := by
  have huge := RustM2.room
  have head := empty.start (scope := baseScope) (text := text) a
    (lead leaf seg).start (.inl rfl)
  have eof := (p.final p.words.length).mpr (le_refl _)
  obtain ⟨q,n,body,d⟩ := readExpression (text := text) (xs := rowFrames baseBody baseScope)
    leaf (readLeaf p leaf) seg a (by omega) (by simp [len,eof,Machine.Boundary])
    (by omega) (by omega) (by simp [rowFrames];omega)
  have end' := a.travel d.toTrip (Nat.zero_le _) (by omega)
  rw [Nat.zero_add,len] at end'
  obtain ⟨items,put,whole⟩ := (empty.grow d.toGrows).commit (text := text)
    (xs := [.Body (.Scope (occupied baseScope))]) end' d.last .Many
    (by simp [eof]) (.inl (by simp [eof,starts]))
  let z := deposit q baseBody.output items
  have done : At p z p.words.length := end'.deposit _ _
  have finish := completeRoot (text := text) (xs := []) done.clean.toAligned done.live
    (occupied baseScope) done.endKind (d.tables _ _ table) rfl
  have note : z.input.notes = m.input.notes := by change q.input.notes = _;rw [d.returns]
  have node : Node z.tree n (constant v) u u := by
    cases d.row with
    | literal get => exact ⟨_,get⟩
  exact ⟨z,head.trans (body.trans (put.trans finish)),note,done,
    .literal whole node⟩

end

end RustM3.Fragment
