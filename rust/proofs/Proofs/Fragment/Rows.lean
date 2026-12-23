import Proofs.Fragment.Place
import Proofs.Fragment.Source

/-! The clause output goes into its own fresh row vector above the root scope, opens and operands. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

section

variable {m q : Parser}

open parser.declarations parser.declarations.groups diagnostics

variable {ps : List syntax.Parameter} {b : raw.Bundle} {facts : parser.signatures.Facts}

def waitingBody (start : HeadStart) (bad : Bool) (facts : parser.signatures.Facts)
    (b : raw.Bundle) : groups.Pending :=
  ⟨start,none,0#usize,bad,true,facts,b⟩

def clauseStack (pending : groups.Pending) : List Action :=
  [.Expr (.List pending.rows .One),.Body (.Clause pending),returnRoot]

def storeRows (m : Parser) (room : m.tree.bundles.val.length < Usize.max) (s : Stack) :=
  {m with stack := s, tree := {m.tree with bundles := Arena.snoc m.tree.bundles (alloc.vec.Vec.new raw.Node) room}}

theorem planRows (stack : Machine.Pending m.stack [returnRoot])
    (room : m.tree.bundles.val.length < Usize.max) (start : HeadStart) (bad : Bool)
    (facts : parser.signatures.Facts) :
    ∃ s, Machine.Pending s (clauseStack (waitingBody start bad facts (Arena.fresh m.tree.bundles))) ∧
      (do
        let (rows,t) ← raw.Tree.bundle m.tree
        let q ← Parser.body {m with tree := t} (.Clause (waitingBody start bad facts rows))
        Parser.expression q (.List rows .One)) = .ok (storeRows m room s) := by
  have huge := RustM2.room
  let pending := waitingBody start bad facts (Arena.fresh m.tree.bundles)
  obtain ⟨u,put,held⟩ := Machine.push stack (.Body (.Clause pending)) (by simp;omega)
  obtain ⟨s,get,ready⟩ := Machine.push held (.Expr (.List pending.rows .One)) (by simp;omega)
  refine ⟨s,ready,?_⟩
  have last : pending.rows = Arena.fresh m.tree.bundles := rfl
  rw [last] at get
  simp only [pending] at put
  simp [Arena.bundle _ room,Parser.body,Parser.expression,put,get,storeRows]

structure Fresh (d : Declarations) : Prop where
  size : d.tables.val.length = 1
  order : Ordered d
  data : ∃ f, d.families.val = [f] ∧ f.facts.val = [] ∧ f.reference = none ∧ f.catch = none

structure Checked (m : Parser) (ps : List syntax.Parameter) (b : raw.Bundle) : Prop where
  free : Fresh m.declarations
  groups : m.tree.groups.val = [noClauses]
  formals : Formals m.tree 0#usize (recovered false ps)
  cost : charge m = 5
  parent : Unfilled m 0#usize baseBody []
  fields : Fields m.tree b []
  distinct : b.val ≠ baseBody.output.val ∧ b.val ≠ baseBody.opens.val

theorem inserted {t : raw.Tree} {d : Declarations} (s : Stack)
    (stamp : t = {rootTree with patterns := t.patterns, groups := t.groups})
    (list : t.groups.val = [noClauses]) (free : Fresh d)
    (formals : Formals t 0#usize (recovered false ps))
    (tree : m.tree = t) (decls : m.declarations = d)
    (room : m.tree.bundles.val.length < Usize.max) :
    Checked (storeRows m room s) ps (Arena.fresh m.tree.bundles) := by
  subst t d
  have a : m.tree.bundles = rootTree.bundles := by conv => lhs;rw [stamp]
  have x : m.tree.nodes = rootTree.nodes := by conv => lhs;rw [stamp]
  have y : m.tree.bodies = rootTree.bodies := by conv => lhs;rw [stamp]
  have low := free.size
  refine ⟨free,list,formals,?_,⟨?_,rfl,rfl,⟨alloc.vec.Vec.new _,?_,rfl⟩,?_,
    alloc.vec.Vec.new _,?_,rfl⟩,⟨alloc.vec.Vec.new _,Arena.newest _ _ room,rfl⟩,?_⟩
  all_goals simp [storeRows,charge,baseBody,Arena.vacant,Arena.index,Arena.list,low,a,x,y,
    rootTree,Arena.addBody,output,blank]

end

/-! End of the matched head. The emitted clause receives the actual signature facts, fresh storage and precisely the recovery status proved from the original history. -/

section

variable {p : Page} {m q : Parser} {text : Text}

open parser.declarations parser.declarations.groups diagnostics

variable {ps : List syntax.Parameter} {c : layout.Index} {cap : Nat}

def pendingFor (r : Reader) (ps : List syntax.Parameter) (c : layout.Index)
    (facts : parser.signatures.Facts) (b : raw.Bundle) :=
  waitingBody (clauseInfo r c) (decide (1 < collectors ps)) facts b

theorem finishParameters (a : Header p m ps c.val) (notFirst : 0 < c.val)
    (closed : (p.word c.val).kind = .RParen)
    (next : (p.word (c.val+1)).kind = .Equals)
    (len : text.val.length ≤ 4096) (known : Elab.WellNamed text ps)
    (unique : (names text ps).Nodup) (bound : ps.length ≤ 4096)
    (clean : Retains m.input.notes [] cap) (rev : m.input.reserved = 0#usize)
    (wait : Machine.Pending m.stack [returnRoot]) :
    ∃ q facts b, Parser.finish_head m text (clauseInfo m.input c) = .ok q ∧
      Machine.Pending q.stack (clauseStack (pendingFor m.input ps c facts b)) ∧
      facts.ordinary = true ∧ Checked q ps b ∧ Point p q.input (c.val+2) ∧
      Retains q.input.notes (headErrors ps (p.word 0).span) cap ∧
      q.input = {m.input with «at» := q.input.at, notes := q.input.notes} := by
  let r := bump m.input
  let a' := a.pos.next (by simp [closed])
  have close := a.pos.expect closed (by simp)
  have read : layout.Tape.at r.tape 0#usize = .ok (p.word 0) := a.pos.clean.toAligned.token _
  obtain ⟨facts,key,t,n,sig',ordinary,same,saved,history⟩ :=
    signature (m := {m with input := r}) len a.items a.len known unique bound a.pos.live clean
      (p.word 0).span
  let u := {m with input := {r with notes := n},tree := t}
  have beforeEq : Point p u.input (c.val+1) := ⟨a'.clean,a'.clock,a'.bound,a'.live⟩
  have marker : Parser.output_marker u (p.word 0).span true = .ok (none,u) := by
    simp [Parser.output_marker,beforeEq.test,next]
  let w := {u with input := bump u.input}
  have atBody : Point p w.input (c.val+2) := beforeEq.next (by simp [next])
  have bad := errorChange (c := c) clean rev history
  let st := clauseInfo m.input c
  have recovery :
      (if st.errors != core.num.Usize.saturating_sub w.input.notes.errors w.input.reserved then
        Result.ok (w.input,true)
       else do
        let b ← layout.Tape.faulty w.input.tape st.first st.close
        Result.ok (w.input,b)) = .ok (w.input,decide (1 < collectors ps)) := by
    have same' : (st.errors != core.num.Usize.saturating_sub w.input.notes.errors w.input.reserved) =
        decide (1 < collectors ps) := bad
    rw [same']
    have noneHere : layout.Tape.faulty w.input.tape st.first st.close = .ok false :=
      noFault atBody.clean (by have := a.pos.bound;omega) c
    cases decide (1 < collectors ps) <;> simp [noneHere]
  have shape : w.tree = {rootTree with patterns := w.tree.patterns} := by
    change t = {rootTree with patterns := t.patterns}
    conv => lhs;rw [same.1,a.tree]
  obtain ⟨d,v,family,groups,fresh,tables,order⟩ := freshFamily (m := w)
    (start := st) a.vacant rfl rfl rfl (by rw [shape];rfl)
  let x := {w with declarations := d,tree := {w.tree with groups := v}}
  obtain ⟨d',insert,stable,data⟩ := saveKey (m := x) fresh key (decide (1 < collectors ps))
  let y := {x with declarations := d'}
  have count : Fresh d' := by
    obtain ⟨table,pos,val⟩ := order
    refine ⟨?_,⟨table,?_,val⟩,data⟩
    · rw [stable];exact tables
    rw [stable];exact pos
  have stamp : y.tree = {rootTree with patterns := y.tree.patterns, groups := y.tree.groups} := by
    simp only [y,x]
    conv => lhs;rw [shape]
  have room : y.tree.bundles.val.length < Usize.max := by
    have := RustM2.room;rw [stamp];simp [rootTree,Arena.addBody,Arena.list,output,blank];omega
  obtain ⟨s,ready,rows⟩ := planRows (m := y) wait room st (decide (1 < collectors ps)) facts
  refine ⟨storeRows y room s,facts,_,?_,ready,ordinary,
    inserted (m := y) s stamp groups count saved rfl rfl room,atBody,history,rfl⟩
  have ge : ¬ m.input.at < st.close := by simp [UScalar.lt_equiv,a.pos.clock,st,clauseInfo]
  change Parser.finish_head m text st = _
  rw [Parser.finish_head,ite_eq_right ge,close]
  simp only [bind_ok]
  change layout.Tape.at (bump m.input).tape st.first = _ at read
  rw [read]
  simp only [bind_ok]
  have signature' : parser.signatures.Parser.signature {m with input := bump m.input}
      text st.parameters (p.word 0).span = .ok ((facts,key),u) := sig'
  simp [signature',marker]
  erw [beforeEq.expect next (by simp)]
  simp only [bind_ok,Reader.recovery_errors]
  simp at recovery
  erw [recovery]
  simp
  erw [family]
  simp
  simp at insert
  erw [insert]
  simp
  exact rows

end

/-! The full initial declaration dispatch reaches the first body token at the original stack depth. -/

section

variable {p : Page} {m q : Parser} {l : Nat} {text : Text}

open parser.declarations parser.declarations.groups diagnostics

variable {a : syntax.Application} {s : Span} {ts bs : List Tok} {o z e : Span} {r : Reader}
  {stack : Stack} {nums : Vec decimal.Magnitude}

theorem declaration (a : Point p r 0) (flat : r.nesting.val = 0)
    (depth : r.maximum.val = 8192) (noFill : r.fill = none)
    (owed : r.owed.paren.val = 0) (rev : r.reserved = 0#usize) (log : Retains r.notes [] 1000)
    (seg : Segment p 0 l (definition s o ts z e bs))
    (bounds : text.val.length ≤ 4096) (decl : NameAt text s)
    {ps : List syntax.Parameter} (limit : ps.length ≤ 4096)
    (names' : Elab.WellNamed text ps) (unique : (names text ps).Nodup)
    (seq : Head ts ps) (stack : Stack) (nums : Vec decimal.Magnitude)
    (pending : Machine.Pending stack [Machine.start])
    (silent : NoDeclarations p (2+ts.length+2)) :
    ∃ q u, Parser.drive (Machine.root r nums stack) text = Parser.drive q text ∧
      Machine.Pending q.stack (clauseStack u) ∧ Checked q ps u.rows ∧
      At p q (2+ts.length+2) ∧ Retains q.input.notes (headErrors ps s) 1000 ∧
      q.input.nesting.val = 0 ∧ q.input.maximum.val = 8192 ∧
      ∃ c facts b, u = pendingFor r ps c facts b ∧ facts.ordinary = true ∧
        (p.word 0).span = s ∧ Segment p (2+ts.length+2) l bs := by
  obtain ⟨c,m,start,index,h,same,closed,next,title,body⟩ :=
    readHead a (by omega) seg bounds decl limit names' seq stack nums
  obtain ⟨t,waiting,drive⟩ := start _ (show Machine.Pending (Machine.root r nums stack).stack
    [Machine.start] from pending)
  obtain ⟨v,left,link⟩ := nextFrame (m := {m with stack := t}) text h.pos.live waiting
  have state : Header p {m with stack := v} ps c.val := by
    rw [index]
    exact ⟨h.pos,h.vacant,h.tables,h.tree,h.len,h.items⟩
  have notes : Retains m.input.notes [] 1000 := by rw [same];exact log
  have noneHere : m.input.reserved = 0#usize := by rw [same];exact rev
  obtain ⟨q,facts,b,get,stack',ok,check,pos,history,back⟩ :=
    finishParameters state (by omega) closed next bounds names' unique limit notes noneHere left
  have step : Parser.drive {m with stack := t} text = Parser.drive q text :=
    link _ (by simp [dispatch,Parser.parse_body,get])
  have returns : q.input = {r with «at» := q.input.at,notes := q.input.notes} := by
    conv => lhs;rw [back]
    simp only
    conv => lhs;rw [same]
  rw [index] at pos body
  rw [title] at history
  refine ⟨q,_,drive.trans step,stack',check,⟨pos.clean,pos.clock,pos.bound,pos.live,
    by rw [returns];exact noFill,by rw [returns];exact le_of_eq (owed.trans flat.symm),silent⟩,
    history,by rw [returns];exact flat,by rw [returns];exact depth,c,facts,b,?_,ok,title,body⟩
  change pendingFor m.input ps c facts b = _
  rw [same]
  rfl

end

/-! The two-line source grammar establishes the real cursor positions, budgets, diagnostic history and absence of later declarations. -/

section

variable {p : Page} {i j k l : Nat} {text : Text}

variable {a : syntax.Application} {s z u : Span} {issue : Option Span} {ts bs : List Tok}
  {o e : Span} {params : List syntax.Parameter} {args : List syntax.Argument}
  {expr : syntax.Expression}

theorem countBinders (h : Head ts params) : params.length ≤ ts.length := by
  cases h with
  | nil => exact Nat.zero_le _
  | some items =>
    induction items with
    | one first => cases first <;> simp
    | more first _ ih => simp;omega

theorem skipTo {ts : List Tok} (quiet : Quiet ts) (tokens : Segment p i l ts)
    (tail : NoDeclarations p (i+ts.length)) : NoDeclarations p i := by
  intro j lo
  by_cases outside : i+ts.length ≤ j
  · exact tail _ outside
  have lt : j-i < ts.length := by omega
  have get := List.getElem?_eq_getElem lt
  generalize ts[j-i] = t at get
  obtain ⟨k,s⟩ := t
  have ne := quiet _ (List.mem_of_getElem? get)
  have read := (shown (tokens _ _ get)).1
  rw [Nat.add_sub_of_le lo] at read
  cases k <;> simp [read,printed] at ne ⊢
  rename_i b
  cases b <;> simp

theorem quietUse {c : Span} (items : Args z ts args issue) :
    Quiet (invocation c u ts z) :=
  ((show Quiet [⟨.Name,c⟩,⟨.Open,u⟩] from by simp [Quiet]).append (argsQuiet items)).append
    (by simp [Quiet])

theorem records (h : Closed text a issue) :
    headErrors a.parameters.val a.name ++ extra issue =
      recordFor (issueFor ⟨.Application a,issue⟩) := by
  by_cases gt : 1 < collectors a.parameters.val
  · have eq := h.recovery.resolve_left (by omega)
    simp [issueFor,headErrors,gt,eq,extra,recordFor]
  cases issue <;> simp [issueFor,headErrors,gt,extra,recordFor]

theorem scopeLines {c r : Span} {args' : List Tok}
    (stream : p.words.map observed = (definition s o ts r e bs).map (stamped l) ++
      (invocation c u args' z).map (stamped j)) (leaf : Leaf false bs expr)
    (items : Args z args' args issue) :
    Segment p 0 l (definition s o ts r e bs) ∧
    Segment p (2+ts.length+2+bs.length) j (invocation c u args' z) ∧
    (2+ts.length+2+bs.length)+1+1+args'.length+1 = p.words.length ∧
    NoDeclarations p (2+ts.length+2) := by
  have len : (definition s o ts r e bs).length + (invocation c u args' z).length =
      p.words.length := by simpa using congrArg List.length stream.symm
  have size : (definition s o ts r e bs).length = 2+ts.length+2+bs.length := by
    simp [definition];omega
  rw [size] at len
  have front : Segment p 0 l (definition s o ts r e bs) :=
    segment (p := p) [] ((invocation c u args' z).map (stamped j)) (by simpa using stream)
  have back : Segment p (2+ts.length+2+bs.length) j (invocation c u args' z) := by
    have result : Segment p ((definition s o ts r e bs).map (stamped l)).length j
        (invocation c u args' z) :=
      segment (p := p) _ [] (by simpa using stream)
    simpa [size] using result
  have body : Segment p (2+ts.length+2) l bs := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using front.append.2
  exact ⟨front,back,by simp [invocation] at len;omega,
    skipTo (leafQuiet leaf) body ((quietUse items).tail back len)⟩

end

end RustM3.Fragment
