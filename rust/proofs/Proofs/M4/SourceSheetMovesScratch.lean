import Proofs.M4.SourceSheetMovesUnused

/-! The argument enclosure is still in the raw body table. Follow
the call tail of Fragment.Call and the last row of Fragment.Complete,
retaining the enclosure address through publication. -/

namespace RustM4.Sheet.SourceSheetMoves.Scratch

open Aeneas.Std katlang_kernel lexer RustM2 RustM3 RustM3.Fragment
open Layout parser Machine Recovery reader recovery

def Holds (t : raw.Tree) (n : raw.Node) : Prop :=
  ∃ (i : Nat), ∃ body e f, t.bodies.val[i]? = some body ∧ t.nodes.val[n.val]? = some e ∧
    e.form = .Call f body.output

def Shared (t : raw.Tree) : Prop :=
  ∃ body n, t.bodies.val[0]? = some body ∧ Fields t body.output [n] ∧ Holds t n

section

variable {p : Page} {m q : Parser} {i k l : Nat} {text : Text} {xs : List Action}

open parser.expression diagnostics

variable {room : Space m} {args : List syntax.Argument} {ts : List Tok} {issue : Option Span}
  {ds : List Diagnostic} {cap : Nat} {s u v : Span} {y : Parser} {n : raw.Node} {t r : raw.Tree}
  {b : raw.Bundle}

private theorem close {id : raw.Node}
    (h : Served p m room (inside m (opening m.input 1#usize) false room)
      y (i+1) k args issue ds cap)
    (a : At p m i) (fit : m.input.nesting.val+(1#usize).val ≤ m.input.maximum.val)
    (cl : (p.word (i+1+k)).kind = .RParen) (span : (p.word (i+1+k)).span = v)
    (target : namedNode m.tree id s)
    (storage : (charge m + 8 + 4*k : Nat) ≤ Usize.max) :
    ∃ z n, Steps text y
      (.Expr (.Body (.Arguments (.Call id)) (Arena.fresh m.tree.bodies) m.input.at)::xs)
      z xs ∧ Trip (notesAt m z.input.notes) z (i+1+k+1) (k+2) ∧
      Retains z.input.notes (ds ++ extra issue) cap ∧ z.result = some n ∧
      Holds z.tree n := by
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
  have path : Trip (notesAt m y.input.notes) z (i+1+k+1) (k+2) := by
    refine ⟨(h.toGrows.replace _ r).trans growth,?_,(h.toAt.next (by simp [cl])).2,rfl⟩
    change charge z = charge y + 1 at cost
    change charge z ≤ charge m + _
    omega
  refine ⟨z,Arena.fresh y.tree.nodes,done,path,h.saved,rfl,?_⟩
  exact ⟨_,_,_,id,env.scope,Arena.newest _ _ size,rfl⟩

private theorem invocationTail (a : At p m i) (range : p.words.length ≤ 4096)
    (items : Args v ts args issue) (seg : Segment p i l (invocation s u ts v))
    (kept : Retains m.input.notes ds cap) (bound : ds.length < Usize.max)
    (fits : (m.input.nesting.val+3+2*ts.length : Nat) ≤ m.input.maximum.val)
    (storage : (charge m + 12 + 4*ts.length : Nat) ≤ Usize.max)
    (space : xs.length+8*ts.length+14 ≤ Usize.max) :
    ∃ z n, Steps text m (.Expr .Primary::.Expr .Postfix::xs)
      z (.Expr .Postfix::xs) ∧ Trip (notesAt m z.input.notes) z (i+1+1+ts.length+1)
        (1+(ts.length+2)) ∧ Retains z.input.notes (ds ++ extra issue) cap ∧
      z.result = some n ∧
      Holds z.tree n := by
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
  obtain ⟨z,k,close,d,log,done,guarded⟩ := close (xs := .Expr .Postfix::xs) supply
    (text := text) atQ fit cl right node (by omega)
  exact ⟨z,k,first.trans (start.trans (run.trans close)),(path.notes _).trans d,log,done,guarded⟩

private theorem readApplication (a : At p m i) (range : p.words.length ≤ 4096)
    (items : Args v ts args issue) (seg : Segment p i l (invocation s u ts v))
    (end' : i+1+1+ts.length+1 = p.words.length)
    (kept : Retains m.input.notes ds cap) (bound : ds.length < Usize.max)
    (fits : (m.input.nesting.val+5+2*ts.length : Nat) ≤ m.input.maximum.val)
    (storage : (charge m + 12 + 4*ts.length : Nat) ≤ Usize.max)
    (space : xs.length+8*ts.length+18 ≤ Usize.max) :
    ∃ z n, Steps text m (.Expr (.Expression 0#usize)::xs) z xs ∧
      Trip (notesAt m z.input.notes) z p.words.length (1+(ts.length+2)) ∧
      Retains z.input.notes (ds ++ extra issue) cap ∧ z.result = some n ∧
      Holds z.tree n := by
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
    raised range items seg kept bound f storage (by simp [tailFrames,operators];omega)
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

section

variable {p : Page} {m q : Parser} {i l : Nat} {text : Text} {xs : List Action}

open parser.declarations parser.declarations.groups diagnostics

variable {a : syntax.Application} {n : raw.Node} {issue : Option Span}

private structure Final (m : Parser) (a : syntax.Application) : Prop where
  saved : Registered m a
  result : ∃ n, Scope m.tree 0#usize [] n ∧ Holds m.tree n

private theorem supplyRow {ts : List Tok} {u z : Span}
    (here : At p m i) (f : FiledRow m a.parameters.val a.body a.name)
    (seg : Segment p i l (invocation a.callee u ts z)) (cases' : Args z ts a.arguments.val issue)
    (later : (p.word i).line.val ≠ (p.word (i-1)).line.val)
    (end' : i+1+1+ts.length+1 = p.words.length) (range : p.words.length ≤ 4096)
    (log : Retains m.input.notes (headErrors a.parameters.val a.name) 1000)
    (flat : m.input.nesting.val = 0) (depth : m.input.maximum.val = 8192)
    (room : charge m ≤ 7+4*4096) :
    ∃ q, Steps text m [returnRoot] q [returnRoot] ∧ At p q p.words.length ∧
      Retains q.input.notes (headErrors a.parameters.val a.name ++ extra issue) 1000 ∧
      Final q a := by
  have huge := RustM2.room
  have name' : (p.word i).kind = .Identifier := by
    simp only [invocation,List.cons_append] at seg
    exact (shown seg.cons.1).1
  have start := f.parent.start (text := text) (scope := occupied rootScope) here
    (by simp [name',starts]) (.inr later)
  have length : (headErrors a.parameters.val a.name).length < Usize.max := by
    unfold headErrors;split <;> simp <;> omega
  obtain ⟨q,n,read,d,history,done,guarded⟩ := readApplication (text := text)
    (xs := rowFrames baseBody (occupied rootScope)) here range cases' seg end' log length
    (by omega) (by omega) (by simp [rowFrames];omega)
  have endPos := (here.notes _).travel d (by omega) (le_refl _)
  have eof := (p.final p.words.length).mpr (le_refl _)
  have g : Grows m q := d.toGrows.replace m.input q.input
  obtain ⟨v,put,all⟩ := (f.parent.grow g).commit (text := text) (xs := [returnRoot])
    endPos done .Many (by simp [eof]) (.inl (by simp [eof,starts]))
  exact ⟨_,start.trans (read.trans put),endPos.deposit _ _,history,
    protectedClause f g v,n,all,guarded⟩

end

section

variable {p : Page} {m q : Parser} {i j k l : Nat} {text : Text} {xs : List Action}

open parser.declarations parser.declarations.groups diagnostics

variable {a app : syntax.Application} {s : Span} {n : raw.Node} {issue : Option Span}

private theorem publish (h : Final m a) :
    ∃ t, Parser.complete_groups m (occupied rootScope) = .ok {m with tree := t} ∧ Shared t := by
  obtain ⟨n,⟨s,get,_,_,decls,fields⟩,i,w,e,f,body,node,term⟩ := h.result
  obtain ⟨x,idx,_⟩ := h.saved.group
  let v := setGroup m.tree 0#usize (ordinaryGroup x)
  let d := raw.Declaration.Clauses 0#usize
  have huge := RustM2.room
  have room : s.declarations.val.length < Usize.max := by rw [decls];simp;omega
  let s' := {s with declarations := Arena.snoc s.declarations d room}
  let t := {v with bodies := write v.bodies 0#usize s'}
  have commit : raw.Tree.declare v 0#usize d = .ok t := Arena.declare (t := v) get d room
  have exec := organize h.saved.order (assignGroup h.saved.info idx) commit

  refine ⟨t,exec,s',n,Arena.written get s',fields,i,?_⟩
  by_cases eq : i = 0
  · subst i
    cases Option.some.inj (body.symm.trans get)
    exact ⟨s',e,f,Arena.written get s',node,term⟩
  exact ⟨w,e,f,(Arena.untouched v.bodies 0#usize s' i eq).trans body,node,term⟩

private theorem closeScope (a : At p m p.words.length) (h : Final m app)
    (wait : Machine.Pending m.stack [returnRoot]) (text : Text) :
    ∃ t, Parser.drive m text = .ok t ∧ Shared t.tree := by
  obtain ⟨s,last,step⟩ := nextFrame text a.live wait
  let q := {m with stack := s}
  have rest : Final q app := by
    obtain ⟨⟨order,info,saved⟩,result⟩ := h
    exact ⟨⟨order,info,saved⟩,result⟩
  obtain ⟨t,run,ok⟩ := publish rest
  let z := {q with tree := t}
  have done : Parser.drive m text = Parser.drive z text := by
    apply step
    simp [dispatch,Parser.parse_body,Parser.row,current a.clean.toAligned,sameKind,
      a.endKind,returnRoot]
    exact run
  exact ⟨z,done.trans (return_empty text last),ok⟩

theorem shared {d} (input : Input text ⟨.Application a,issue⟩)
    (read : parser.parse text MAX_NOTICES .Native = .ok d) : Shared d.tree := by
  obtain ⟨p,t,o,s,bag,nums,parse,clean,script',size,owed,stack,log,_⟩ :=
    prepared input MAX_NOTICES .Native
  obtain ⟨ts,lex,gram⟩ := input.grammar
  have source := Elab.facts input.length lex gram
  have closed : Closed text a issue := input.closed
  have small := size.trans input.length
  rw [parse] at read
  cases script' with
  | @use first second n u end' eq callee left z ps bs args _ params body arguments
      head leaf items later stream =>
    let app : syntax.Application := ⟨n,params,body,callee,RustM2.extent callee z,arguments⟩
    obtain ⟨front,back,len,silent⟩ := scopeLines stream leaf items
    let r := Recovery.initial t bag .Native o
    have begin : Point p r 0 := ⟨clean,by simp [r,Recovery.initial],Nat.zero_le _,rfl⟩
    have count := countBinders head
    have few : params.val.length ≤ 4096 := by omega
    obtain ⟨m,waiting,drive,ready,checked,atBody,notes,flat,max,c,facts,b,form,ok,title,region⟩ :=
      declaration begin rfl rfl rfl (by simp [r,Recovery.initial,owed.paren]) rfl
        (by simpa [r,Recovery.initial,MAX_NOTICES] using log) front input.length source.decl
        few source.parameters closed.unique head s nums stack silent
    subst waiting
    have callTokens : Segment p (2+ps.length+2+bs.length) second
        (⟨.Name,callee⟩ :: (⟨.Open,left⟩ :: (args ++ [⟨.Close,z⟩]))) := by
      simpa [invocation] using back
    obtain ⟨kind,newLine⟩ := onNextLine region (leafLength leaf) later callTokens
    obtain ⟨q,bodyRun,returning,atCall,quiet,base,limit,cost,filed⟩ :=
      declarationBody (text := text) atBody ready checked ok leaf region kind newLine
        (by omega) small flat max
    rw [title] at filed
    obtain ⟨w,run,atLast,_,row⟩ := supplyRow (text := text) (a := app) atCall filed
      back items newLine len small (by rw [quiet];exact notes) base limit cost
    obtain ⟨v,pending,call⟩ := run _ returning
    have atEnd : At p {w with stack := v} p.words.length :=
      ⟨atLast.clean,atLast.clock,atLast.bound,atLast.live,atLast.fill,atLast.nested,atLast.quiet⟩
    have retained : Final {w with stack := v} app := by
      obtain ⟨⟨order,info,saved⟩,result⟩ := row
      exact ⟨⟨order,info,saved⟩,result⟩

    obtain ⟨z',finished,root⟩ := closeScope atEnd retained pending text
    rw [ParserRoom.arena (drive.trans (bodyRun.trans (call.trans finished))) read]
    exact root

end
end RustM4.Sheet.SourceSheetMoves.Scratch
