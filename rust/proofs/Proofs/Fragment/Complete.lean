import Proofs.Fragment.Store

/-! The definition body and the next line are separate, with clauses and diagnostics both carried forward. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

section

variable {p : Page} {m q : Parser} {i j l : Nat} {text : Text}

open parser.declarations parser.declarations.groups diagnostics

variable {ps : List syntax.Parameter} {b : raw.Bundle} {e : syntax.Expression}
  {facts : parser.signatures.Facts} {ts : List Tok} {c : layout.Index} {r : Reader} {s : Span}

theorem declarationBody (a : At p m i)
    (wait : Machine.Pending m.stack (clauseStack (pendingFor r ps c facts b)))
    (checked : Checked m ps b) (ok : facts.ordinary = true)
    (leaf : Leaf false ts e) (seg : Segment p i l ts)
    (next : (p.word (i+ts.length)).kind = .Identifier)
    (later : (p.word (i+ts.length)).line.val ≠ (p.word (i+ts.length-1)).line.val)
    (end' : i+ts.length ≤ p.words.length) (size : p.words.length ≤ 4096)
    (flat : m.input.nesting.val = 0) (depth : m.input.maximum.val = 8192) :
    ∃ q, Parser.drive m text = Parser.drive q text ∧ Machine.Pending q.stack [returnRoot] ∧
      At p q (i+ts.length) ∧ q.input.notes = m.input.notes ∧ q.input.nesting.val = 0 ∧
      q.input.maximum.val = 8192 ∧ charge q ≤ 7+4*4096 ∧ FiledRow q ps e (p.word 0).span := by
  let u := pendingFor r ps c facts b
  have huge := RustM2.room
  obtain ⟨z,n,move,stop,same,cost,row⟩ :=
    bodyRow (text := text) (u := u) a checked leaf seg next later end' size flat depth
  obtain ⟨t,ready,drive⟩ := move _ wait
  obtain ⟨v,left,link⟩ := nextFrame (m := {z with stack := t}) text stop.live ready
  let w := {z with stack := v}
  have pos : At p w (i+ts.length) :=
    ⟨stop.clean,stop.clock,stop.bound,stop.live,stop.fill,stop.nested,stop.quiet⟩
  have stored : ClauseRow w ps b n e := by
    obtain ⟨g,f,a,s,⟨parent,block,decls,o,ne,fields⟩,site,expr⟩ := row
    exact ⟨g,f,a,s,⟨parent,block,decls,o,ne,fields⟩,site,expr⟩
  obtain ⟨tree,d,run,final,size'⟩ :=
    putClause pos stored (by change charge z < Usize.max;omega) r c ok
  let q := {w with tree := tree,declarations := d}
  have step : Parser.drive {z with stack := t} text = Parser.drive q text :=
    link _ (by simp [dispatch,Parser.parse_body];exact run)
  refine ⟨q,drive.trans step,left,⟨stop.clean,stop.clock,stop.bound,stop.live,stop.fill,stop.nested,
    stop.quiet⟩,?_,?_,?_,?_,final⟩
  · change z.input.notes = _;rw [same]
  · change z.input.nesting.val = _;rw [same];exact flat
  · change z.input.maximum.val = _;rw [same];exact depth
  change charge q = charge z + 2 at size'
  omega

theorem onNextLine {u : Span} {us : List Tok} (tokens : Segment p i l ts)
    (notEmpty : 0 < ts.length) (line : l < j)
    (first : Segment p (i+ts.length) j (⟨.Name,u⟩::us)) :
    (p.word (i+ts.length)).kind = .Identifier ∧
    (p.word (i+ts.length)).line.val ≠ (p.word (i+ts.length-1)).line.val := by
  obtain ⟨kind,_,line'⟩ := shown first.cons.1
  let last := ts[ts.length-1]'(by omega)
  have read : ts[ts.length-1]? = some last := List.getElem?_eq_getElem (by omega)
  have stop : (p.word (i+(ts.length-1))).line.val = l :=
    congrArg Stamp.line (tokens _ _ read)
  rw [show i+(ts.length-1) = i+ts.length-1 by omega] at stop
  exact ⟨kind,by omega⟩

end

/-! The use site cannot overwrite the stored clause when its own output is committed, including a recovered last argument. -/

section

variable {p : Page} {m q : Parser} {i l : Nat} {text : Text} {xs : List Action}

open parser.declarations parser.declarations.groups diagnostics

variable {a : syntax.Application} {n : raw.Node} {issue : Option Span}

structure Registered (m : Parser) (a : syntax.Application) : Prop where
  order : Ordered m.declarations
  info : ∃ facts : parser.signatures.Facts, facts.ordinary = true ∧ Filed m.declarations facts
  group : ∃ x, m.tree.groups.val[0]? = some (oneClause x) ∧ x.name = a.name ∧ x.public = false ∧
    x.marker = none ∧ x.recovered = decide (1 < collectors a.parameters.val) ∧
    Formals m.tree x.parameters (recovered false a.parameters.val) ∧ x.body.val ≠ 0 ∧
    SafeBody m.tree x.body a.body

theorem protectedClause {a : syntax.Application} (h : FiledRow m a.parameters.val a.body a.name)
    (g : Grows m q) (v : Vec raw.Node) :
    Registered (deposit q baseBody.output v) a := by
  obtain ⟨tab,slot,contents⟩ := h.order
  obtain ⟨facts,ok,fam,pos,info⟩ := h.info
  obtain ⟨x,idx,title,vis,sp,recov,⟨ws,atP,params⟩,other,body⟩ := h.group
  refine ⟨⟨tab,g.tables _ _ slot,contents⟩,⟨facts,ok,fam,?_,info⟩,x,?_,title,vis,sp,recov,
    ⟨ws,?_,params⟩,other,body.keep g.bodies ?_ g.nodes⟩
  · simp [deposit,g.families,pos]
  · simp [deposit,g.groups,idx]
  · simp [deposit,g.patterns,atP]
  intro i w nz get
  exact (Arena.untouched q.tree.bundles baseBody.output v i nz).trans (g.bundles i _ get)

structure Returned (m : Parser) (a : syntax.Application) (issue : Option Span) : Prop where
  saved : Registered m a
  result : ∃ n, Scope m.tree 0#usize [] n ∧
    ∀ t, Retained m.tree t baseBody.output → Supplied t n a.callee a.site a.arguments.val issue

theorem supplyRow {ts : List Tok} {u z : Span}
    (here : At p m i) (f : FiledRow m a.parameters.val a.body a.name) (site : a.site = extent a.callee z)
    (seg : Segment p i l (invocation a.callee u ts z)) (cases' : Args z ts a.arguments.val issue)
    (later : (p.word i).line.val ≠ (p.word (i-1)).line.val)
    (end' : i+1+1+ts.length+1 = p.words.length) (range : p.words.length ≤ 4096)
    (log : Retains m.input.notes (headErrors a.parameters.val a.name) 1000)
    (flat : m.input.nesting.val = 0) (depth : m.input.maximum.val = 8192)
    (room : charge m ≤ 7+4*4096) :
    ∃ q, Steps text m [returnRoot] q [returnRoot] ∧ At p q p.words.length ∧
      Retains q.input.notes (headErrors a.parameters.val a.name ++ extra issue) 1000 ∧
      Returned q a issue := by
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
    f.parent.low (by omega) (by omega) (by simp [rowFrames];omega)
  have endPos := (here.notes _).travel d (by omega) (le_refl _)
  have eof := (p.final p.words.length).mpr (le_refl _)
  have g : Grows m q := d.toGrows.replace m.input q.input
  obtain ⟨v,put,all⟩ := (f.parent.grow g).commit (text := text) (xs := [returnRoot])
    endPos done .Many (by simp [eof]) (.inl (by simp [eof,starts]))
  exact ⟨_,start.trans (read.trans put),endPos.deposit _ _,history,
    protectedClause f g v,n,all,fun t hold => by rw [site];exact guarded t ((Retained.write q _ _).trans hold)⟩

end

/-! A lone binding clause becomes ordinary at the end of the enclosing scope. Both the call and its declaration survive publication. -/

section

variable {m : Parser} {i : Nat}

open parser.declarations parser.declarations.groups

variable {a : syntax.Application} {s : Span} {n : raw.Node} {issue : Option Span}

def ordinaryGroup (x : raw.Clause) := {oneClause x with grouping := raw.Grouping.Ordinary}

theorem assignGroup {x : raw.Clause}
    (info : ∃ facts : parser.signatures.Facts, facts.ordinary = true ∧ Filed m.declarations facts)
    (get : m.tree.groups.val[0]? = some (oneClause x)) :
    Parser.complete_group m 0#usize = .ok {m with tree := setGroup m.tree 0#usize (ordinaryGroup x)} := by
  obtain ⟨facts,ok,fam,pos,exactly⟩ := info
  have count : alloc.vec.Vec.len (oneClause x).branches = 1#usize :=
    UScalar.eq_of_val_eq (by simp [oneClause,Arena.list,noClauses])
  have family : Declarations.family m.declarations 0#usize = .ok fam := by
    simp [Declarations.family,readAt,pos]
  have first : Family.impl.facts fam 0#usize = .ok facts := by
    simp [Family.impl.facts,readAt,exactly]
  simp [Parser.complete_group,clausesAt (idx := 0#usize) get,count,family,first,
    ok,writableGroup (idx := 0#usize) get,ordinaryGroup]

theorem organize {t v : raw.Tree} (order : Ordered m.declarations)
    (classify : Parser.complete_group m 0#usize = .ok {m with tree := t})
    (add : raw.Tree.declare t 0#usize (.Clauses 0#usize) = .ok v) :
    Parser.complete_groups m (occupied rootScope) = .ok {m with tree := v} := by
  obtain ⟨tab,slot,items⟩ := order
  have head : Declarations.table m.declarations 0#usize = .ok tab := by
    simp [Declarations.table,readAt,slot]
  have atZero : Declarations.ordered m.declarations (occupied rootScope) 0#usize = .ok 0#usize := by
    simp [Declarations.ordered,occupied,rootScope,Machine.frame,head,readAt,items]
  have count : alloc.vec.Vec.len tab.order = 1#usize :=
    UScalar.eq_of_val_eq (by simp [items])
  simp only [rootScope,Machine.frame,occupied] at atZero
  simp only [Parser.complete_groups,rootScope,Machine.frame,occupied,head,count,bind_ok]
  rw [Parser.complete_groups_loop]
  have less : 0#usize < 1#usize := by simp [UScalar.lt_equiv]
  simp only [ite_eq_left less,atZero,bind_ok]
  erw [classify]
  simp only [bind_ok,add,lift]
  rw [Parser.complete_groups_loop]
  have := RustM2.room
  simp [UScalar.lt_equiv,add_val 0#usize 1#usize (by simp;omega)]

theorem publish (h : Returned m a issue) :
    ∃ t, Parser.complete_groups m (occupied rootScope) = .ok {m with tree := t} ∧
      ParsedRoot t 0#usize ⟨.Application a,issue⟩ := by
  obtain ⟨n,⟨s,get,plain,opened,decls,fields⟩,supply⟩ := h.result
  obtain ⟨x,idx,title,vis,sp,recov,⟨ws,atP,params⟩,other,body⟩ := h.saved.group
  let v := setGroup m.tree 0#usize (ordinaryGroup x)
  let d := raw.Declaration.Clauses 0#usize
  have huge := RustM2.room
  have room : s.declarations.val.length < Usize.max := by rw [decls];simp;omega
  let s' := {s with declarations := Arena.snoc s.declarations d room}
  let t := {v with bodies := write v.bodies 0#usize s'}
  have commit : raw.Tree.declare v 0#usize d = .ok t := Arena.declare (t := v) get d room
  have exec := organize h.saved.order (assignGroup h.saved.info idx) commit
  obtain ⟨z,u,site,block,o,empty,output,row,_,_⟩ := body
  have inside : Scope t x.body [] z := by
    obtain ⟨a,pos,os⟩ := o
    obtain ⟨b,read,els⟩ := output
    exact ⟨u,(Arena.untouched v.bodies 0#usize s' _ other).trans site,block,⟨a,pos,os⟩,empty,b,read,els⟩
  have root' : Scope t 0#usize [d] n := by
    obtain ⟨a,pos,os⟩ := opened
    obtain ⟨b,read,els⟩ := fields
    exact ⟨s',Arena.written get s',plain,⟨a,pos,os⟩,by simp [s',Arena.list,decls],b,read,els⟩
  have all : Committed t 0#usize a := by
    exact ⟨ordinaryGroup x,x,Arena.written (i := 0#usize) idx _,rfl,rfl,rfl,
      by simp [ordinaryGroup,oneClause,Arena.list,noClauses],title,vis,sp,recov,
      ⟨ws,atP,params⟩,z,inside,row.old rfl⟩
  have retain := supply t ⟨.refl _,fun _ _ _ a => a⟩
  exact ⟨t,exec,.call root' all retain⟩

end

end RustM3.Fragment
