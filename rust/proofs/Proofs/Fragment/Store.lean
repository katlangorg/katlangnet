import Proofs.Fragment.Rows

/-! Consume exactly one definition row. A call on a subsequent physical line remains the next item of its parent. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

section

variable {p : Page} {m q : Parser} {i l : Nat} {text : Text} {xs : List Action}

open parser.declarations parser.declarations.groups diagnostics

variable {ps : List syntax.Parameter} {b : raw.Bundle} {n : raw.Node} {e : syntax.Expression}
  {ts : List Tok} {u : groups.Pending}

def BlankEntry (d : Declarations) :=
  ∃ f, d.families.val[0]? = some f ∧ f.facts.val = [] ∧ f.reference = none ∧ f.catch = none

structure ClauseRow (m : Parser) (ps : List syntax.Parameter) (b : raw.Bundle)
    (n : raw.Node) (e : syntax.Expression) : Prop where
  order : Ordered m.declarations
  blank : BlankEntry m.declarations
  groups : m.tree.groups.val[0]? = some noClauses
  formals : Formals m.tree 0#usize (recovered false ps)
  parent : Unfilled m 0#usize baseBody []
  fields : Fields m.tree b [n]
  expr : Expression m.tree false n e

theorem Unfilled.outside (f : Unfilled m 0#usize baseBody [])
    (ne : b.val ≠ baseBody.output.val ∧ b.val ≠ baseBody.opens.val) (v : Vec raw.Node) :
    Unfilled (deposit m b v) 0#usize baseBody [] := by
  obtain ⟨o,get,noneHere⟩ := f.opens
  obtain ⟨r,site,empty⟩ := f.fields
  exact ⟨f.scope,f.block,f.decls,
    ⟨o,(Arena.untouched _ _ _ _ ne.2.symm).trans get,noneHere⟩,f.separate,r,
    (Arena.untouched _ _ _ _ ne.1.symm).trans site,empty⟩

theorem bodyRow (a : At p m i) (checked : Checked m ps u.rows)
    (leaf : Leaf false ts e) (seg : Segment p i l ts)
    (next : (p.word (i+ts.length)).kind = .Identifier)
    (later : (p.word (i+ts.length)).line.val ≠ (p.word (i+ts.length-1)).line.val)
    (end' : i+ts.length ≤ p.words.length) (size : p.words.length ≤ 4096)
    (flat : m.input.nesting.val = 0) (depth : m.input.maximum.val = 8192) :
    ∃ q n, Steps text m (clauseStack u) q [.Body (.Clause u),returnRoot] ∧
      At p q (i+ts.length) ∧ q.input = {m.input with «at» := q.input.at} ∧
      charge q ≤ 5+4*ts.length ∧ ClauseRow q ps u.rows n e := by
  let tail := [Action.Body (.Clause u),returnRoot]
  have huge := RustM2.room
  have init := rows (text := text) (xs := tail) a.live u.rows .One (by simp [tail];omega)
  obtain ⟨q,n,read,item⟩ := readExpression (text := text) (xs := .Expr (.More u.rows .One)::tail)
    leaf (readLeaf p leaf) seg a end' (by simp [Machine.Boundary,next]) (by omega)
    (by rw [checked.cost];omega) (by simp [tail];omega)
  obtain ⟨v,get,empty⟩ := checked.fields
  have site := item.bundles _ _ get
  have atNext := a.travel item.toTrip (Nat.le_add_right _ _) end'
  have room : v.val.length < Usize.max := by rw [empty];simp;omega
  have put := putLast (text := text) (xs := tail) (out := u.rows)
    atNext.clean.toAligned atNext.live item.last site room .One
    (by simp [atNext.clock,next]) (by simp [atNext.clock,next])
    (.inr ⟨rfl,by rw [atNext.clean.left,atNext.clock];exact later⟩)
  let new := Arena.snoc v n room
  have row := (item.row.put u.rows (List.getElem?_eq_some_iff.mp get).choose new).represents
  have cost := item.cost
  rw [checked.cost] at cost
  obtain ⟨t,slot,order⟩ := checked.free.order
  obtain ⟨f,result,properties⟩ := checked.free.data
  refine ⟨deposit q u.rows new,n,init.trans (read.trans put),atNext.deposit _ _,item.returns,
    by rw [depositCharge];exact cost,⟨⟨t,item.tables _ _ slot,order⟩,
      ⟨f,?_,properties⟩,?_,?_,(checked.parent.grow item.toGrows).outside checked.distinct new,
      ⟨new,Arena.written site new,by simp [new,Arena.list,empty]⟩,row⟩⟩
  · simp [deposit,item.families,result]
  · simp [deposit,item.groups,checked.groups]
  obtain ⟨v,read,valid⟩ := checked.formals
  exact ⟨v,by simpa [deposit,item.patterns] using read,valid⟩

end

/-! The branch body gains a new algorithm scope. Neither the root nor the expression it contains changes identity. -/

section

variable {m q : Parser} {i : Nat}

open parser.declarations parser.declarations.groups

variable {ps : List syntax.Parameter} {b : raw.Bundle} {n : raw.Node} {e : syntax.Expression}
  {body : raw.Body} {t v : raw.Tree}

theorem Expression.old (h : Expression t false n e) (same : v.nodes = t.nodes) :
    Expression v false n e := by
  cases h with
  | literal a =>
    obtain ⟨i,get⟩ := a
    exact .literal ⟨i,by rw [same];exact get⟩
  | param a =>
    obtain ⟨i,get⟩ := a
    exact .param ⟨i,by rw [same];exact get⟩

theorem Expression.plain (h : Expression m.tree false n e) (items : Fields m.tree b [n])
    (bodies : m.tree.bodies.val.length < Usize.max) (bundles : m.tree.bundles.val.length < Usize.max) :
    Parser.output_body m b =
      .ok (Arena.fresh m.tree.bodies,{m with tree := Arena.addBody m.tree b false bodies bundles}) := by
  obtain ⟨v,get,one⟩ := items
  have just : raw.Tree.only m.tree b = .ok (some n) := by
    simp [raw.Tree.only,raw.Tree.size,raw.Tree.item,readAt,get,one,eqval]
  cases h with
  | @literal _ _ v _ h =>
    obtain ⟨i,item⟩ := h
    cases v <;> simp [Parser.output_body,just,Arena.expr item,constant,Arena.body _ _ _ bodies bundles]
  | param h =>
    obtain ⟨i,item⟩ := h
    simp [Parser.output_body,just,Arena.expr item,Arena.body _ _ _ bodies bundles]

def SafeBody (t : raw.Tree) (body : raw.Body) (e : syntax.Expression) :=
  ∃ n s, t.bodies.val[body.val]? = some s ∧ s.written_block = false ∧
    Fields t s.opens [] ∧ s.declarations.val = [] ∧ Fields t s.output [n] ∧
    Expression t false n e ∧ s.opens.val ≠ 0 ∧ s.output.val ≠ 0

theorem SafeBody.keep {t v : raw.Tree} (h : SafeBody t body e)
    (bodies : Keeps t.bodies v.bodies)
    (bundles : ∀ i w, i ≠ 0 → t.bundles.val[i]? = some w → v.bundles.val[i]? = some w)
    (nodes : Keeps t.nodes v.nodes) : SafeBody v body e := by
  obtain ⟨n,s,site,block,⟨o,os,empty⟩,decls,⟨u,atU,contents⟩,expr,lo,hi⟩ := h
  refine ⟨n,s,bodies _ _ site,block,⟨o,bundles _ _ lo os,empty⟩,decls,
    ⟨u,bundles _ _ hi atU,contents⟩,?_,lo,hi⟩
  cases expr with
  | literal a =>
    obtain ⟨i,get⟩ := a
    exact .literal ⟨i,nodes _ _ get⟩
  | param a =>
    obtain ⟨i,get⟩ := a
    exact .param ⟨i,nodes _ _ get⟩

structure Selected (m : Parser) (ps : List syntax.Parameter) (body : raw.Body) (e : syntax.Expression) :
    Prop where
  groups : m.tree.groups.val[0]? = some noClauses
  formals : Formals m.tree 0#usize (recovered false ps)
  parent : Unfilled m 0#usize baseBody []
  result : SafeBody m.tree body e
  away : body.val ≠ 0

theorem clauseOutput (row : ClauseRow m ps b n e) (room : charge m < Usize.max) :
    ∃ t body, Parser.output_body m b = .ok (body,{m with tree := t}) ∧
      t.nodes = m.tree.nodes ∧ Selected {m with tree := t} ps body e ∧
      charge {m with tree := t} = charge m + 2 := by
  have less := room
  unfold charge at less
  have bodies : m.tree.bodies.val.length < Usize.max := by omega
  have bundles : m.tree.bundles.val.length < Usize.max := by omega
  let s := Arena.vacant b (Arena.fresh m.tree.bundles) false
  let t := Arena.addBody m.tree b false bodies bundles
  let q := {m with tree := t}
  obtain ⟨o,site,clear⟩ := row.parent.opens
  obtain ⟨u,last,empty⟩ := row.parent.fields
  obtain ⟨v,pos,items⟩ := row.fields
  have original := (List.getElem?_eq_some_iff.mp row.parent.scope).choose
  have kept : Unfilled q 0#usize baseBody [] :=
    ⟨Arena.earlier row.parent.scope s bodies,row.parent.block,row.parent.decls,
      ⟨o,Arena.earlier site _ bundles,clear⟩,row.parent.separate,u,Arena.earlier last _ bundles,empty⟩
  refine ⟨_,_,row.expr.plain row.fields bodies bundles,rfl,
    ⟨row.groups,row.formals,kept,⟨n,s,Arena.newest _ _ bodies,rfl,
      ⟨_,Arena.newest _ _ bundles,rfl⟩,rfl,⟨v,Arena.earlier pos _ bundles,items⟩,row.expr.old rfl,?_,?_⟩,?_⟩,?_⟩
  · change (Arena.fresh m.tree.bundles).val ≠ 0
    rw [Arena.index];exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) row.parent.low)
  · change b.val ≠ 0
    intro eq
    change m.tree.bundles.val[0]? = some u at last
    rw [eq,last] at pos
    cases pos
    simp [empty] at items
  · rw [Arena.index];simp at original;omega
  simp [charge,Arena.addBody,Arena.list];omega

end

/-! Indexed storage for a single clause, including the complete head extent, body extent and recovery flag. -/

section

variable {p : Page} {m : Parser} {i k : Nat}

open parser.declarations parser.declarations.groups

variable {t : raw.Tree} {g : raw.Clauses} {idx : Usize} {ps : List syntax.Parameter}
  {e : syntax.Expression} {body : raw.Body} {facts : parser.signatures.Facts}

def setGroup (t : raw.Tree) (idx : raw.Group) (g : raw.Clauses) :=
  {t with groups := write t.groups idx g}

theorem writableGroup (get : t.groups.val[idx.val]? = some g) :
    Tree.clauses_mut t idx = .ok (g,setGroup t idx) := by
  have location := update t.groups idx
  simp only [alloc.vec.Vec.deref_mut] at location
  simp [Tree.clauses_mut,lift,alloc.vec.Vec.deref_mut,location,get]
  rfl

theorem clausesAt (get : t.groups.val[idx.val]? = some g) :
    Tree.clauses t idx = .ok g := by simp [Tree.clauses,readAt,get]

theorem arity {a : raw.Patterns} (stored : Formals t a ps) :
    ∃ k, raw.Tree.arity t a = .ok k := by
  obtain ⟨v,get,_⟩ := stored
  exact ⟨alloc.vec.Vec.len v,by simp [raw.Tree.arity,raw.Tree.pattern_list,readAt,get,eqval]⟩

def clauseAt (p : Page) (i : Nat) (c : layout.Index) (body : raw.Body) (bad : Bool) : raw.Clause :=
  ⟨(p.word 0).span,extent (p.word 0).span (p.word c.val).span,
    extent (p.word 0).span (p.word (i-1)).span,0#usize,body,false,none,bad⟩

def oneClause (x : raw.Clause) :=
  {noClauses with branches := Arena.snoc noClauses.branches x (by
    have := RustM2.room;simp [noClauses];omega)}

theorem oneBranch (h : t.groups.val[0]? = some noClauses) (x : raw.Clause) :
    Tree.branch (setGroup t 0#usize (oneClause x)) 0#usize 0#usize = .ok x := by
  have get := Arena.written (i := 0#usize) h (oneClause x)
  rw [Tree.branch,clausesAt (t := setGroup t 0#usize (oneClause x)) get]
  simp [readAt,oneClause,Arena.list,noClauses]

def Filed (d : Declarations) (facts : parser.signatures.Facts) :=
  ∃ f, d.families.val[0]? = some f ∧ f.facts.val = [facts]

def updated (f : Family) (facts : parser.signatures.Facts) (room : f.facts.val.length < Usize.max)
    (bad : Bool) (line : Usize) :=
  {f with
    facts := Arena.snoc f.facts facts room
    reference := if bad then none else some 0#usize
    «catch» := if bad then none else if facts.catch_all then some (0#usize,line) else none}

structure FiledRow (m : Parser) (ps : List syntax.Parameter) (e : syntax.Expression)
    (s : Span) : Prop where
  order : Ordered m.declarations
  info : ∃ facts : parser.signatures.Facts, facts.ordinary = true ∧ Filed m.declarations facts
  parent : Unfilled m 0#usize baseBody []
  group : ∃ x, m.tree.groups.val[0]? = some (oneClause x) ∧ x.name = s ∧ x.public = false ∧
    x.marker = none ∧ x.recovered = decide (1 < collectors ps) ∧
    Formals m.tree x.parameters (recovered false ps) ∧ x.body.val ≠ 0 ∧
    SafeBody m.tree x.body e

end

/-! Both good and recovered first clauses survive. Only a good one sets the comparison reference for subsequent clauses. -/

section

variable {p : Page} {m : Parser} {i : Nat}

open parser.declarations parser.declarations.groups

variable {ps : List syntax.Parameter} {b : raw.Bundle} {n : raw.Node} {e : syntax.Expression}
  {body : raw.Body} {facts : parser.signatures.Facts} {c : layout.Index} {r : Reader}

theorem putClause (a : At p m i) (row : ClauseRow m ps b n e)
    (room : charge m < Usize.max) (r : Reader) (c : layout.Index) (ordinary : facts.ordinary = true) :
    ∃ t d, Parser.finish_clause m (pendingFor r ps c facts b) =
      .ok {m with tree := t,declarations := d} ∧
      FiledRow {m with tree := t,declarations := d} ps e (p.word 0).span ∧
      charge {m with tree := t,declarations := d} = charge m + 2 := by
  obtain ⟨t,body,read,_,selected,cost⟩ := clauseOutput row room
  have huge := RustM2.room
  let bad := decide (1 < collectors ps)
  let x := clauseAt p i c body bad
  let v := setGroup t 0#usize (oneClause x)
  obtain ⟨f,get,empty,ref,noneHere⟩ := row.blank
  have cap : f.facts.val.length < Usize.max := by rw [empty];simp;omega
  let y := updated f facts cap bad (p.word 0).line
  let d := setFamily m.declarations 0#usize y
  have replace := writableGroup (idx := 0#usize) (t := t) selected.groups
  have open' := clausesAt (idx := 0#usize) (t := t) selected.groups
  have family := lookupFamily (idx := 0#usize) get
  have old := oneBranch (t := t) selected.groups x
  have one := Arena.written (i := 0#usize) (v := t.groups) selected.groups (oneClause x)
  have fnew := Arena.written (i := 0#usize) get y
  obtain ⟨count,known⟩ := arity (t := v) selected.formals
  have kept : SafeBody v body e :=
    selected.result.keep (.refl _) (fun _ _ _ a => a) (.refl _)
  have root' : Unfilled {m with tree := v,declarations := d} 0#usize baseBody [] := by
    obtain ⟨get,plain,decls,o,ne,fields⟩ := selected.parent
    exact ⟨get,plain,decls,o,ne,fields⟩
  refine ⟨v,d,?_,⟨row.order,⟨facts,ordinary,y,fnew,?_⟩,root',
    x,one,rfl,rfl,rfl,rfl,selected.formals,selected.away,kept⟩,cost⟩
  · have from' : Reader.from m.input (p.word 0).span =
        .ok (extent (p.word 0).span (p.word (i-1)).span) := by
      simp [Reader.from,Reader.prev,a.clean.toAligned.previous,a.clean.left,a.clock,
        reader.through,RustM2.extent]
    have first : layout.Tape.at m.input.tape 0#usize = .ok (p.word 0) := a.clean.toAligned.token _
    have mark : reader.through (p.word 0).span (p.word c.val).span =
        .ok (extent (p.word 0).span (p.word c.val).span) := rfl
    have writeClause := Arena.append noClauses.branches x (by simp [noClauses];omega)
    have writeFacts := Arena.append f.facts facts cap
    have last : layout.Tape.at m.input.tape c = .ok (p.word c.val) := a.clean.toAligned.token _
    have ext : noClauses.public = false := rfl
    have marker : noClauses.marker = none := rfl
    have zero : alloc.vec.Vec.len noClauses.branches = 0#usize := by
      apply UScalar.eq_of_val_eq;simp [noClauses]
    simp only [x,clauseAt,bad] at writeClause
    simp [Parser.finish_clause,pendingFor,waitingBody,clauseInfo,first,read,from',
      last,mark,open',replace,core.option.Option.is_none,ext,marker,writeClause,family,
      writeFacts,ref,noneHere,zero]
    have n : {noClauses with
        marker := none
        «public» := false
        branches := Arena.snoc noClauses.branches x (by simp [noClauses];omega)}
        = oneClause x := rfl
    erw [n]
    change raw.Tree.arity (setGroup t 0#usize (oneClause x)) 0#usize = .ok count at known
    have eq : x.parameters = 0#usize := rfl
    simp [old,eq,known]
    by_cases error : 1 < collectors ps
    · simp [error,v,d,y,updated,bad]
    cases all : facts.catch_all <;> simp [error,all,v,d,y,updated,bad]
  simp [y,updated,Arena.list,empty]

end

end RustM3.Fragment
