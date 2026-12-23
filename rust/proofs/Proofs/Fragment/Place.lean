import Proofs.Fragment.Head
import Proofs.Fragment.AtPatterns
import Proofs.Fragment.FirstGroup
import Proofs.Fragment.Call

/-! Declaration dispatch enters the stored matched head. The handler is shared by explicit empty lists and nonempty lists. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

section

variable {p : Page} {m q : Parser} {i k l : Nat} {text : Text} {xs : List Action}

open parser.declarations parser.declarations.groups

variable {c : layout.Index} {ts : List Tok} {ps : List syntax.Parameter}

def newHead (m : Parser) (d : Declarations) (empty : m.tree.patterns.val = []) :=
  {m with
    input := bump (bump m.input)
    tree := emptyPatterns m.tree empty
    declarations := d}

theorem firstClause (a : Point p m.input 0) (tag : (p.word 0).kind = .Identifier)
    (atName : NameAt text (p.word 0).span) (len : text.val.length ≤ 4096)
    (opening : (p.word 1).kind = .LParen)
    (empty : m.tree.patterns.val = []) (slot : m.declarations.tables.val[0]? = some Machine.table)
    (noFamilies : m.declarations.families.val = []) (oneTable : m.declarations.tables.val.length = 1)
    (head : (a.clean.toAligned.cell 0).head = .Clause c) :
    ∃ d, Vacant d ∧ Steps text m [Machine.start] (newHead m d empty)
      (paramTasks (p.word 2).kind (waitingHead m.input c)) := by
  obtain ⟨k,read,_⟩ := Names.key atName (by omega)
  obtain ⟨d,f,alloc,lookup,free⟩ := firstSlot slot noFamilies oneTable k
  refine ⟨_,free,Steps.single a.live ?_⟩
  intro s tail
  have huge := RustM2.room
  obtain ⟨u,push,pending⟩ := Machine.push tail returnRoot (by simp;omega)
  let q := {m with input := bump m.input,declarations := f reservedSlot,stack := u}
  have named := a.read (by simp [tag])
  have mid : Point p q.input 1 := a.next (by simp [tag])
  obtain ⟨r,done,start⟩ := openHead mid opening empty c pending
  have first : m.input.at = 0#usize := UScalar.eq_of_val_eq (by simp [a.clock])
  have label : Reader.head m.input = .ok (.Clause c) := by
    rw [Reader.head,a.clean.toAligned.head,a.clock,head]
  refine ⟨r,done,?_⟩
  simp only [returnRoot,rootScope,occupied,Machine.frame] at push
  simp [dispatch,Machine.start,Machine.frame,Parser.parse_body,Parser.row,a.here,
    sameKind,tag,layout.closer,label,Parser.body,push,Parser.named,
    unreserved _ atName,read,alloc,lookup,core.option.Option.is_none,named,first,reservedSlot]
  exact start

theorem startsParam {x : syntax.Parameter} (kind : RustM2.Parameter ts x) (seg : Segment p i l ts) :
    (p.word i).kind ≠ .RParen := by
  cases kind <;> simp [(shown seg.cons.1).1,printed]

theorem params (a : Point p m.input i)
    (fit : m.input.nesting.val+1 ≤ m.input.maximum.val)
    (space : xs.length+2 ≤ Usize.max) (known : Formals m.tree 0#usize [])
    (len : ps.length ≤ 4096) (words : Elab.WellNamed text ps)
    (seq : Head ts ps) (seg : Segment p i l ts) (fin : (p.word (i+ts.length)).kind = .RParen) :
    ∃ q, Steps text m (paramTasks (p.word i).kind xs) q xs ∧
      Scanned p m q (i+ts.length) 0#usize ps := by
  cases seq with
  | nil =>
    change (p.word i).kind = .RParen at fin
    exact ⟨m,by simpa [paramTasks,fin] using Steps.refl text m xs,⟨a,rfl,rfl,known⟩⟩
  | some items =>
    have ne : (p.word i).kind ≠ .RParen := by
      cases items with
      | one first => exact startsParam first seg
      | more first _ => exact startsParam first seg.append.1
    rw [paramTasks,ite_eq_right ne]
    exact bindList a fit space known len words items seg fin

end

/-! The signature error count sets the recovered bit. A good head records its distinct shape. A recovered head bypasses duplicate classification. -/

section

variable {p : Page} {m : Parser}

open parser.declarations parser.declarations.groups diagnostics

variable {c : layout.Index} {ps : List syntax.Parameter} {n : Notices} {s : Span} {cap : Nat}

theorem noFault {t : layout.Tape} (a : Clean p t) (first : 0 < p.words.length) (c : layout.Index) :
    layout.Tape.faulty t 0#usize c = .ok false := by
  simp [layout.Tape.faulty,a.toAligned.token,a.toAligned.entry,a.intact 0 first,
    core.option.Option.is_some,eqval,(a.clear 0).2,(a.clear c.val).2]

theorem errorChange {r : Reader} (quiet : Retains r.notes [] cap)
    (unreserved' : r.reserved = 0#usize) (saved : Retains n (headErrors ps s) cap) :
    ((clauseInfo r c).errors != core.num.Usize.saturating_sub n.errors r.reserved) =
      decide (1 < collectors ps) := by
  by_cases gt : 1 < collectors ps <;>
    simp [clauseInfo,eqval,sub_val,unreserved',quiet.errors,saved.errors,
      headErrors,gt,errorBit,Fault]

theorem saveKey (new : m.declarations.families.val = [blankFamily]) (key : catalog.Key)
    (failed : Bool) :
    ∃ c, (if failed then Result.ok (m,true)
      else do
        let (f,back) ← Declarations.family_mut m.declarations 0#usize
        let ((_,fresh),catalog') ← catalog.Catalog.intern f.keys key
        Result.ok ({m with declarations := back {f with keys := catalog'}},fresh)) =
      .ok ({m with declarations := c},true) ∧ c.tables = m.declarations.tables ∧
        ∃ f, c.families.val = [f] ∧ f.facts.val = [] ∧ f.reference = none ∧ f.catch = none := by
  cases failed with
  | true => exact ⟨m.declarations,rfl,rfl,blankFamily,new,rfl,rfl,rfl⟩
  | false =>
    have get : m.declarations.families.val[(0#usize).val]? = some blankFamily := by simp [new]
    obtain ⟨catalog',put⟩ := singleton key
    let fresh := {blankFamily with keys := catalog'}
    have keys : blankFamily.keys = Names.blank := rfl
    refine ⟨setFamily m.declarations 0#usize fresh,?_,rfl,fresh,?_,rfl,rfl,rfl⟩
    · simp [lookupFamily get,keys,put,fresh]
    simp [setFamily,write_val,new]

end

/-! The initial reader on the production tape reaches the promised matching close, preserving its error count and the written list. -/

section

variable {p : Page} {m q : Parser} {i l : Nat} {text : Text} {xs : List Action}

open parser.declarations parser.declarations.groups diagnostics

variable {ts bs : List Tok} {ps : List syntax.Parameter} {n o z e : Span} {r : Reader}
  {stack : Stack} {nums : Vec decimal.Magnitude}

structure Header (p : Page) (m : Parser) (ps : List syntax.Parameter) (i : Nat) : Prop where
  pos : Point p m.input i
  vacant : Vacant m.declarations
  tables : m.declarations.tables.val.length = 1
  tree : m.tree = {rootTree with patterns := m.tree.patterns}
  len : m.tree.patterns.val.length = 1
  items : Formals m.tree 0#usize ps

theorem readHead (a : Point p r 0) (fit : r.nesting.val+1 ≤ r.maximum.val)
    (seg : Segment p 0 l (definition n o ts z e bs))
    (bounds : text.val.length ≤ 4096) (decl : NameAt text n)
    (limit : ps.length ≤ 4096) (names' : Elab.WellNamed text ps)
    (seq : Head ts ps) (stack : Stack) (nums : Vec decimal.Magnitude) :
    ∃ c q, Steps text (Machine.root r nums stack) [Machine.start] q (waitingHead q.input c) ∧
      c.val = 2+ts.length ∧ Header p q ps (2+ts.length) ∧
      q.input = {r with «at» := q.input.at} ∧
      (p.word c.val).kind = .RParen ∧ (p.word (c.val+1)).kind = .Equals ∧
      (p.word 0).span = n ∧ Segment p (c.val+2) l bs := by
  let m := Machine.root r nums stack
  obtain ⟨front,back⟩ := seg.append.1.append
  obtain ⟨first,middle⟩ := front.append
  obtain ⟨kind,site,_⟩ := shown first.cons.1
  have open' := (shown first.cons.2.cons.1).1
  have end' : Segment p (2+ts.length) l [⟨.Close,z⟩,⟨.Equal,e⟩] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using back
  have close := (shown end'.cons.1).1
  have eq := (shown end'.cons.2.cons.1).1
  obtain ⟨c,label,index⟩ := headKnown seq seg (a.clean.indexed.roles 0 le_rfl)
  change c.val = 2+ts.length at index
  have empty : m.tree.patterns.val = [] := rfl
  obtain ⟨d,vacant,begin⟩ := firstClause (m := m) a kind (site.symm ▸ decl) bounds open' empty
    (blankTable _ _ _) rfl rfl label
  let start' := newHead m d empty
  have tableCount : d.tables.val.length = 1 := by
    exact vacant.tables
  have enter : Point p start'.input 2 :=
    (a.next (by simp [kind,printed])).next (by simp [open',printed])
  have lists : start'.tree.patterns.val = [alloc.vec.Vec.new raw.Pattern] := by
    simp [start',newHead,emptyPatterns,Arena.list,empty]
  have zero : Formals start'.tree 0#usize [] := ⟨alloc.vec.Vec.new _,by simp [lists],.nil⟩
  have huge := RustM2.room
  obtain ⟨q,read,saved⟩ := params (xs := waitingHead m.input c) enter fit
    (by simp [waitingHead];omega) zero limit names' seq middle close
  have waits : waitingHead q.input c = waitingHead m.input c := by
    conv => lhs;rw [saved.saved]
    rfl
  refine ⟨c,q,by rw [waits];exact begin.trans read,index,⟨saved.pos,?_,?_,?_,?_,saved.items⟩,
    ?_,by rw [index];exact close,by rw [index];exact eq,site,?_⟩
  · rw [saved.saved];exact vacant
  · rw [saved.saved];exact tableCount
  · conv => lhs;rw [saved.saved]
    rfl
  · rw [saved.len,lists];rfl
  · conv => lhs;rw [saved.saved]
    rfl
  rw [index]
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using seg.append.2

end

end RustM3.Fragment
