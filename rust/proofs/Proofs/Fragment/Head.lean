import Proofs.Fragment.Collectors

/-! Lexically clean movement in a declaration head. These steps precede the equals sign and require no silence premise about declaration lookahead. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

section

variable {p : Page} {m : Parser} {i k : Nat} {text : Text}

open parser.patterns diagnostics

structure Point (p : Page) (r : Reader) (i : Nat) : Prop where
  clean : Clean p r.tape
  clock : r.at.val = i
  bound : i ≤ p.words.length
  live : r.stopped = false

variable {r : Reader} {s : Span}

def bump (r : Reader) := {r with «at» := inc r.at}

theorem Point.here (a : Point p r i) : Reader.current r = .ok (p.word i) := by
  rw [current a.clean.toAligned,a.clock]

theorem Point.test (a : Point p r i) (k : Kind) :
    Reader.is r k = .ok (decide ((p.word i).kind = k)) := by
  rw [check a.clean.toAligned,a.clock]

theorem Point.next (a : Point p r i) (valid : (p.word i).kind ≠ .EndOfFile) :
    Point p (bump r) (i+1) := by
  have lt := lt_of_not_ge (mt (p.final i).mpr valid)
  have le : r.at.val ≤ r.tape.end.val := by rw [a.clock,a.clean.last];omega
  exact ⟨a.clean,(a.clean.toAligned.ahead le).trans (by rw [a.clock]),lt,a.live⟩

theorem Point.read (a : Point p r i) (valid : (p.word i).kind ≠ .EndOfFile) :
    Reader.advance r = .ok (p.word i,bump r) := by
  have lt := lt_of_not_ge (mt (p.final i).mpr valid)
  rw [move r _ a.here]
  simp [bump,consumed,valid,fault,a.clean.intact i lt]

theorem Point.line (a : Point p r i) :
    Reader.same_line r = .ok (decide ((p.word i).line.val = (p.word (i-1)).line.val)) := by
  rw [Recovery.line a.clean.toAligned,a.clean.left,a.clock]

theorem Point.under (a : Point p r i) (w : Usize) :
    Point p (Recovery.under r w) i := ⟨a.clean,a.clock,a.bound,a.live⟩

theorem Point.postfix (a : Point p m.input i) (other : (p.word i).kind ≠ .Tilde) :
    parser.patterns.Parser.consume_postfix m .Tilde = .ok (false,m) := by
  rw [parser.patterns.Parser.consume_postfix,parser.patterns.Parser.consume_postfix_loop]
  simp [a.test,other,UScalar.lt_equiv]

theorem unreserved (s : Span) (atName : NameAt text s) :
    Reader.binding r text s = .ok r := by
  have no : (unitsAt text s).map UScalar.val ≠ [108,111,97,100] := by
    intro e
    have load : ident text s = "load" := (ascii_word_eq atName.ascii "load").mp e
    exact atName.free (by simp [load,reserved])
  simp only [Reader.binding,lift,bind_ok,ordinal text s _ atName.ordered atName.bound,
    decide_eq_true_iff]
  have ord : (Array.to_slice (Array.make 4#usize [108#u8,111#u8,97#u8,100#u8])).val.map UScalar.val =
      [108,111,97,100] := rfl
  rw [ord,ite_eq_right no]

end

/-! The independently defined head grammar forces the actual first label and identifies the matched parenthesis. -/

section

variable {p : Page} {i j k l : Nat}

variable {ts bs : List Tok} {ps : List syntax.Parameter} {n o z e : Span} {h : layout.Head}

theorem headRegion (a : Head ts ps) (seg : Segment p i l ts) :
    Region p i (i+ts.length) := by
  have item {ts x} (seq : RustM2.Parameter ts x) {i j}
      (s : Segment p i l ts) (r : Region p (i+ts.length) j) : Region p i j := by
    cases seq with
    | fixed =>
      have t := (shown s.cons.1).1
      exact .atom (by simp [t,printed,opener]) (by simp [t,printed,closer])
        (by simp [t,printed]) r
    | collect =>
      have t := (shown s.cons.1).1
      have u := (shown s.cons.2.cons.1).1
      exact .atom (by simp [t,printed,opener]) (by simp [t,printed,closer])
        (by simp [t,printed]) (.atom (by simp [u,printed,opener]) (by simp [u,printed,closer])
          (by simp [u,printed]) r)
  cases a with
  | nil => exact .empty i
  | some a =>
    induction a generalizing i with
    | one first => exact item first seg (.empty _)
    | @more ts x comma tail us first _ ih =>
      have u := (shown seg.append.2.cons.1).1
      apply item first seg.append.1
      apply Region.atom (by simp [u,printed,opener]) (by simp [u,printed,closer]) (by simp [u,printed])
      have eq : i+(ts++(⟨.Comma,comma⟩ : Tok)::tail).length = i+ts.length+1+tail.length := by
        simp;omega
      rw [eq]
      exact ih seg.append.2.cons.2

theorem clauseRole (r : Role p i h) (named' : (p.word i).kind = .Identifier)
    (clause : Clause p i j) :
    ∃ c, h = .Clause c ∧ c.val = j := by
  cases r with
  | other no => exact False.elim (no (.inl (.inl named')))
  | opening f | exposed f | collector f | grace f => simp [named'] at f
  | @identifier i k suffix opt _ run _ close =>
    have left := clause.1
    have eq : k = i.val+1 := by
      have le := run.1
      by_contra ne
      have := (run.2.2.1 (i.val+1) (by omega) (by omega)).1
      simp [left] at this
    have some' := close.2 _ clause
    cases opt with
    | none => contradiction
    | some c =>
      exact ⟨c,by simp [nameRole,eq,left,clauseLabel,named',boolean],
        by simpa using some'⟩

theorem headKnown (a : Head ts ps) (seg : Segment p i l (definition n o ts z e bs))
    (r : Role p i h) : ∃ c, h = .Clause c ∧ c.val = i+2+ts.length := by
  obtain ⟨front,back⟩ := seg.append.1.append
  obtain ⟨first,middle⟩ := front.append
  obtain ⟨kind,_,line⟩ := shown first.cons.1
  obtain ⟨open',_,onSame⟩ := shown first.cons.2.cons.1
  have end' : Segment p (i+2+ts.length) l [⟨.Close,z⟩,⟨.Equal,e⟩] := by
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using back
  obtain ⟨close,_,atEnd⟩ := shown end'.cons.1
  obtain ⟨eq,_,atEq⟩ := shown end'.cons.2.cons.1
  have limit := mt (p.final (i+2+ts.length)).mpr (by simp [close,printed])
  refine clauseRole r kind ⟨open',?_,headRegion a middle,close,i+2+ts.length+1,
    ⟨by omega,by omega,by intros;omega,by simp [Mark,eq,printed]⟩,eq,?_⟩
  · exact UScalar.eq_of_val_eq (onSame.trans line.symm)
  exact UScalar.eq_of_val_eq (atEq.trans atEnd.symm)

end

/-! A parameter name before a separator is a binder even when spelled meta. An adjacent prefix star is a collecting marker. -/

section

variable {p : Page} {m q : Parser} {i : Nat} {text : Text}

variable {id : raw.Patterns} {v : Vec raw.Pattern} {s : Span} {t : raw.Tree}

def appended (t : raw.Tree) (id : raw.Patterns) (v : Vec raw.Pattern) (a : raw.Pattern)
    (room : v.val.length < Usize.max) := withParams t id (Arena.snoc v a room)

theorem putPattern (atPos : t.patterns.val[id.val]? = some v)
    (a : raw.Pattern) (room : v.val.length < Usize.max) :
    raw.Tree.push_pattern t id a = .ok (appended t id v a room) := by
  have location := update t.patterns id
  simp only [alloc.vec.Vec.deref_mut] at location
  simp [raw.Tree.push_pattern,lift,alloc.vec.Vec.deref_mut,location,atPos,
    Arena.append _ _ room,appended,withParams,write]

def assign (m : Parser) (r : Reader) (id : raw.Patterns) (v : Vec raw.Pattern) (b : raw.Binding)
    (room : v.val.length < Usize.max) :=
  {m with input := r,tree := appended m.tree id v (.Bind b) room}

theorem storeName (m : Parser) (atName : NameAt text s)
    (atPos : m.tree.patterns.val[id.val]? = some v)
    (a : raw.Binder) (room : v.val.length < Usize.max) :
    parser.patterns.Parser.binding m text id s a =
      .ok (assign m m.input id v ⟨s,a⟩ room) := by
  simp [parser.patterns.Parser.binding,unreserved s atName,putPattern atPos _ room,assign]

theorem fixedBinder (a : Point p m.input i)
    (atName : NameAt text (p.word i).span) (tag : (p.word i).kind = .Identifier)
    (fin : Separator (p.word (i+1)).kind)
    (atPos : m.tree.patterns.val[id.val]? = some v) (room : v.val.length < Usize.max) :
    parser.patterns.Parser.atom m text id =
      .ok (assign m (bump m.input) id v ⟨(p.word i).span,.Fixed⟩ room) := by
  let q := {m with input := bump m.input}
  have good : (p.word i).kind ≠ .EndOfFile := by simp [tag]
  have b : Point p q.input (i+1) := a.next good
  have notTilde : (p.word (i+1)).kind ≠ .Tilde := by rcases fin with e|e <;> simp [e]
  have pass := b.postfix notTilde
  have save := storeName q atName (id := id) (v := v) atPos .Fixed room
  have metaTest := ordinal text (p.word i).span
    (Array.to_slice (Array.make 4#usize [109#u8,101#u8,116#u8,97#u8]))
    atName.ordered atName.bound
  obtain ⟨test,metaTest⟩ : ∃ b, reader.spells text (p.word i).span
    (Array.to_slice (Array.make 4#usize [109#u8,101#u8,116#u8,97#u8])) = .ok b :=
    ⟨_,metaTest⟩
  have read := a.read good
  simp only [q] at b pass save
  cases test <;> rcases fin with close|close <;>
    simp [parser.patterns.Parser.atom,a.here,tag,parser.patterns.Parser.identifier_pattern,
      read,lift,metaTest,pass,b.test,close,b.line,b.here,parser.patterns.starts,save,assign]

theorem collectingBinder (a : Point p m.input i)
    (marker : (p.word i).kind = .Star) (atName : NameAt text (p.word (i+1)).span)
    (tag : (p.word (i+1)).kind = .Identifier)
    (attached : (p.word i).span.end = (p.word (i+1)).span.start)
    (fin : Separator (p.word (i+1+1)).kind)
    (atPos : m.tree.patterns.val[id.val]? = some v) (room : v.val.length < Usize.max) :
    parser.patterns.Parser.atom m text id =
      .ok (assign m (bump (bump m.input)) id v
        ⟨(p.word (i+1)).span,.Collect (p.word i).span⟩ room) := by
  let q := {m with input := bump (bump m.input)}
  have first : (p.word i).kind ≠ .EndOfFile := by simp [marker]
  have next' : (p.word (i+1)).kind ≠ .EndOfFile := by simp [tag]
  have mid := a.next first
  have b : Point p q.input (i+1+1) := mid.next next'
  have pass := b.postfix (by rcases fin with e|e <;> simp [e])
  have save := storeName q atName (id := id) (v := v) atPos (.Collect (p.word i).span) room
  simp only [q] at pass save
  simp [parser.patterns.Parser.atom,a.here,marker,parser.patterns.Parser.collecting,
    a.read first,mid.test,tag,mid.here,sameKind,mid.read next',adjacency,attached,pass,save,assign]

end

/-! Continuation of comma-separated binders. Each frame releases its weight before the following separator. -/

section

variable {p : Page} {m q : Parser} {i : Nat} {text : Text} {xs : List Action}

variable {id : raw.Patterns} {s : Span}

def tasks (id : raw.Patterns) (xs : List Action) :=
  Action.Pattern (.Atom id) :: .Pattern (.More id) :: xs

theorem schedule (h : Pending m.stack xs) (id : raw.Patterns)
    (room : xs.length+2 ≤ Usize.max) :
    ∃ r, parser.patterns.Parser.pattern_item m id = .ok {m with stack := r} ∧
      Pending r (tasks id xs) := by
  obtain ⟨s,get,q⟩ := Machine.push h (.Pattern (.More id)) (by omega)
  obtain ⟨r,add,d⟩ := Machine.push q (.Pattern (.Atom id)) (by simp;omega)
  exact ⟨r,by simp [parser.patterns.Parser.pattern_item,parser.patterns.Parser.schedule_pattern,
    get,add],d⟩

theorem morePatterns (a : Point p m.input i) (comma : (p.word i).kind = .Comma)
    (space : xs.length+2 ≤ Usize.max) :
    Steps text m (.Pattern (.More id)::xs) {m with input := bump m.input} (tasks id xs) := by
  apply Steps.single a.live
  intro s h
  obtain ⟨r,get,done⟩ := schedule (m := {m with stack := s,input := bump m.input})
    h id space
  refine ⟨r,done,?_⟩
  simp [dispatch,parser.patterns.Parser.parse_pattern,a.here,sameKind,comma,
    a.read (by simp [comma]),get]

theorem stopPatterns (a : Point p m.input i) (close : (p.word i).kind = .RParen) :
    Steps text m (.Pattern (.More id)::xs) m xs := by
  apply Steps.keep a.live
  intro s _
  simp [dispatch,parser.patterns.Parser.parse_pattern,a.here,sameKind,close,a.line,
    parser.patterns.starts]

theorem runBinder (live : m.input.stopped = false)
    (done : q.input.stopped = false)
    (fit : m.input.nesting.val+(1#usize).val ≤ m.input.maximum.val)
    (fit' : q.input.nesting.val+(1#usize).val ≤ q.input.maximum.val)
    (space : xs.length < Usize.max)
    (run : ∀ s, parser.patterns.Parser.atom {enterOne m with stack := s} text id =
      .ok {enterOne q with stack := s}) :
    Steps text m (.Pattern (.Atom id)::xs) q xs := by
  have step : Steps text m (.Pattern (.Atom id)::xs) (enterOne q) (.Exit::xs) := by
    apply Steps.single live
    intro s h
    obtain ⟨r,get,ok⟩ := Machine.push h .Exit space
    refine ⟨r,ok,?_⟩
    simp [dispatch,parser.patterns.Parser.parse_pattern,(entered _ _ fit).1,get]
    exact run r
  have complete := step.trans (Machine.exit (m := enterOne q) done)
  simpa only [enterOne,balanced _ _ fit'] using complete

end

end RustM3.Fragment
