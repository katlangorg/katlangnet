import Proofs.Lexer
import Proofs.Terminal
import Proofs.Scanner

/-! Mapping the M2 alphabet into the full lexer. In particular a
non-ASCII spacing character cannot extend the preceding word. The
finite cut-table fact below is checked by reduction in the kernel. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer RustM2

section

def printed : Terminal → Kind
  | .Name => .Identifier
  | .Open => .LParen
  | .Close => .RParen
  | .Star => .Star
  | .Equal => .Equals
  | .Comma => .Comma
  | .Boolean true => .KeywordTrue
  | .Boolean false => .KeywordFalse
  | .Line => .EndOfFile

theorem keyword {xs k} (valid : Word xs k) (ascii : Ascii xs) :
    Lex.keyword xs = printed k := by
  simp only [Lex.keyword,ascii_word_eq ascii]
  cases valid with
  | yes y => simp [y,printed]
  | no n => simp [n,printed]
  | id outside =>
    simp [reserved] at outside
    simp [outside,printed]

def spaces : List U16 :=
  [9#u16,11#u16,12#u16,13#u16,32#u16,133#u16,160#u16,5760#u16,8232#u16,
    8233#u16,8239#u16,8287#u16,12288#u16,8192#u16,8193#u16,8194#u16,
    8195#u16,8196#u16,8197#u16,8198#u16,8199#u16,8200#u16,8201#u16,8202#u16]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem spacesStop : spaces.all (fun u => !(Lex.part u)) = true := by decide +kernel

theorem spaceStops {u : U16} (h : horizontal u.val) : Lex.part u = false := by
  have mem : u ∈ spaces := by
    simp [horizontal] at h
    simp [spaces,eqval]
    omega
  simpa using List.all_eq_true.mp spacesStop u mem

theorem asciiPart {u : U16} (h : constituent u.val) : Lex.part u = true := by
  unfold constituent letter at h
  have ascii : u.val < 128 := by omega
  simp [Lex.part,initial,decimalDigit,ascii]
  omega

theorem separator {i xs ts} (s : Spells i xs ts) (stop : ∀ u, xs.head? = some u → ¬constituent u.val) :
    ∀ u, xs.head? = some u → Lex.part u = false := by
  intro u eq
  cases s with
  | nil => simp at eq
  | space white _ =>
    cases Option.some.inj eq
    exact spaceStops white
  | @symbol _ _ k _ _ _ sign _ _ _ =>
    cases Option.some.inj eq
    generalize hu : u.val = n at sign
    cases sign <;> simp [Lex.part,initial,decimalDigit,hu]
  | word first _ _ _ _ _ _ =>
    cases Option.some.inj eq
    exact False.elim (stop _ rfl (.inl first))

theorem maximal {xs us : List U16} (body : ∀ u ∈ xs, constituent u.val)
    (last : ∀ u, us.head? = some u → Lex.part u = false) :
    (xs ++ us).takeWhile Lex.part = xs := by
  induction xs with
  | nil =>
    cases us with
    | nil => rfl
    | cons u us => simp [last u rfl]
  | cons u xs ih =>
    simp [asciiPart (body u (by simp)),ih (fun v mem => body v (by simp [mem]))]

theorem wholeWord {xs us tail : List U16} {u : U16} {i n : Nat} {k ts}
    (drop : xs.drop i = u::tail ++ us)
    (first : letter u.val) (rest : ∀ v ∈ tail, constituent v.val)
    (stop : ∀ v, us.head? = some v → ¬constituent v.val)
    (word : Word (u::tail) k) (s : Spells n us ts) (index : Nat) :
    Lex.classify xs i index u = {kind := printed k,stop := i+(u::tail).length} := by
  have a : u.val ≠ 35 ∧ u.val ≠ 39 ∧ u.val ≠ 34 ∧ u.val < 128 ∧ ¬(48 ≤ u.val ∧ u.val ≤ 57) := by
    unfold letter at first;omega
  have start : initial u = true := by simpa [initial,a.2.2.2.1,letter] using first
  have len : i+1+tail.length = i+(u::tail).length := by simp;omega
  have eq := keyword word (word_ascii first rest)
  have tail' : xs.drop (i+1) = tail ++ us := by rw [←List.drop_drop,drop];simp
  simp [Lex.classify,a.1,a.2.1,a.2.2.1,decimalDigit,a.2.2.2.1,a.2.2.2.2,start,
    Lex.reservedWord,tail',maximal rest (separator s stop),len,drop,eq]

end

/-! Nothing in the preserved grammar can cause two occurrences of "="
to coalesce into the single comparison token "==". -/

section

def equalSign (t : Tok) : Bool := match t.kind with
  | .Equal => true
  | _ => false

private theorem leaf {a ts e} (h : Leaf a ts e) : ts.countP equalSign = 0 := by
  induction h <;> simp_all [List.countP_append,equalSign]

private theorem arg {ts x} (h : Argument ts x) : ts.countP equalSign = 0 := by
  cases h with
  | one h => exact leaf h
  | spread h _ => simp [List.countP_append,leaf h,equalSign]

private theorem param {ts x} (h : Parameter ts x) : ts.countP equalSign = 0 := by
  cases h <;> simp [equalSign]

private theorem sep {α : Type} {P : List Tok → α → Prop}
    (items : ∀ {ts a}, P ts a → ts.countP equalSign = 0) {ts xs}
    (h : Sep P ts xs) : ts.countP equalSign = 0 := by
  induction h with
  | one item => exact items item
  | more item _ ih => simp [List.countP_append,items item,ih,equalSign]

private theorem args {z ts xs x} (h : Args z ts xs x) : ts.countP equalSign = 0 := by
  cases h with
  | nil => rfl
  | some h => exact sep arg h
  | trailing h => simp [List.countP_append,sep arg h,equalSign]

private theorem head {ts xs} (h : Head ts xs) : ts.countP equalSign = 0 := by
  cases h with
  | nil => rfl
  | some h => exact sep param h

private theorem gaps (ss : List Span) : (lines ss).countP equalSign = 0 := by
  induction ss <;> simp_all [lines,equalSign]

theorem single {ts p} (h : Rows ts p) : ts.countP equalSign ≤ 1 := by
  cases h with
  | literal h => simp [List.countP_append,leaf h,gaps]
  | call _ _ _ a b c =>
    simp [List.countP_append,List.countP_cons,head a,leaf b,args c,gaps,equalSign]

theorem leadingEqual {i xs ts} (s : Spells i xs ts) (eq : xs.head? = some 61#u16) :
    0 < ts.countP equalSign := by
  cases s with
  | nil => simp at eq
  | space white _ =>
    cases Option.some.inj eq
    simp [horizontal] at white
  | symbol sign _ _ _ =>
    cases Option.some.inj eq
    rw [symbol_unique sign (show Symbol (61#u16).val .Equal from .equal)]
    simp [equalSign]
  | word first _ _ _ _ _ _ =>
    cases Option.some.inj eq
    simp [letter] at first

theorem singleMark {xs us : List U16} {u : U16} {i : Nat} {s k ts}
    (drop : xs.drop i = u::us) (sign : Symbol u.val k) (hard : u.val ≠ 10)
    (tail : Spells (i+1) us ts) (le : (⟨k,s⟩::ts).countP equalSign ≤ 1) (index : Nat) :
    Lex.classify xs i index u = {kind := printed k,stop := i+1} := by
  have next : xs[i+1]? = us.head? := by
    have d : xs.drop (i+1) = us := by rw [←List.drop_drop,drop];simp
    rw [←d,List.head?_drop]
  have no : u.val = 61 → xs[i+1]? ≠ some 61#u16 := by
    intro eq bad
    rw [symbol_unique sign (by rw [eq]; exact Symbol.equal)] at le
    have gt := leadingEqual tail (next.symm.trans bad)
    simp only [List.countP_cons,equalSign,ite_true] at le
    omega
  generalize mark : u.val = n at sign
  cases sign
  · contradiction
  all_goals
    simp [Lex.classify,decimalDigit,initial,mark,Lex.symbol,Lex.pair,Lex.one,printed]
  rw [ite_eq_right (no mark)]

end

/-! M2 quantified over streams containing LF as an explicit terminal.
The new lexer folds those into the physical line of each following
token. The remaining payloads are plain, with no errors or trivia.
End of input is represented separately. -/

section

structure Stamp where
  kind : Kind
  span : Span
  line : Nat

def observed (u : Token) : Stamp := ⟨u.kind,u.span,u.line.val⟩

def stamped (n : Nat) (t : Tok) : Stamp := ⟨printed t.kind,t.span,n⟩

def stamp : Nat → List Tok → List Stamp
  | _, [] => []
  | n, t::ts => match t.kind with
    | .Line => stamp (n+1) ts
    | _ => stamped n t :: stamp n ts

def endLine (n : Nat) (ts : List Tok) :=
  n+ts.countP (fun t => match t.kind with | .Line => true | _ => false)

def Finishes (ts : List Tok) (n : Nat) (xs : List Token) : Prop :=
  ∃ vs eof, xs = vs ++ [eof] ∧ eof.kind = .EndOfFile ∧ eof.line.val = endLine n ts ∧
    vs.map observed = stamp n ts ∧ ∀ u ∈ vs, u.fault = none ∧ u.payload = .Plain ∧
      u.kind ≠ .EndOfFile ∧ Layout.skipped u = false

variable {xs : List U16} {ys : List Token} {ns : List (Nat × Nat)}
  {ds : List diagnostics.Diagnostic} {line col i : Nat} {u : U16}

theorem firstUnit {us} (tail : xs.drop i = u::us) : xs[i]? = some u := by
  rw [←List.head?_drop,tail];rfl

theorem hspace (get : xs[i]? = some u) (space : horizontal u.val)
    (lex : Lex.Spells xs i line col 0 ys ns ds) :
    Lex.Spells xs (i+1) line (if u.val = 13 then col else col+1) 0 ys ns ds := by
  cases lex with
  | eof => simp at get
  | lf e _ => cases Option.some.inj (get.symm.trans e); simp [horizontal] at space
  | space e _ next => cases Option.some.inj (get.symm.trans e);exact next
  | token e _ notSpace _ _ _ _ =>
    cases Option.some.inj (get.symm.trans e);contradiction

theorem lfeed (get : xs[i]? = some 10#u16)
    (lex : Lex.Spells xs i line col 0 ys ns ds) :
    Lex.Spells xs (i+1) (line+1) 1 0 ys ns ds := by
  cases lex with
  | eof => simp at get
  | lf _ next => exact next
  | space e white _ => cases Option.some.inj (e.symm.trans get);simp [horizontal] at white
  | token e ne _ _ _ _ _ => cases Option.some.inj (e.symm.trans get);simp at ne

theorem unit (get : xs[i]? = some u) (ne : u.val ≠ 10) (space : ¬horizontal u.val)
    (lex : Lex.Spells xs i line col 0 ys ns ds)
    (s : Span) (start : s.start.val = i) (k : Terminal)
    (piece : Lex.classify xs i 0 u = {kind := printed k,stop := s.end.val}) :
    ∃ t ts c, ys = t::ts ∧ observed t = stamped line ⟨k,s⟩ ∧
      t.fault = none ∧ t.payload = .Plain ∧ t.kind ≠ .EndOfFile ∧
      Layout.skipped t = false ∧ Lex.Spells xs s.end.val line c 0 ts ns ds := by
  cases lex with
  | eof => simp at get
  | lf e _ => cases Option.some.inj (get.symm.trans e);simp at ne
  | space e _ _ => cases Option.some.inj (get.symm.trans e);contradiction
  | @token _ _ _ _ v t ts vs es e _ _ kind _ _ next =>
    cases Option.some.inj (e.symm.trans get)
    have notEof := Lex.internal xs i 0 u
    rw [piece] at kind notEof next ⊢
    obtain ⟨h,a,b,l,_,pay,f⟩ := kind
    change t.kind = printed k at h
    change t.span.end.val = s.end.val at b
    change t.fault = none at f
    have same : t.span = s := by
      have x := UScalar.eq_of_val_eq (a.trans start.symm)
      have y := UScalar.eq_of_val_eq b
      cases t;cases s;simp at x y;cases x;cases y;rfl
    simp only [same] at next
    simp only [Lex.issues,f]
    refine ⟨t,ts,_,rfl,?_,f,?_,by rw [h];exact notEof,?_,next⟩
    · simp [observed,stamped,h,same,l]
    · cases e : t.payload <;> simp [e,Lex.data] at pay ⊢
    · cases k <;> simp [Layout.skipped,h,printed]
      rename_i value
      cases value <;> rfl

end

/-! Composition without a pretokenized-input assumption. The old
surface derivation determines the complete ordered significant stream,
including its physical line breaks and EOF, on the production lexer. -/

section

variable {xs us : List U16} {ys : List Token} {ns : List (Nat × Nat)}
  {ds : List diagnostics.Diagnostic} {line col i : Nat} {u : U16} {ts : List Tok}

theorem prepend {s k} {t : Token} (eq : observed t = stamped line ⟨k,s⟩)
    (fresh : t.fault = none) (plain : t.payload = .Plain) (proper : t.kind ≠ .EndOfFile)
    (active : Layout.skipped t = false) (rest : Finishes ts line ys) :
    Finishes (⟨k,s⟩::ts) line (t::ys) := by
  obtain ⟨vs,eof,rfl,last,l,e,h⟩ := rest
  have ne : k ≠ .Line := by
    intro x;subst k
    exact proper (congrArg Stamp.kind eq)
  refine ⟨t::vs,eof,rfl,last,?_,?_,?_⟩
  · cases k <;> first | contradiction | simpa [endLine,List.countP_cons] using l
  · cases k <;> first | contradiction | simp only [List.map_cons,eq,e,stamp]
  · intro v mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨fresh,plain,proper,active⟩
    exact h v mem

theorem transfer (old : Spells i us ts) (bound : i ≤ xs.length) (drop : xs.drop i = us)
    (le : ts.countP equalSign ≤ 1) (lex : Lex.Spells xs i line col 0 ys ns ds) :
    ns = [] ∧ ds = [] ∧ Finishes ts line ys := by
  induction old generalizing line col ys ns ds with
  | nil i =>
    have eq := le_antisymm bound (List.drop_eq_nil_iff.mp drop)
    subst i
    cases lex with
    | @eof _ _ _ t e => exact ⟨rfl,rfl,[],t,rfl,e.kind,e.line,rfl,by simp⟩
    | lf get _ | space get _ _ | token get _ _ _ _ _ _ => simp at get
  | @space i u us ts white _ ih =>
    have get := firstUnit drop
    exact ih (List.getElem?_eq_some_iff.mp get).choose
      (by rw [←List.drop_drop,drop];simp) le (hspace get white lex)
  | @symbol i u k s us ts sign start stop tail ih =>
    have get := firstUnit drop
    have bound' := (List.getElem?_eq_some_iff.mp get).choose
    have drop' : xs.drop (i+1) = us := by rw [←List.drop_drop,drop];simp
    have le' : ts.countP equalSign ≤ 1 := by rw [List.countP_cons] at le;omega
    by_cases lf : u.val = 10
    · have eq : k = .Line := symbol_unique sign (by rw [lf]; exact Symbol.lf)
      subst k
      have u10 : u = 10#u16 := by simpa [eqval] using lf
      obtain ⟨a,b,c⟩ := ih bound' drop' le' (lfeed (by rwa [u10] at get) lex)
      refine ⟨a,b,?_⟩
      simpa [Finishes,stamp,endLine,List.countP_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using c
    have piece := singleMark drop sign lf tail le 0
    rw [← stop] at piece
    obtain ⟨t,vs,c,rfl,eq,f,p,h,v,next⟩ := unit get lf (symbol_separate sign).2 lex s start k piece
    rw [stop] at next
    obtain ⟨a,b,z⟩ := ih bound' drop' le' next
    exact ⟨a,b,prepend eq f p h v z⟩
  | @word i u rest k s us ts first more last key start stop tail ih =>
    have get := firstUnit (us := rest ++ us) drop
    have piece := wholeWord drop first more last key tail 0
    rw [←stop] at piece
    have ne : u.val ≠ 10 := by unfold letter at first;omega
    have white : ¬ horizontal u.val := fun e => space_separate e (.inl first)
    obtain ⟨t,vs,c,rfl,eq,f,p,h,v,next⟩ := unit get ne white lex s start k piece
    have bound' : s.end.val ≤ xs.length := by
      have len := congrArg List.length drop
      simp only [List.length_drop,List.length_append] at len
      omega
    have drop' : xs.drop s.end.val = us := by rw [stop,←List.drop_drop,drop,List.drop_left]
    have le' : ts.countP equalSign ≤ 1 := by rw [List.countP_cons] at le;omega
    obtain ⟨a,b,z⟩ := ih bound' drop' le' next
    exact ⟨a,b,prepend eq f p h v z⟩

theorem tokenized {text : Text} {a : Parsed} (h : Input text a) (capacity : Usize) :
    ∃ ts result, Spells 0 text.val ts ∧ Rows ts a ∧
      lexer.tokenize text capacity = .ok result ∧ Finishes ts 1 result.items.val ∧
      result.numbers.val = [] ∧ Retains result.diagnostics [] (min capacity.val 1000) := by
  obtain ⟨ts,old,rows⟩ := h.grammar
  obtain ⟨r,ds,run,ok,hist,_⟩ := Lex.tokenize text capacity
  have small : text.val.length ≤ 2097152 := h.length.trans (by decide)
  rw [Lex.Document,ite_eq_left small] at ok
  obtain ⟨empty,rfl,items⟩ := transfer old (Nat.zero_le _) (by simp) (single rows) ok
  exact ⟨ts,r,old,rows,run,items,List.map_eq_nil_iff.mp empty,hist⟩

end

end RustM3.Fragment
