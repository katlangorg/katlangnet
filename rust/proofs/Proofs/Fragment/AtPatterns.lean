import Proofs.Fragment.Head
import Proofs.SourceFacts

/-! The real atom and exit handlers store exactly the next written binder and advance past it. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer Layout RustM2 parser Machine Recovery reader recovery

section

variable {p : Page} {m q : Parser} {i j l : Nat} {text : Text} {xs : List Action}

variable {id : raw.Patterns} {v : Vec raw.Pattern} {s : Span} {x : syntax.Parameter}
  {ps us : List syntax.Parameter} {ts : List Tok} {r : Parser}

structure Scanned (p : Page) (m q : Parser) (i : Nat)
    (id : raw.Patterns) (ps : List syntax.Parameter) : Prop where
  pos : Point p q.input i
  saved : q = {m with input := {m.input with «at» := q.input.at}, tree := {m.tree with patterns := q.tree.patterns}}
  len : q.tree.patterns.val.length = m.tree.patterns.val.length
  items : Formals q.tree id ps

theorem Scanned.trans (a : Scanned p m q i id ps) (b : Scanned p q r j id us) :
    Scanned p m r j id us := by
  refine ⟨b.pos,?_,b.len.trans a.len,b.items⟩
  conv => lhs;rw [b.saved,a.saved]

theorem Scanned.comma (a : Scanned p m q i id ps) (comma : (p.word i).kind = .Comma) :
    Scanned p m {q with input := bump q.input} (i+1) id ps := by
  refine ⟨a.pos.next (by simp [comma]),?_,a.len,a.items⟩
  conv => lhs;rw [a.saved]
  rfl

theorem scannedName {b : raw.Binding} {r : Reader}
    (atPos : m.tree.patterns.val[id.val]? = some v) (pairs : List.Forall₂ Parameter v.val ps)
    (binder : Parameter (.Bind b) x) (room : v.val.length < Usize.max)
    (a : Point p r i) (eq : r = {m.input with «at» := r.at}) :
    Scanned p m (assign m r id v b room) i id (ps++[x]) := by
  have inside := (List.getElem?_eq_some_iff.mp atPos).choose
  refine ⟨a,?_,by simp [assign,appended,withParams,write_val],
    Arena.snoc v (.Bind b) room,?_,?_⟩
  · exact congrArg (fun u => assign m u id v b room) eq
  · simp [assign,appended,withParams,write_val,inside]
  · simpa only [Arena.list] using snocPair pairs binder

theorem bindNext (a : Point p m.input i)
    (fit : m.input.nesting.val+1 ≤ m.input.maximum.val)
    (space : xs.length+2 ≤ Usize.max)
    (known : Formals m.tree id ps) (len : ps.length < 4096)
    (word : NameAt text x.name) (seq : RustM2.Parameter ts x) (seg : Segment p i l ts)
    (fin : Separator (p.word (i+ts.length)).kind) :
    ∃ q, Steps text m (tasks id xs) q (.Pattern (.More id)::xs) ∧
      Scanned p m q (i+ts.length) id (ps++[x]) := by
  obtain ⟨v,get,all⟩ := known
  have room : v.val.length < Usize.max := by
    have := RustM2.room;rw [all.length_eq];omega
  have slots : (Action.Pattern (.More id)::xs).length < Usize.max := by simp;omega
  cases seq with
  | @fixed s =>
    obtain ⟨kind,site,_⟩ := shown seg.cons.1
    change (p.word i).kind = .Identifier at kind
    have spelled : NameAt text (p.word i).span := site.symm ▸ word
    refine ⟨assign m (bump m.input) id v ⟨s,.Fixed⟩ room,
      runBinder a.live a.live fit fit slots ?_,scannedName get all .fixed room
        (a.next (by simp [kind])) rfl⟩
    intro stack
    have h := fixedBinder (m := {enterOne m with stack := stack}) (a.under 1#usize)
      spelled kind fin (id := id) (v := v) get room
    rw [site] at h
    exact h
  | @collect star s attached =>
    obtain ⟨marker,source,_⟩ := shown seg.cons.1
    obtain ⟨kind,site,_⟩ := shown seg.cons.2.cons.1
    change (p.word i).kind = .Star at marker
    change (p.word (i+1)).kind = .Identifier at kind
    have spelled : NameAt text (p.word (i+1)).span := site.symm ▸ word
    refine ⟨assign m (bump (bump m.input)) id v ⟨s,.Collect star⟩ room,
      runBinder a.live a.live fit fit slots ?_,scannedName get all .collect room
        ((a.next (by simp [marker])).next (by simp [kind])) rfl⟩
    intro stack
    have h := collectingBinder (m := {enterOne m with stack := stack}) (a.under 1#usize)
      marker spelled kind (by rw [site,source,attached]) fin (id := id) (v := v) get room
    rw [site,source] at h
    exact h

end

/-! The whole nonempty parameter list, including its separators, leaves the closing parenthesis for the declaration. -/

section

variable {p : Page} {m q : Parser} {i l : Nat} {text : Text} {xs : List Action}

variable {id : raw.Patterns} {ps us : List syntax.Parameter} {ts : List Tok}

theorem bindList (a : Point p m.input i)
    (fit : m.input.nesting.val+1 ≤ m.input.maximum.val)
    (space : xs.length+2 ≤ Usize.max)
    (known : Formals m.tree id ps) (len : (ps++us).length ≤ 4096)
    (words : Elab.WellNamed text us) (seq : Sep RustM2.Parameter ts us)
    (seg : Segment p i l ts) (fin : (p.word (i+ts.length)).kind = .RParen) :
    ∃ q, Steps text m (tasks id xs) q xs ∧ Scanned p m q (i+ts.length) id (ps++us) := by
  induction seq generalizing m i ps with
  | one first =>
    obtain ⟨q,st,saved⟩ := bindNext a fit space known (by simp at len;omega)
      (words _ (by simp)) first seg (by simp [Separator,fin])
    exact ⟨q,st.trans (stopPatterns saved.pos fin),saved⟩
  | @more ts x comma tail us first _ ih =>
    obtain ⟨pre,rest⟩ := seg.append
    obtain ⟨sym,_,_⟩ := shown rest.cons.1
    change (p.word (i+ts.length)).kind = .Comma at sym
    obtain ⟨q,st,saved⟩ := bindNext a fit space known (by simp at len;omega)
      (words _ (by simp)) first pre (by simp [Separator,sym])
    have mid := saved.comma sym
    have eq : i+(ts++(⟨.Comma,comma⟩ : Tok)::tail).length = i+ts.length+1+tail.length := by
      simp;omega
    rw [eq] at fin ⊢
    obtain ⟨z,next,done⟩ := ih mid.pos (by simp [bump];rw [saved.saved];exact fit)
      mid.items (by simpa using len) (fun y mem => words y (List.mem_cons_of_mem _ mem))
      rest.cons.2 fin
    exact ⟨z,(st.trans (morePatterns saved.pos sym space)).trans next,
      by simpa using mid.trans done⟩

end

/-! The head action records its error count and allocates an explicit pattern list, even when empty. -/

section

variable {p : Page} {m q : Parser} {i k : Nat} {xs : List Action}

open parser.declarations parser.declarations.groups

variable {c : Usize}

def rootScope : ScopeState := frame 0#usize 0#usize .Root

def returnRoot : Action := .Body (.Scope (occupied rootScope))

def clauseInfo (r : Reader) (c : layout.Index) : HeadStart :=
  ⟨0#usize,0#usize,0#usize,c,false,core.num.Usize.saturating_sub r.notes.errors r.reserved,0#usize⟩

def waitingHead (r : Reader) (c : layout.Index) : List Action :=
  [.Body (.Head (clauseInfo r c)),returnRoot]

def paramTasks (k : Kind) (xs : List Action) :=
  if k = .RParen then xs else tasks 0#usize xs

theorem Point.expect {r : Reader} {kind : Kind} (a : Point p r i)
    (tag : (p.word i).kind = kind) (ne : kind ≠ .EndOfFile) :
    Reader.expect r kind = .ok (bump r) := by
  simp [Reader.expect,a.here,sameKind,tag,a.read (by simp [tag,ne])]

def emptyPatterns (t : raw.Tree) (empty : t.patterns.val = []) :=
  {t with patterns := Arena.snoc t.patterns (alloc.vec.Vec.new raw.Pattern) (by
    have := RustM2.room;rw [empty];simp;omega)}

theorem startPatterns (empty : m.tree.patterns.val = []) :
    raw.Tree.parameters m.tree = .ok (0#usize,emptyPatterns m.tree empty) := by
  have room : m.tree.patterns.val.length < Usize.max := by
    have := RustM2.room;rw [empty];simp;omega
  have zero : alloc.vec.Vec.len m.tree.patterns = 0#usize :=
    UScalar.eq_of_val_eq (by simp [empty])
  simp [raw.Tree.parameters,zero,Arena.append _ _ room,emptyPatterns]

theorem openHead (a : Point p m.input 1) (tag : (p.word 1).kind = .LParen)
    (empty : m.tree.patterns.val = []) (c : layout.Index)
    (pending : Machine.Pending m.stack [returnRoot]) :
    ∃ s, Machine.Pending s (paramTasks (p.word 2).kind (waitingHead m.input c)) ∧
      Parser.begin_head m 0#usize 0#usize 0#usize c false =
        .ok {m with input := bump m.input,tree := emptyPatterns m.tree empty,stack := s} := by
  have := RustM2.room
  obtain ⟨s,get,ready⟩ := Machine.push pending (.Body (.Head (clauseInfo m.input c))) (by simp;omega)
  have read := a.expect tag (by simp)
  have next' := (a.next (by simp [tag])).test .RParen
  change Reader.is (bump m.input) .RParen = .ok (decide ((p.word 2).kind = .RParen)) at next'
  by_cases close : (p.word 2).kind = .RParen
  · refine ⟨s,by simp [paramTasks,close,waitingHead];exact ready,?_⟩
    simp only [clauseInfo] at get
    simp [Parser.begin_head,startPatterns empty,Reader.recovery_errors,read,Parser.body,
      get,next',close]
  let q := {m with input := bump m.input,tree := emptyPatterns m.tree empty,stack := s}
  obtain ⟨r,saved,done⟩ := schedule (m := q) ready 0#usize (by simp;omega)
  refine ⟨r,by simp [paramTasks,close,waitingHead];exact done,?_⟩
  simp only [clauseInfo] at get
  simp [Parser.begin_head,startPatterns empty,Reader.recovery_errors,read,Parser.body,
    get,next',close]
  exact saved

end

end RustM3.Fragment
