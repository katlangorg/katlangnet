import Proofs.StartFile

/-! Source syntax witnesses with explicit tokens and output trees. No numerical evaluation is assumed. -/

namespace RustM3.Witness

open Aeneas.Std katlang_kernel RustM2 lexer

open Grammar Layout

abbrev unitText (x : String) (h : (Encoding.units x).length ≤ 4096 := by decide) : Units :=
  Slice.from (Encoding.units x) (h.trans (by have := RustM2.room;omega))

abbrev mark (i j : Nat) (a : i ≤ UScalar.cMax .Usize := by decide)
    (b : j ≤ UScalar.cMax .Usize := by decide) : source.Span :=
  ⟨UScalar.ofNat i a,UScalar.ofNat j b⟩

abbrev token (k : Kind) (a b : Nat) (h : a ≤ UScalar.cMax .Usize := by decide)
    (g : b ≤ UScalar.cMax .Usize := by decide)
    (m : a+1 ≤ UScalar.cMax .Usize := by decide) : Token :=
  ⟨k,mark a b h g,1#usize,UScalar.ofNat (a+1) m,.Plain,none⟩

def bare (xs : List Token) := xs.zipIdx.map (fun (_,i) => (i,(none : Option Nat),0))

noncomputable def simple (x : Units) (p : Page) (profile : reader.Profile := .Native) :
    Grammar.Source :=
  open Classical in
  ⟨⟨x.val,[]⟩,p,ceiling profile,p.full,bare p.full,fun _ => .None,fun _ => false,
   fun i => decide (Recovery.splitHead p i)⟩

private theorem allShown {xs : List Token} (ok : ∀ t ∈ xs, skipped t = false ∧ t.fault = none)
    (n : Nat) : View xs n none 0 ((xs.zipIdx n).map (fun (_,i) => (i,none,0))) := by
  induction xs generalizing n with
  | nil => exact .done
  | cons t ts ih =>
    obtain ⟨showing,clean⟩ := ok t (by simp)
    have tail := ih (fun u m => ok u (by simp [m])) (n+1)
    have no : countFault t = 0 := by simp [countFault,clean]
    simpa [List.zipIdx_cons,no] using
      (View.keep (b := none) (i := n) (f := 0) showing
        (xs := (ts.zipIdx (n+1)).map (fun (_,i) => (i,none,0))) (by simpa [no] using tail))

theorem labelledPage (t : Units) (p : Page)
    (h : ∀ u ∈ p.full, skipped u = false ∧ u.fault = none ∧ u.kind ≠ .Tilde)
    {labels : Nat → layout.Head} (roles : ∀ i, Role p i (labels i)) :
    OnPage {simple t p with label := labels} t p.full [] .Native := by
  have plain (i : Nat) := (h (p.word i)
    (List.mem_of_getElem? (p.position i))).2.2
  refine ⟨rfl,rfl,rfl,?_,allShown (fun u m => ⟨(h u m).1,(h u m).2.1⟩) 0,
    roles,?_,?_⟩
  · apply List.filter_eq_self.mpr
    intro x m
    simp [(h x m).1]
  · intro i
    change false = true ↔ Decorated p i
    simp [Decorated]
    exact fun eq => (plain i eq).elim
  · classical exact fun _ => decide_eq_true_iff

theorem symbolPage (t : Units) (p : Page)
    (h : ∀ u ∈ p.full, skipped u = false ∧ u.fault = none ∧ u.kind ≠ .Tilde)
    (roles : ∀ i, Role p i .None) :
    OnPage (simple t p) t p.full [] .Native :=
  labelledPage t p h (labels := fun _ => .None) roles

theorem simplePage (t : Units) (p : Page)
    (h : ∀ u ∈ p.full, skipped u = false ∧ u.fault = none ∧ ¬starter u.kind) :
    OnPage (simple t p) t p.full [] .Native := by
  apply symbolPage
  · intro u m
    obtain ⟨sk,ok,plain⟩ := h u m
    exact ⟨sk,ok,fun e => plain (.inr (.inr (.inr (.inl e))))⟩
  exact fun i => Role.other (h _ (List.mem_of_getElem? (p.position i))).2.2

abbrev listPage : Page :=
  ⟨[token .LBracket 0 1,token .RBracket 1 2],token .EndOfFile 2 2,rfl,by
    simp [token]⟩

def singleton (x : Term) : Syntax.Scope := .mk [] [] [x] false

def listLiteral : Term := located (.list []) (mark 0 2)

local macro "syntaxTree" : tactic => `(tactic|
  repeat' first
    | exact Derives.value _ _
    | refine Derives.view ?_
    | refine Derives.pass ?_
    | refine' Derives.use _ _)

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem listGrammar :
    whole (simple (unitText "[]") listPage)
      ⟨some (singleton listLiteral),none,some 2,[]⟩ := by
  refine ⟨.endOf {index := 2} (singleton listLiteral),?_,by exact ⟨rfl,rfl,rfl,rfl⟩⟩
  syntaxTree

theorem symbolHere {xs : List U16} {i : Nat} {u : U16} {t : Token} {ts}
    (unit : xs[i]? = some u) (ordinary : u.val ≠ 10 ∧ ¬horizontal u.val)
    (part' : Lex.TokenAt t i 1 (i+1) (Lex.classify xs i 0 u))
    (span : i < t.span.end.val ∧ t.span.end.val ≤ xs.length)
    (plain : (Lex.classify xs i 0 u).number = none) (ok : t.fault = none)
    (tail : Lex.Spells xs t.span.end.val 1 (t.span.end.val+1) 0 ts [] []) :
    Lex.Spells xs i 1 (i+1) 0 (t :: ts) [] [] := by
  have line : i+1+(t.span.end.val-i) = t.span.end.val+1 := by omega
  have run := Lex.Spells.token unit ordinary.1 ordinary.2 part' span.1 span.2
    (ts := ts) (ns := []) (ds := []) (by simpa [plain,line] using tail)
  simpa [Lex.issues,plain,ok] using run

theorem listSource : Accepts language (unitText "[]") .Native := by
  refine ⟨listPage.full,[],[],⟨some (singleton listLiteral),none,some 2,[]⟩,?_,?_,rfl,rfl⟩
  · rw [Lex.Document,ite_eq_left (by decide)]
    refine symbolHere (u := 91#u16) rfl (by unfold horizontal;decide)
      (by constructor <;> rfl) (by decide) rfl rfl ?_
    refine symbolHere (u := 93#u16) rfl (by unfold horizontal;decide)
      (by constructor <;> rfl) (by decide) rfl rfl ?_
    exact Lex.Spells.eof (by constructor <;> rfl)
  · rw [language,ite_eq_left (by decide)]
    exact ⟨_,simplePage _ listPage (by simp [Page.full,token,skipped,starter,named]),listGrammar⟩

abbrev recoveredPage : Page :=
  ⟨[token .LParen 0 1,token .LBracket 1 2,token .RParen 2 3],token .EndOfFile 3 3,rfl,by
    simp [token]⟩

def reports : List Storage.Message :=
  [report (.Unexpected .RParen) (mark 2 3),report (.Expected .RBracket .RParen) (mark 2 3)]

def recoveredList : Term := located (.list [hole (mark 2 3)]) (mark 0 3)

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
theorem wrongCloser :
    whole (simple (unitText "([)") recoveredPage)
      ⟨some (singleton recoveredList),none,some 3,reports⟩ := by
  refine ⟨.endOf {index := 3,notes := reports} (singleton recoveredList),?_,by exact ⟨rfl,rfl,rfl,rfl⟩⟩
  syntaxTree

theorem malformed :
    Lex.Document (unitText "([)") recoveredPage.full [] [] ∧
    language (unitText "([)") recoveredPage.full [] .Native
      ⟨some (singleton recoveredList),none,some 3,reports⟩ := by
  constructor
  · rw [Lex.Document,ite_eq_left (by decide)]
    refine symbolHere (u := 40#u16) rfl (by unfold horizontal;decide)
      (by constructor <;> rfl) (by decide) rfl rfl ?_
    refine symbolHere (u := 91#u16) rfl (by unfold horizontal;decide)
      (by constructor <;> rfl) (by decide) rfl rfl ?_
    refine symbolHere (u := 41#u16) rfl (by unfold horizontal;decide)
      (by constructor <;> rfl) (by decide) rfl rfl ?_
    exact Lex.Spells.eof (by constructor <;> rfl)
  rw [language,ite_eq_left (by decide)]
  exact ⟨_,simplePage _ recoveredPage (by simp [Page.full,token,skipped,starter,named]),
    wrongCloser⟩

theorem rejectedSource : ¬Accepts language (unitText "([)") .Native := by
  rintro ⟨ts,ns,ds,o,lex,parse,_,noErrors⟩
  obtain ⟨rfl,rfl,rfl⟩ := onePartition malformed.1 lex
  cases sameOut malformed.2 parse
  contradiction

abbrev mixedPage : Page :=
  ⟨[token .LBracket 0 1,token .RBracket 1 2,token .Plus 2 3,token .LBracket 3 4,
    token .RBracket 4 5,token .Star 5 6,token .LBracket 6 7,token .RBracket 7 8],
    token .EndOfFile 8 8,rfl,by simp [token]⟩

def mixedTree : Term :=
  let b := located (.list []) (mark 3 5)
  let c := located (.list []) (mark 6 8)
  let product := Syntax.Expression.mk (.binary .Star b c) (Syntax.atSpan (mark 3 8) 1)
  .mk (.binary .Plus listLiteral product) (Syntax.atSpan (mark 0 8) 2)

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 8192 in
theorem prioritySource :
    Lex.Document (unitText "[]+[]*[]") mixedPage.full [] [] ∧
    language (unitText "[]+[]*[]") mixedPage.full [] .Native
      ⟨some (singleton mixedTree),none,some 4,[]⟩ := by
  constructor
  · rw [Lex.Document,ite_eq_left (by decide)]
    refine symbolHere (u := 91#u16) rfl (by unfold horizontal;decide)
      (by constructor <;> rfl) (by decide) rfl rfl ?_
    refine symbolHere (u := 93#u16) rfl (by unfold horizontal;decide)
      (by constructor <;> rfl) (by decide) rfl rfl ?_
    refine symbolHere (u := 43#u16) rfl (by unfold horizontal;decide)
      (by constructor <;> rfl) (by decide) rfl rfl ?_
    refine symbolHere (u := 91#u16) rfl (by unfold horizontal;decide)
      (by constructor <;> rfl) (by decide) rfl rfl ?_
    refine symbolHere (u := 93#u16) rfl (by unfold horizontal;decide)
      (by constructor <;> rfl) (by decide) rfl rfl ?_
    refine symbolHere (u := 42#u16) rfl (by unfold horizontal;decide)
      (by constructor <;> rfl) (by decide) rfl rfl ?_
    refine symbolHere (u := 91#u16) rfl (by unfold horizontal;decide)
      (by constructor <;> rfl) (by decide) rfl rfl ?_
    refine symbolHere (u := 93#u16) rfl (by unfold horizontal;decide)
      (by constructor <;> rfl) (by decide) rfl rfl ?_
    exact Lex.Spells.eof (by constructor <;> rfl)
  rw [language,ite_eq_left (by decide)]
  have roles (i : Nat) : Role mixedPage i .None := by
    by_cases beyond : 8 ≤ i
    · have h := (mixedPage.final i).mpr beyond
      exact .other (by simp [h,starter,named])
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact Role.other (by unfold starter named;decide) |
        exact Role.collector (i := 5) (suffix := .None) rfl (Role.other (by unfold starter named;decide))
  refine ⟨_,symbolPage _ mixedPage (by simp [Page.full,token,skipped]) roles,
    .endOf {index := 8} (singleton mixedTree),?_,by exact ⟨rfl,rfl,rfl,rfl⟩⟩
  syntaxTree

end RustM3.Witness
