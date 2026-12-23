import Proofs.SourceWitness
import Proofs.FromSource

/-! Concrete, clean clause families. Each has one clause with a literal
empty output row. That fixes its body without a later name-resolution
premise. We exercise empty parameters, one structural parameter and a
literal pattern against the actual core grouping operation. -/

namespace RustM3.Witness

open Aeneas.Std katlang_kernel lexer Layout Grammar

def emptyAlgorithm : KatLang.Algorithm := .mk none [] [] [] [.emptySequence]

def emptyBranch (pattern : KatLang.Pattern) : KatLang.CondBranch :=
  ⟨pattern,emptyAlgorithm⟩

inductive EmptyRow : Clauses.Lower where
  | ofSite (site : Syntax.Site) :
      EmptyRow (.mk [] [] [.mk .empty site] false) emptyAlgorithm

def declaration (k : raw.Grouping) (a : Syntax.Arm) : Syntax.Scope :=
  .mk [] [.clauses ⟨k,false,none⟩ a []] [] false

/-- A raw declaration, an actual matching branch and the core algorithm
built from the same head and body. -/
def GroupsAs (text : Units) (k : raw.Grouping) (pattern : KatLang.Pattern) : Prop :=
  ∀ cap, ∃ d a, parser.parse text cap .Native = .ok d ∧
    Storage.Corresponds d (some (declaration k a)) ∧ d.diagnostics.errors.val = 0 ∧
    Clauses.Branch ⟨text.val,d.numbers.val.map Lex.value⟩ EmptyRow a (emptyBranch pattern) ∧
    Clauses.Produces k [emptyBranch pattern] (KatLang.Algorithm.elaborateClauseGroup [emptyBranch pattern])

private theorem integrated {text : Units} {k a tokens height pattern}
    (lex : Lex.Document text tokens [] [])
    (parsed : language text tokens [] .Native ⟨some (declaration k a),none,some height,[]⟩)
    (matchesCore : Clauses.Branch ⟨text.val,[]⟩ EmptyRow a (emptyBranch pattern)) :
    GroupsAs text k pattern := by
  intro cap
  obtain ⟨d,get,_,noNumbers,stored,_,_,sink⟩ := source_complete _ _ _ _ _ _ lex parsed cap
  obtain ⟨doc,actual,fromTree⟩ := Clauses.fromSource text cap .Native
  rw [get] at actual
  cases Result.ok_injective actual
  have observed : Clauses.Branch ⟨text.val,d.numbers.val.map Lex.value⟩ EmptyRow a (emptyBranch pattern) := by
    rw [noNumbers]
    exact matchesCore
  have path : Clauses.Within (declaration k a) (.declaration (.clauses ⟨k,false,none⟩ a [])) :=
    .member .rootHere (.head _)
  exact ⟨d,a,get,stored,sink.clear_iff.mpr rfl,observed,
    (fromTree stored path).2 (.cons observed .nil)⟩

private def clauseLabelAt (r : Usize) (i : Nat) : layout.Head :=
  if i = 0 then .Clause r else .None

private theorem oneClause (text : Units) (p : Page) (r : Usize)
    (shown : ∀ t ∈ p.full, skipped t = false ∧ t.fault = none ∧ t.kind ≠ .Tilde)
    (noHeads : ∀ t ∈ p.full.tail, ¬ starter t.kind)
    (id : (p.word 0).kind = .Identifier)
    (head : Clause p 0 r.val)
    (endAt : Boundary p 2 r.val) :
    OnPage {simple text p with label := clauseLabelAt r} text p.full [] .Native := by
  have left := head.1
  have many : 1 < p.words.length := by
    apply Nat.lt_of_not_ge
    intro le
    have := (p.final 1).mpr le
    rw [left] at this
    contradiction
  have later (i : Nat) (after : 0 < i) : Role p i .None := by
    have mem : p.full.tail[min i p.words.length - 1]? = some (p.word i) := by
      rw [List.getElem?_tail,Nat.sub_add_cancel (by omega)]
      exact p.position i
    exact .other (noHeads _ (List.mem_of_getElem? mem))
  have complete : MaybeClose p 0 (some r) := by
    refine ⟨?_,fun j h => congrArg some (endAt.atClose _ h.2.2.1 (.inl h.2.2.2.1))⟩
    intro x h
    cases h
    exact head
  have first : After p 0 1 :=
    ⟨by decide,many.le,by omega,by simp [Mark,left]⟩
  have role := Role.identifier (p := p) 0#usize (.inl id) first (later 2 (by decide)) complete
  apply labelledPage text p shown
  intro i
  cases i with
  | zero =>
    change Role p 0 (.Clause r)
    simpa [nameRole,clauseLabel,boolean,id,left] using role
  | succ i => exact later _ (by omega)

local macro "armSyntax" : tactic => `(tactic|
  repeat' first
    | exact Derives.value _ _
    | refine Derives.view ?_
    | refine Derives.pass ?_
    | refine' Derives.use _ _)

local macro "readToken " u:term : tactic => `(tactic|
  refine symbolHere (u := $u) rfl (by unfold RustM2.horizontal;decide)
    (by constructor <;> rfl) (by decide) rfl rfl ?_)

private abbrev zeroPage : Page :=
  ⟨[token .Identifier 0 1,token .LParen 1 2,token .RParen 2 3,
    token .Equals 3 4,token .LParen 4 5,token .RParen 5 6],
    token .EndOfFile 6 6,rfl,by simp [token]⟩

private abbrev zeroArm : Syntax.Arm :=
  .mk ⟨[],mark 0 1,mark 0 3,mark 0 6,false,false,none⟩
    (singleton (located .empty (mark 4 6)))

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 8192 in
theorem explicitZero : GroupsAs (unitText "F()=()") .Ordinary (.sequenceValue []) := by
  refine integrated (a := zeroArm) (tokens := zeroPage.full) (height := 3) ?_ ?_ ?_
  · rw [Lex.Document,ite_eq_left (by decide)]
    readToken 70#u16
    readToken 40#u16
    readToken 41#u16
    readToken 61#u16
    readToken 40#u16
    readToken 41#u16
    exact Lex.Spells.eof (by constructor <;> rfl)
  · rw [language,ite_eq_left (by decide)]
    have shape : Clause zeroPage 0 2 :=
      ⟨rfl,rfl,.empty _,rfl,3,
        ⟨by decide,by decide,by omega,by unfold Mark;decide⟩,rfl,rfl⟩
    have page := oneClause (unitText "F()=()") zeroPage 2#usize
      (by simp [Page.full,token,skipped])
      (by simp [Page.full,token,starter,named]) rfl shape
      (Boundary.atEnd _ _ (.inl (.inl rfl)))
    refine ⟨_,page,.endOf {index := 6} (declaration .Ordinary zeroArm),?_,by
      refine ⟨rfl,rfl,rfl,?_⟩
      simp only [weightedPaths,finalTree,declaration,zeroArm,contents,declarations,terms,
        singleton,located,walk,beneath,parameters,nested]
      rfl⟩
    armSyntax
  · exact ⟨rfl,.ofSite _,[],.nil,rfl⟩

private abbrev sequencePage : Page :=
  ⟨[token .Identifier 0 1,token .LParen 1 2,token .LParen 2 3,token .RParen 3 4,
    token .RParen 4 5,token .Equals 5 6,token .LParen 6 7,token .RParen 7 8],
    token .EndOfFile 8 8,rfl,by simp [token]⟩

private abbrev sequenceArm : Syntax.Arm :=
  .mk ⟨[.seq [] (some (mark 2 4))],mark 0 1,mark 0 5,mark 0 8,false,false,none⟩
    (singleton (located .empty (mark 6 8)))

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 8192 in
theorem oneEmptyPattern :
    GroupsAs (unitText "F(())=()") .Ordinary (.sequenceValue [.sequenceValue []]) := by
  refine integrated (a := sequenceArm) (tokens := sequencePage.full) (height := 3) ?_ ?_ ?_
  · rw [Lex.Document,ite_eq_left (by decide)]
    readToken 70#u16
    readToken 40#u16
    readToken 40#u16
    readToken 41#u16
    readToken 41#u16
    readToken 61#u16
    readToken 40#u16
    readToken 41#u16
    exact Lex.Spells.eof (by constructor <;> rfl)
  · rw [language,ite_eq_left (by decide)]
    have region : Boundary sequencePage 2 4 :=
      Boundary.beforeGroup (r := 3) (.atEnd _ _ (.inl (.inl rfl))) .paren
        (.atEnd _ _ (.inl (.inl rfl)))
    have shape : Clause sequencePage 0 4 :=
      ⟨rfl,rfl,region.balanced,rfl,5,
        ⟨by decide,by decide,by omega,by unfold Mark;decide⟩,rfl,rfl⟩
    have page := oneClause (unitText "F(())=()") sequencePage 4#usize
      (by simp [Page.full,token,skipped])
      (by simp [Page.full,token,starter,named]) rfl shape region
    refine ⟨_,page,.endOf {index := 8} (declaration .Ordinary sequenceArm),?_,by
      refine ⟨rfl,rfl,rfl,?_⟩
      simp only [weightedPaths,finalTree,declaration,sequenceArm,contents,declarations,terms,
        singleton,located,walk,beneath,parameters,nested]
      rfl⟩
    armSyntax
  · exact ⟨rfl,.ofSite _,[.sequenceValue []],.seq .nil .nil,rfl⟩

private abbrev literalPage : Page :=
  ⟨[token .Identifier 0 1,token .LParen 1 2,
    ⟨.StringLiteral,mark 2 4,1#usize,3#usize,.Content (mark 3 3),none⟩,
    token .RParen 4 5,token .Equals 5 6,token .LParen 6 7,token .RParen 7 8],
    token .EndOfFile 8 8,rfl,by simp [token]⟩

private abbrev literalArm : Syntax.Arm :=
  .mk ⟨[.string (mark 3 3) (mark 2 4)],mark 0 1,mark 0 5,mark 0 8,false,false,none⟩
    (singleton (located .empty (mark 6 8)))

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 8192 in
theorem emptyStringPattern :
    GroupsAs (unitText "F('')=()") .Conditional (.litString "") := by
  refine integrated (a := literalArm) (tokens := literalPage.full) (height := 4) ?_ ?_ ?_
  · rw [Lex.Document,ite_eq_left (by decide)]
    readToken 70#u16
    readToken 40#u16
    readToken 39#u16
    readToken 41#u16
    readToken 61#u16
    readToken 40#u16
    readToken 41#u16
    exact Lex.Spells.eof (by constructor <;> rfl)
  · rw [language,ite_eq_left (by decide)]
    have region : Boundary literalPage 2 3 :=
      Boundary.beforeAtom (.atEnd _ _ (.inl (.inl rfl)))
        (by unfold Layout.opener;decide) (by unfold Layout.closer;decide) (by decide)
    have shape : Clause literalPage 0 3 :=
      ⟨rfl,rfl,region.balanced,rfl,4,
        ⟨by decide,by decide,by omega,by unfold Mark;decide⟩,rfl,rfl⟩
    have page := oneClause (unitText "F('')=()") literalPage 3#usize
      (by simp [Page.full,token,skipped])
      (by simp [Page.full,token,starter,named]) rfl shape region
    refine ⟨_,page,.endOf {index := 7} (declaration .Conditional literalArm),?_,by
      refine ⟨rfl,rfl,rfl,?_⟩
      simp only [weightedPaths,finalTree,declaration,literalArm,contents,declarations,terms,
        singleton,located,walk,beneath,parameters,nested,alternatives]
      rfl⟩
    armSyntax
  · exact ⟨rfl,.ofSite _,[.litString ""],.string ⟨le_rfl,by decide,rfl⟩ .nil,rfl⟩

end RustM3.Witness
