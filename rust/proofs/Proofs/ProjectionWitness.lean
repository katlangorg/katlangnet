import Proofs.ProductionWitness
import Proofs.RunCoverage

/-! Two execution boundaries. A comment excluded from the old source
language now precedes an executable empty sequence. A clean operator
expression still stops after parsing. -/

namespace RustM3.Witness

open Aeneas.Std katlang_kernel lexer Grammar Layout Storage RustM2

private theorem solitary {d : raw.Document} {f : Syntax.Form} {site : Syntax.Site} {block}
    (stored : Corresponds d (some (.mk [] [] [.mk f site] block))) :
    ∃ b n x, d.root = some b ∧ Projection.Row d.tree b [] n ∧
      d.tree.nodes.val[n.val]? = some x ∧ Reads d.tree (.form x.form) (.form f) := by
  cases atRoot : d.root with
  | none => simp [Corresponds,atRoot] at stored
  | some id =>
    simp only [Corresponds,atRoot] at stored
    cases stored with | @body _ scope _ _ _ loc opens decls out =>
    cases opens with | @bundle _ val _ pos rows =>
    have zero := Driver.items_equal rows
    have empty : Fragment.Fields d.tree scope.opens [] :=
      ⟨val,pos,List.eq_nil_of_length_eq_zero zero⟩
    have no : scope.declarations.val = [] := by
      cases eq : scope.declarations.val <;> rw [eq] at decls
      cases decls
    obtain ⟨n,one,node⟩ := Driver.readOne out
    cases node with
    | @node _ x _ get form =>
      exact ⟨id,n,x,rfl,⟨scope,loc,empty,no,Projection.single one⟩,get,form⟩

private abbrev commentText := unitText "# c\n()"

private abbrev emptyPage : Page :=
  ⟨[⟨.LParen,mark 4 5,2#usize,1#usize,.Plain,none⟩,
    ⟨.RParen,mark 5 6,2#usize,2#usize,.Plain,none⟩],
    ⟨.EndOfFile,mark 6 6,2#usize,3#usize,.Plain,none⟩,rfl,by simp⟩

private abbrev withComment : List Token :=
  ⟨.Comment,mark 0 3,1#usize,1#usize,.Content (mark 1 3),none⟩ :: emptyPage.full

private theorem outside : ¬ ∃ p, Input commentText p := by
  rintro ⟨p,h⟩
  obtain ⟨ts,words,_⟩ := h.grammar
  have starts {i us tokens} (w : Spells i us tokens) :
      us.head? ≠ some 35#u16 := by
    intro eq
    cases w with
    | nil => contradiction
    | space blank _ =>
      cases Option.some.inj eq
      exact (by unfold horizontal;decide : ¬ horizontal (35#u16).val) blank
    | symbol sym _ _ _ =>
      cases Option.some.inj eq
      cases sym
    | word initial _ _ _ _ _ _ =>
      cases Option.some.inj eq
      exact (by unfold letter;decide : ¬ letter (35#u16).val) initial
  exact starts words rfl

private theorem commented : Lex.Document commentText withComment [] [] := by
  rw [Lex.Document,ite_eq_left (by decide)]
  refine Lex.Spells.token (u := 35#u16) (t := withComment.head (by decide))
    (ns := []) (ds := []) rfl (by decide) (by unfold horizontal;decide)
    (by constructor <;> rfl) (by decide) (by decide) ?_
  refine Lex.Spells.lf rfl ?_
  change Lex.Spells commentText.val 4 2 1 0 emptyPage.full [] []
  refine Lex.Spells.token (xs := commentText.val) (i := 4) (n := 0) (ts := emptyPage.full.drop 1)
    (u := 40#u16) (t := emptyPage.word 0)
    (ns := []) (ds := []) rfl (by decide) (by unfold horizontal;decide)
    (by constructor <;> rfl) (by decide) (by decide) ?_
  refine Lex.Spells.token (xs := commentText.val) (i := 5) (n := 0) (ts := emptyPage.full.drop 2)
    (u := 41#u16) (t := emptyPage.word 1)
    (ns := []) (ds := []) rfl (by decide) (by unfold horizontal;decide)
    (by constructor <;> rfl) (by decide) (by decide) ?_
  exact Lex.Spells.eof (by constructor <;> rfl)

private abbrev emptyTree := singleton (located .empty (mark 4 6))

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 8192 in
private theorem afterComment :
    language commentText withComment [] .Native ⟨some emptyTree,none,some 2,[]⟩ := by
  rw [language,ite_eq_left (by decide)]
  have plain := simplePage commentText emptyPage
    (by simp [Page.full,skipped,starter,named])
  let s := {simple commentText emptyPage with
    rawTokens := withComment
    trivia := [(1,none,0),(2,none,0),(3,none,0)]}
  have page : OnPage s commentText withComment [] .Native := by
    refine ⟨rfl,rfl,rfl,rfl,?_,plain.heads,plain.decor,plain.split⟩
    exact .skip rfl (.keep rfl (.keep rfl (.keep rfl .done)))
  refine ⟨_,page,.endOf {index := 2} emptyTree,?_,by exact ⟨rfl,rfl,rfl,rfl⟩⟩
  repeat' first
    | exact Derives.value _ _
    | refine Derives.view ?_
    | refine Derives.pass ?_
    | refine' Derives.use _ _

/-- An M3 lexical extension goes through the actual execution entry,
including the M2 correspondence with public KatLang evaluation. -/
theorem commentedExecution :
    (¬ ∃ p, Input (unitText "# c\n()") p) ∧
    ∃ r, katlang_kernel.run (unitText "# c\n()") = .ok (.Ok r) ∧
      Live (unitText "# c\n()") (.Literal .Empty) r ∧
      r.answer = .Value (.Single (Execution.literalItem .Empty)) 1#usize := by
  obtain ⟨d,get,_,_,stored,_,_,sink⟩ :=
    source_complete _ _ _ _ _ _ commented afterComment MAX_NOTICES
  obtain ⟨b,n,x,root,row,found,form⟩ := solitary stored
  have empty : x.form = .Empty := by
    generalize eq : x.form = value at form
    cases form
    rfl
  have project := Projection.project (doc := d) (w := .Literal .Empty)
    ⟨b,root,.literal row ⟨x,found,empty⟩⟩
  have clear := sink.clear_iff.mpr rfl
  have small : ¬ Slice.len commentText > 4096#usize := by decide
  obtain ⟨r,ran,live⟩ := Execution.literal_execution commentText .Empty
  refine ⟨outside,r,?_,live,?_⟩
  · change katlang_kernel.run commentText = _
    simp [katlang_kernel.run,get,elaboration.elaborate,diagnostics.Notices.blocked,eqval,
      clear,small,project,ran]
  simp [evaluation.execute,evaluation.State.empty,Execution.literal_value] at ran
  subst r
  rfl

/-- Clean syntax with precedence established by multipliedFirst.
The operator is outside the current execution projection. -/
theorem pendingExecution :
    Accepts language (unitText "[]+[]*[]") .Native ∧
    katlang_kernel.run (unitText "[]+[]*[]") = .ok (.Err .Syntax) := by
  refine ⟨⟨_,_,_,_,prioritySource.1,prioritySource.2,rfl,rfl⟩,?_⟩
  obtain ⟨d,get,_,_,stored,_,_,sink⟩ := multipliedFirst MAX_NOTICES
  obtain ⟨b,n,x,root,row,found,form⟩ := solitary stored
  have project : syntax.project d = .ok (.Err .Syntax) := by
    obtain ⟨s,scope,noneLeft,decls,one⟩ := row.get
    simp [syntax.project,root,scope,noneLeft,decls,one,readAt,Arena.expr found,UScalar.lt_equiv]
    generalize eq : x.form = value at form ⊢
    cases form
    rfl
  have clear := sink.clear_iff.mpr rfl
  have small : ¬ Slice.len (unitText "[]+[]*[]") > 4096#usize := by decide
  simp [katlang_kernel.run,get,elaboration.elaborate,diagnostics.Notices.blocked,eqval,
    clear,small,project]

end RustM3.Witness
