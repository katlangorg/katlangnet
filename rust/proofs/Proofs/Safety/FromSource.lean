import Proofs.Provenance.Reports
import Proofs.WholeSource
import Proofs.Projection.Total
import Proofs.Provenance.Declarations
import Proofs.Safety.Calls

/-! Relate the execution envelope to the checked parser potential.
A used recovery character lies inside this very source. The root
work bound therefore scales with this text, including for comments
and spellings that the M2 source relation excludes. -/

namespace RustM3.Safety

open Aeneas.Std katlang_kernel RustM2

section

variable {text : Text}

open Grammar Provenance
open Driver (SourceFile Program scopeAmount)

theorem startedFile (w : SourceFile) : Program w := by
  apply Driver.programOf
  refine (Driver.allRows ?_ w 0).rows
  intro source index ready
  exact Driver.handleRows ⟨ready.slots,Driver.allNamed ready.slots (Driver.joinClause ready.slots),
    Driver.assignmentLines ready.slots,Driver.openLines _ _ ready.expressions⟩

theorem usedBound (w : SourceFile) (p : Point) (ok : LogAt w.s p) :
    Driver.mark p.used ≤ w.text.val.length + 1 := by
  cases h : p.used with
  | none => exact Nat.zero_le _
  | some i =>
    have page := (Location.page w.start.lexical (by rfl)).1
    have reachable := (ok.2 i h).reach page w.start.location.raw
    have bound := Location.reach_bound page reachable
    simp only [Driver.mark]
    omega

theorem paidRoot (w : SourceFile) {o : Outcome} {root : Syntax.Scope}
    (small : w.text.val.length ≤ 4096) (syntaxTree : Grammar.whole w.s o)
    (present : o.root = some root) :
    ScopeAt w.s root ∧ 4 * scopeAmount root + 1 ≤ Usize.max := by
  obtain ⟨result,derived,finished⟩ := syntaxTree
  have page := Provenance.page w.start.location
  have sources := Traced.holds page.closed derived
    (page.scope .file (ItemsAt.empty _)) (initialLog w.s)
  cases result with
  | halted q =>
    obtain ⟨rfl,_⟩ := finished
    cases present
  | endOf p b =>
    obtain ⟨_,_,_,rfl⟩ := finished
    have eq : b = root := by
      cases eq : (weightedPaths b).find? (fun v => decide (640 < v.height)) <;>
        simp [finalTree,eq] at present
      exact present
    subst root
    refine ⟨sources.2,?_⟩
    cases startedFile w with
    | halt _ stop _ _ => cases Grammar.unique derived stop
    | done _ read facts =>
      cases Grammar.unique derived read
      have work := facts.work
      have units := w.start.short
      have atEnd := facts.endOfFile
      have filled := usedBound w p sources.1
      have initial : Driver.bill w.initial {} = 4 := by
        conv => lhs;rw [w.start.allocated]
        simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,Machine.blank,
          Machine.extend,Machine.noneDeclared,Arena.addBody,Arena.list,Driver.bill]
      unfold Driver.Paid at work
      rw [initial,show Driver.positionOf {} = 0 from rfl,Nat.sub_zero,Driver.positionOf] at work
      have := Driver.platform
      omega

end

/-! Transport collector validity and the argument list size from
one and the same stored root to the projected worksheet. -/

section

variable {ps : List syntax.Parameter}

open Grammar Provenance Storage

variable {s : Source} {t : raw.Tree} {a : syntax.Application}

theorem collectorCount {vs pats}
    (stored : Reads t (.patterns vs) (.patterns pats))
    (erased : List.Forall₂ Fragment.Parameter vs ps) :
    collectors ps = pats.countP matchesCollect := by
  induction erased generalizing pats with
  | nil => cases stored;rfl
  | cons p _ ih =>
    cases stored with
    | patterns_cons first rest =>
      have tail := ih rest
      unfold collectors at tail ⊢
      cases p <;> cases first <;> simp [List.countP_cons,tail,matchesCollect,Storage.binding]

theorem few {idx : raw.Group} {decl}
    (stored : Reads t (.declaration (.Clauses idx)) (.declaration decl))
    (good : DeclAt s decl) (app : Projection.Procedure t idx a) :
    collectors a.parameters.val ≤ 1 := by
  obtain ⟨g,c,_,get,_,_,first,_,⟨v,params,erased⟩,_⟩ := app
  cases stored with | group atG branches =>
  rw [get] at atG
  cases atG
  cases good with | clauses h _ _ _ =>
  obtain ⟨x,atC,read⟩ := Projection.firstClause branches
  rw [first] at atC
  cases atC
  cases read with | clause head _ =>
  cases h with | mk ok _ =>
  cases head with | level atV level =>
  rw [params] at atV
  cases atV
  rw [collectorCount level erased]
  exact ok.valid

theorem width {n : raw.Node} {e : Term}
    (stored : Reads t (.node n) (.term e)) (run : Projection.Applied t n a) :
    a.arguments.val.length ≤ Driver.amount e := by
  obtain ⟨x,callee,b,get,app,_,_,ns,⟨v,atV,rfl⟩,slots⟩ := run
  cases stored with | node pos child =>
  rw [get] at pos
  cases pos
  rw [app] at child
  cases child with | @call _ _ _ es _ bundle =>
  cases bundle with | bundle here elems =>
  rw [atV] at here
  cases here
  have bound := Driver.itemCount es
  rw [←slots.length_eq,Driver.items_equal elems,Driver.termAmount,beneath,Driver.bulk_cons]
  unfold Driver.amounts at bound
  omega

theorem sized {root : Syntax.Scope} {id : raw.Body}
    (good : ScopeAt s root) (stored : Reads t (.body id) (.scope root))
    (image : Projection.Output t id (.Application a)) :
    collectors a.parameters.val ≤ 1 ∧ a.arguments.val.length ≤ Driver.scopeAmount root := by
  cases image with | call row proc site =>
  obtain ⟨scope,pos,_,ds,u,atRows,eq⟩ := row
  cases stored with | body here _ declarations output =>
  rw [pos] at here
  cases here
  rw [ds] at declarations
  cases declarations with | decls_cons head _ =>
  cases good with | mk _ members _ =>
  refine ⟨few head (members _ (.head _)) proc,?_⟩
  cases output with | bundle get read =>
  rw [atRows] at get
  cases get
  rw [eq] at read
  cases read with | rows_cons node _ =>
  have size := width node site
  simp only [Driver.scopeAmount,contents,Driver.bulk_append,terms,Driver.bulk_cons]
  unfold Driver.amount at size
  omega

end

/-! Discharge the bounds for any admitted projection, even for
programs with a new spelling, grouping or declaration position. -/

section

variable {text : Text} {id : source.Span}

open Grammar Provenance Storage

theorem retained {d : raw.Document} (small : text.val.length ≤ 4096)
    (parse : parser.parse text lexer.MAX_NOTICES .Native = .ok d)
    (clean : d.diagnostics.errors.val = 0) :
    ∃ s root, Corresponds d (some root) ∧ ScopeAt s root ∧ 4 * Driver.scopeAmount root + 1 ≤ Usize.max := by
  obtain ⟨s,m,ds,start,boot⟩ := beginFile (text := text) (by omega) lexer.MAX_NOTICES .Native
  let w : Driver.SourceFile := ⟨text,_,_,s,m,ds,start⟩
  obtain ⟨o,v,run,grammar,_,_,stored,_,_,history⟩ := Driver.document w (startedFile w)
  have eq : v = d := by
    have read := boot.trans run
    rw [parse] at read
    exact (Result.ok_injective read).symm
  subst v
  have lex : Lex.Document text m.input.tape.tokens.val (m.numbers.val.map Lex.value) ds := by
    simpa [Lex.Document,start.bound] using start.lexical
  have rule : language text m.input.tape.tokens.val (m.numbers.val.map Lex.value) .Native o := by
    rw [language,ite_eq_left start.bound]
    exact ⟨s,start.location,grammar⟩
  obtain ⟨root,present⟩ := Option.isSome_iff_exists.mp
    (wholeHasRoot lex rule (history.clear_iff.mp clean))
  rw [present] at stored
  exact ⟨s,root,stored,paidRoot w small grammar present⟩

theorem safeClean {d : raw.Document} (small : text.val.length ≤ 4096)
    (parse : parser.parse text lexer.MAX_NOTICES .Native = .ok d)
    (clean : d.diagnostics.errors.val = 0) :
    (∃ r, Projected text (.Ok r)) ∨ (∃ l, Projected text (.Err l) ∧ l ≠ .Invariant) := by
  obtain ⟨s,root,stored,good,credit⟩ := retained small parse clean
  rcases Projection.project_total stored with ⟨row,project⟩|⟨l,project,ne⟩
  · have image := Projection.sound _ _ project
    cases row with
    | Literal value =>
      obtain ⟨r,ran,_⟩ := Execution.literal_execution text value
      exact .inl ⟨r,.ran parse clean small (.literal project) ran⟩
    | Application a =>
      obtain ⟨id,atId,image⟩ := image
      simp only [Corresponds,atId] at stored
      obtain ⟨few,width⟩ := sized good stored image
      rcases applicationTotal text a few with ⟨l,app,ne⟩ | ⟨p,app,checked,ok⟩
      · exact .inr ⟨l,.outside parse clean small (.call project app),ne⟩
      obtain ⟨r,ran⟩ := executionTotal checked a.site a.arguments ok (by omega)
      exact .inl ⟨r,.ran parse clean small (.call project app) ran⟩
  exact .inr ⟨l,.outside parse clean small (.outside project),ne⟩

theorem runTotal (text : Text) : (∃ r, Projected text (.Ok r)) ∨ (∃ l, Projected text (.Err l) ∧ l ≠ .Invariant) := by
  obtain ⟨d,parse,_⟩ := source_parser text lexer.MAX_NOTICES .Native
  rcases Nat.eq_zero_or_pos d.diagnostics.errors.val with clean|error
  · by_cases small : text.val.length ≤ 4096
    · exact safeClean small parse clean
    rcases Fragment.overExecutionLimit (by omega) parse with ⟨_,done⟩ | ⟨bad,_⟩
    · exact .inr ⟨_,done,by simp⟩
    omega
  obtain ⟨r,run,_⟩ := no_execution text d parse error
  exact .inl ⟨r,run⟩

end

end RustM3.Safety
