import Proofs.Provenance.Structural
import Proofs.Endpoint

/-! Both normal completion and early refusal preserve the entire log of sites. -/

namespace RustM3.Provenance

open Aeneas.Std katlang_kernel Grammar Storage lexer diagnostics

section

variable {s : Source} {t : Token} {loc : Span} {p q : Point} {ms : List Message}

theorem finalNotes {root : Syntax.Scope} (log : LogAt s p) (ok : ScopeAt s root) :
    All (NoteAt s) (finalTree p root).reports := by
  have paths : All (EntryAt s) (weightedPaths root) :=
    routeAt _ (branchAt (scopePaths root ok) 1) _ (blank _)
  unfold finalTree
  dsimp only
  split
  · rename_i item get
    have blame := (paths item (List.mem_of_find?_eq_some get)).1
    exact All.append (sites log.1) (single blame)
  apply All.append (sites log.1)
  intro msg mem
  obtain ⟨entry,atEntry,eq⟩ := List.mem_filterMap.mp mem
  cases h : entry.missing with
  | none => simp [h] at eq
  | some loc =>
    have stored := (paths entry atEntry).2 loc h
    simp [h] at eq
    subst msg
    exact stored.present

theorem PageOk.allReports (h : PageOk s) {o : Outcome} (rule : whole s o) :
    All (NoteAt s) o.reports := by
  obtain ⟨result,derived,finished⟩ := rule
  have sources := Traced.holds h.closed derived
    (h.scope .file (ItemsAt.empty _)) (initialLog s)
  cases result with
  | halted q =>
    obtain ⟨rfl,_⟩ := finished
    exact sources.1
  | endOf p root =>
    obtain ⟨_,_,_,rfl⟩ := finished
    exact finalNotes sources.1 sources.2

theorem recorded {ds : List Diagnostic} {t : raw.Tree}
    (info : List.Forall₂ (ReportOf t) ds ms) (log : All (NoteAt s) ms) :
    All (fun d => HasEdges s d.location) ds := by
  induction info with
  | nil => exact nil _
  | cons h _ ih =>
    cases h
    exact All.cons log.head (ih log.tail)

end

/-! Both endpoints of every written report resolve to exact UTF-16 coordinates. -/

section

variable {s : Source} {t : Token} {loc : Span} {p : Point}

open Location

variable {text : Units} {ts : List Token} {n : source.Offset}

theorem resolved (ok : Location.OnPage text.val ts) (bound : text.val.length ≤ 2097152)
    (reachable : Reach ts n.val) : Resolved text ts n := by
  obtain ⟨t,get,left,right,room,whereAt⟩ := locate_unit ok reachable bound
  obtain ⟨p,read,eq⟩ := source_positions text n bound (reach_bound ok reachable)
  exact ⟨t,p,get,left,right,room,read,eq,eq.trans whereAt⟩

theorem Edge.reach (ok : Location.OnPage text.val ts) (raw : s.rawTokens = ts)
    (edge : Edge s n) : Reach ts n.val := by
  obtain ⟨t,here,start|last⟩ := edge
  · rw [raw] at here
    subst n
    exact ⟨t,here,le_rfl,(ok.1 _ here).1⟩
  rw [raw] at here
  subst n
  exact ⟨t,here,(ok.1 _ here).1,le_rfl⟩

theorem syntactic {o : Option Span}
    (ok : Location.OnPage text.val ts) (bound : text.val.length ≤ 2097152)
    (raw : s.rawTokens = ts) (edge : HasEdges s o) :
    Mapped text ts o := by
  cases o with
  | none => rfl
  | some loc =>
    have h := edge loc rfl
    exact ⟨resolved ok bound (h.1.reach ok raw),resolved ok bound (h.2.reach ok raw),rfl⟩

theorem lexicalMapped {o : Option Span}
    (ok : Location.OnPage text.val ts) (bound : text.val.length ≤ 2097152)
    (supplied : Supplied ts o) : Mapped text ts o := by
  cases o with
  | none => rfl
  | some loc =>
    obtain ⟨_,left,right⟩ := supplied
    exact ⟨resolved ok bound left,resolved ok bound right,rfl⟩

theorem fullHistory {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (spec : Spec Grammar.language text cap profile d) :
    ∃ history : List Diagnostic, Retains d.diagnostics history (min cap.val 1000) ∧
      ∀ msg ∈ history, Mapped text d.tokens.val msg.location := by
  obtain ⟨lex,out,doc,tree,_,_,_,actual,rel,sink⟩ := spec
  refine ⟨lex ++ actual,sink,?_⟩
  have tokens := document_page doc
  unfold Grammar.language at tree
  unfold Lex.Document at doc
  split at tree <;> rename_i bound
  · rw [ite_eq_left bound] at doc
    obtain ⟨s,link,grammar⟩ := tree
    have log := recorded rel ((Provenance.page link).allReports grammar)
    intro msg mem
    rcases List.mem_append.mp mem with early|late
    · exact lexicalMapped tokens bound (stored doc msg early)
    exact syntactic tokens bound link.raw (log _ late)
  rw [ite_eq_right bound] at doc
  rw [tree.2.2] at rel
  change List.Forall₂ _ actual [] at rel
  cases rel
  intro msg mem
  simp [doc.2.2] at mem
  subst msg
  rfl

end

end RustM3.Provenance
