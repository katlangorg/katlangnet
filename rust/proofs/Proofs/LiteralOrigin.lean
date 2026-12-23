import Proofs.Provenance.Payload
import Proofs.FromSource

/-! Transport of the literal tables and flag through every AST edge.
A recovered string can remain as raw syntax, including under a synthetic
load call. It never gives the caller a clean document. -/

namespace RustM3.Origin

open Aeneas.Std katlang_kernel Grammar Provenance Storage Clauses

variable {text : Units} {d : raw.Document} {s : Source} {root : Syntax.Scope}
  {ds : List diagnostics.Diagnostic} {profile : reader.Profile} {loc : source.Span}
  {cap : Nat} {reports : List Message}

theorem patterns (h : ScopeAt s root) {p : Syntax.Pattern} (a : PatternUnder root p) : PatAt s p := by
  induction a with
  | head path mem => cases h.descend path with | mk valid _ => exact valid.patterns _ mem
  | target path mem => cases h.descend path with | assignment ps _ => exact ps _ mem
  | seq _ mem ih => cases ih with | seq terms _ => exact terms _ mem
  | list _ mem ih => cases ih with | list terms _ => exact terms _ mem

theorem backed (h : ScopeAt s root) {o : Option source.Span} (a : SiteOf root o) :
    HasEdges s o := by
  cases a with
  | extent p => cases h.descend p with | mk _ loc => exact loc.1
  | written p => cases h.descend p with | mk _ loc => exact loc.2
  | «name» p => cases h.descend p with | resolve site => exact site.present
  | member p => cases h.descend p with | dot _ site _ _ => exact site.present
  | spread p => cases h.descend p with | spread _ site => exact site.present
  | property p => cases h.descend p with | single site _ _ => exact site.present
  | output p => cases h.descend p with | single _ _ mark => exact mark
  | family p => cases h.descend p with | clauses _ _ _ mark => exact mark
  | clauseName p => cases h.descend p with | mk head _ => exact head.nameSpan.present
  | clauseHead p => cases h.descend p with | mk head _ => exact head.headSpan.present
  | clauseWhole p => cases h.descend p with | mk head _ => exact head.whole.present
  | clauseMark p => cases h.descend p with | mk head _ => exact head.marked
  | binder p => cases patterns h p with | bind site _ => exact site.present
  | collect p => cases patterns h p with | bind _ site => exact AtEdges.present site
  | numeric p => cases patterns h p with | num site _ => exact site.present
  | quoted p => cases patterns h p with | string site _ => exact site.present
  | boolean p => cases patterns h p with | boolean site => exact site.present
  | sequence p => cases patterns h p with | seq _ site => exact site
  | list p => cases patterns h p with | list _ site => exact site

theorem number (raw : s.rawTokens = d.tokens.val)
    (lex : Lex.Spells text.val 0 1 1 0 d.tokens.val (d.numbers.val.map Lex.value) ds)
    {i : Nat} (h : NumberAt s i) : NumberOf d i := by
  obtain ⟨t,mem,j,read,rfl⟩ := h
  rw [raw] at mem
  have ⟨kind,bound⟩ := numberBounds lex _ mem _ read
  exact ⟨by simpa using bound,t,mem,kind,j,read,rfl⟩

theorem quotedText (raw : s.rawTokens = d.tokens.val)
    (lex : Lex.Spells text.val 0 1 1 0 d.tokens.val (d.numbers.val.map Lex.value) ds)
    (bounded : text.val.length ≤ 2097152) (sink : History d ds reports cap)
    {r : Bool} (h : StringAt s loc r) : TextOf text d loc r := by
  obtain ⟨t,mem,kind,payload,rfl⟩ := h
  rw [raw] at mem
  obtain ⟨actual,fault⟩ := quoteSource lex _ mem kind payload
  refine ⟨t,mem,kind,payload,rfl,actual,?_,?_⟩
  · obtain ⟨_,_,_,first,_,_,ordered,last,_⟩ := actual
    have tokens := (Location.page lex rfl).1
    have start : t.span.start.val ≤ loc.start.val := by omega
    exact ⟨resolved tokens bounded ⟨t,mem,start,ordered.trans last⟩,
      resolved tokens bounded ⟨t,mem,start.trans ordered,last⟩,rfl⟩
  intro bad
  apply Nat.pos_of_ne_zero
  intro no
  have clean := sink.clear_iff.mp no
  simp [fault bad] at clean

theorem locations (h : ScopeAt s root)
    (raw : s.rawTokens = d.tokens.val)
    (lex : Lex.Spells text.val 0 1 1 0 d.tokens.val (d.numbers.val.map Lex.value) ds)
    (bounded : text.val.length ≤ 2097152) (sink : History d ds reports cap) :
    Sources text d root := by
  have map : ∀ {o}, HasEdges s o → Location.Mapped text d.tokens.val o :=
    fun {_} ok => syntactic (Location.page lex rfl).1 bounded raw ok
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro loc r path
    cases h.descend path with
    | string src => exact quotedText raw lex bounded sink src
  · intro n path
    cases h.descend path with
    | num src => exact number raw lex src
  · intro loc id path
    cases patterns h path with
    | string _ src =>
      obtain ⟨r,proof⟩ := src
      exact ⟨r,quotedText raw lex bounded sink proof⟩
  · intro neg n id path
    cases patterns h path with
    | num _ src => exact number raw lex src
  · exact fun _ site => map (backed h site)

theorem origins : LiteralSources := by
  intro input capacity policy
  obtain ⟨document,parsed,spec⟩ := source_parser input capacity policy
  refine ⟨document,parsed,spec,?_⟩
  intro scope stored
  obtain ⟨lexical,o,lex,grammar,body,_,_,sink⟩ := spec
  have retained := Clauses.sameRoot stored body
  unfold language at grammar
  split at grammar
  next bounded =>
    unfold Lex.Document at lex
    rw [ite_eq_left bounded] at lex
    obtain ⟨source,link,toplevel⟩ := grammar
    exact locations (typedRoot (Provenance.page link) toplevel retained) link.raw lex bounded sink
  rw [grammar.2.2] at retained
  cases retained

/-- This covers the URL position of both an implicit and an explicit
load, even when its diagnostic fell beyond the displayed prefix. -/
theorem recovered (input : Units) :
    ∃ document, parser.parse input lexer.MAX_NOTICES .Native = .ok document ∧
      ∀ tree loc, Corresponds document (some tree) →
        Within tree (.form (.string loc true)) →
        ∃ r, katlang_kernel.run input = .ok (.Ok r) ∧ RustM2.Refusal (refusal document) r := by
  obtain ⟨document,parsed,_,all⟩ := origins input lexer.MAX_NOTICES .Native
  refine ⟨document,parsed,?_⟩
  intro tree loc stored path
  obtain ⟨_,_,_,_,_,_,_,bad⟩ := (all tree stored).1 loc true path
  exact no_execution input document parsed (bad rfl)

end RustM3.Origin
