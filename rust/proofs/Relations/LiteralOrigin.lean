import Relations.Occurrence
import Relations.ReportPositions

/-! Literal provenance under grouping, open sugar and recovery. The
paths start at the stored root, including bodies of unused clauses. -/

namespace RustM3.Origin

open Aeneas.Std katlang_kernel lexer Clauses

inductive PatternUnder (root : Syntax.Scope) : Syntax.Pattern → Prop where
  | head {h b p} : Within root (.arm (.mk h b)) → p ∈ h.parameters → PatternUnder root p
  | target {i j ps b p} : Within root (.declaration (.assignment i j ps b)) →
      p ∈ ps → PatternUnder root p
  | seq {ps loc p} : PatternUnder root (.seq ps loc) → p ∈ ps → PatternUnder root p
  | list {ps loc p} : PatternUnder root (.list ps loc) → p ∈ ps → PatternUnder root p

/-- The slice excludes the opening quote and any closing quote. It
ends exactly at the first closing quote, physical line end or EOF.
Only a closed, single-quoted literal can be used without recovery. -/
def Quoted (xs : List U16) (t : Token) (loc : source.Span) : Prop :=
  ∃ u, xs[t.span.start.val]? = some u ∧ (u.val = 34 ∨ u.val = 39) ∧
    loc.start.val = t.span.start.val + 1 ∧
    loc.end.val = loc.start.val + (Lex.raw u (xs.drop loc.start.val)).length ∧
    t.span.end.val = loc.end.val + (Lex.closed u (xs.drop loc.start.val)).toNat ∧
    loc.start.val ≤ loc.end.val ∧ loc.end.val ≤ t.span.end.val ∧ t.span.end.val ≤ xs.length ∧
    (t.fault = none ↔ u.val = 39 ∧ Lex.closed u (xs.drop loc.start.val) = true)

def TextOf (text : Units) (d : raw.Document) (loc : source.Span) (recovered : Bool) : Prop :=
  ∃ t ∈ d.tokens.val, t.kind = .StringLiteral ∧ t.payload = .Content loc ∧
    t.fault.isSome = recovered ∧ Quoted text.val t loc ∧
    Location.Mapped text d.tokens.val (some loc) ∧
    (recovered = true → 0 < d.diagnostics.errors.val)

def NumberOf (d : raw.Document) (id : Nat) : Prop :=
  id < d.numbers.val.length ∧
    ∃ t ∈ d.tokens.val, t.kind = .Number ∧ ∃ n, t.payload = .Number n ∧ n.val = id

/-- Source locations carried by the syntax itself. String content,
whose endpoints can lie inside a token, is covered by TextOf. -/
inductive SiteOf (root : Syntax.Scope) : Option source.Span → Prop where
  | extent {f site} : Within root (.term (.mk f site)) → SiteOf root site.extent
  | written {f site} : Within root (.term (.mk f site)) → SiteOf root site.written
  | name {id} : Within root (.form (.resolve id)) → SiteOf root (some id)
  | member {e id xs f} : Within root (.form (.dot e id xs f)) → SiteOf root (some id)
  | spread {e id} : Within root (.form (.spread e id)) → SiteOf root (some id)
  | property {id b pub mark} : Within root (.declaration (.single id b pub mark)) →
      SiteOf root (some id)
  | output {id b pub mark} : Within root (.declaration (.single id b pub mark)) → SiteOf root mark
  | family {g a rest} : Within root (.declaration (.clauses g a rest)) → SiteOf root g.marked
  | clauseName {h b} : Within root (.arm (.mk h b)) → SiteOf root (some h.nameSpan)
  | clauseHead {h b} : Within root (.arm (.mk h b)) → SiteOf root (some h.headSpan)
  | clauseWhole {h b} : Within root (.arm (.mk h b)) → SiteOf root (some h.whole)
  | clauseMark {h b} : Within root (.arm (.mk h b)) → SiteOf root h.marked
  | binder {id m} : PatternUnder root (.bind id m) → SiteOf root (some id)
  | collect {id mark} : PatternUnder root (.bind id (.collect mark)) → SiteOf root (some mark)
  | numeric {v n id} : PatternUnder root (.num v n id) → SiteOf root (some id)
  | quoted {body id} : PatternUnder root (.string body id) → SiteOf root (some id)
  | boolean {v id} : PatternUnder root (.boolean v id) → SiteOf root (some id)
  | sequence {ps loc} : PatternUnder root (.seq ps loc) → SiteOf root loc
  | list {ps loc} : PatternUnder root (.list ps loc) → SiteOf root loc

def Sources (text : Units) (d : raw.Document) (root : Syntax.Scope) : Prop :=
  (∀ loc r, Within root (.form (.string loc r)) → TextOf text d loc r) ∧
  (∀ n, Within root (.form (.num n)) → NumberOf d n) ∧
  (∀ loc id, PatternUnder root (.string loc id) → ∃ r, TextOf text d loc r) ∧
  (∀ neg n id, PatternUnder root (.num neg n id) → NumberOf d n) ∧
  (∀ o, SiteOf root o → Location.Mapped text d.tokens.val o)

def LiteralSources : Prop :=
  ∀ text cap profile, ∃ d, parser.parse text cap profile = .ok d ∧
    Spec Grammar.language text cap profile d ∧
    ∀ root, Storage.Corresponds d (some root) → Sources text d root

end RustM3.Origin
