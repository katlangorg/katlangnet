import Proofs.Provenance.Reports
import Proofs.WholeSource

/-! Unconditional report positions for the extracted parser. -/

namespace RustM3.Provenance

open Aeneas.Std katlang_kernel Grammar Storage lexer diagnostics

variable {s : Source} {t u : Token} {loc id : Span}
  {e b : Term} {f : Syntax.Form} {site : Syntax.Site} {es os : List Term}
  {g : Group} {a : Syntax.Arm} {hdr : Syntax.Head} {ps : List Pat} {pat : Pat}
  {items : Items} {p q : Point} {ms ns : List Message}

/-- Each diagnostic has either no site, or two justified token lookups
with the same result as scanning the original prefix. -/
theorem report_positions : Location.ReportPositions := by
  intro text cap profile
  obtain ⟨doc,parse,spec⟩ := source_parser text cap profile
  obtain ⟨log,retained,all⟩ := fullHistory spec
  refine ⟨doc,log,parse,spec,retained,all,?_,rfl⟩
  intro d mem
  rw [retained.stored] at mem
  exact all d (List.mem_of_mem_take mem)

end RustM3.Provenance
