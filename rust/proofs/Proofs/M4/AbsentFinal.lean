import Proofs.M4.AbsentIndex

/-! Connect the bound and trace to the public input. The limit
does not depend on address facts. Only parses that ran the stack
machine need to establish the remaining indices. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open SourceImage ParserRoom RustM3

variable {h v : graph.Graph} {d : raw.Document} {p : prelude.Prelude}
  {t : Units} {ops : Slice prelude.Operation} {cap : Usize} {profile : reader.Profile}

theorem visitor_room (stage : Initial t d ops g h p v) (fit : CallerTables.Fits ops none)
    (read : parser.parse t cap profile = .ok d) : Fits v := by
  have lowered := (lowered_size stage read).trans (small read)
  have built := (install stage.install).fits
  have wide := Driver.platform
  simp only [CallerTables.Fits] at fit
  change size v + 1 ≤ Usize.max
  omega

theorem tokenless (read : parser.parse t cap profile = .ok d)
    (blank : d.tokens.val = []) : Indices d.tree := by
  obtain ⟨l,_,tokenized,lex',_,_⟩ := Lex.tokenize t cap
  have tokens : l.items.val = [] := by
    obtain ⟨_,again,spec⟩ := source_parser t cap profile
    cases Result.ok_injective (again.symm.trans read)
    obtain ⟨ds,o,lex,_⟩ := spec
    exact (Grammar.onePartition lex' lex).1.trans blank
  rw [parser.parse,tokenized,bind_ok] at read
  simp [raw.Tree.new,alloc.vec.Vec.is_empty,tokens] at read
  subst d
  constructor <;> simp

theorem returned_indices (all : ∀ (w : Driver.SourceFile) q, Reached w q → Indices q.tree)
    (read : parser.parse t cap profile = .ok d) : Indices d.tree := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨w,_,_,_,_,q,seen,_,tree⟩ := actual le read
    rw [←tree]
    exact all w q seen
  obtain ⟨_,again,_,blank,_⟩ := source_limit t cap profile (by omega)
  cases Result.ok_injective (again.symm.trans read)
  exact tokenless again blank

theorem closed (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (valid : Indices d.tree) (policy : budget.Policy) : Acquires t d ops profile policy :=
  submission fit (fun _ _ _ _ stage => indexed stage fit read valid) read policy

theorem no_tokens (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (blank : d.tokens.val = []) (policy : budget.Policy) : Acquires t d ops profile policy :=
  closed read fit (tokenless read blank) policy

end RustM4.Configured.Absent
