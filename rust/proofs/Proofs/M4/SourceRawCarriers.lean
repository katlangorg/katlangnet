import Proofs.M4.SourceRawPaths

/-! A group can replace its sole child by a fresh copy. The two
expressions then have the same paths even when both hold the same
block address. Only the replacement needs to remain in the parser's
live expression forest. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceDeclaredJobs SourceFormJobs

namespace Contains

variable {a t : raw.Tree} {b i : raw.Body} {s : raw.Scope}
  {m n : raw.Node} {e x : raw.Expr} {j : Job}

/-- A path through an expression must start at one of its original
operands. The stored lexical fallback of a member is not an operand. -/
theorem operands (get : t.nodes.val[n.val]? = some e) :
    Contains t b (.row n) ↔ ∃ k ∈ uses t e.form, Contains t b k := by
  constructor
  · intro path
    cases path with
    | operand read hit prior =>
      cases Option.some.inj (read.symm.trans get)
      exact ⟨_,hit,prior⟩
  rintro ⟨_,hit,prior⟩
  exact operand get hit prior

theorem copied (get : t.nodes.val[n.val]? = some e) (read : t.nodes.val[m.val]? = some x)
    (same : e.form = x.form) : Contains t b (.row n) ↔ Contains t b (.row m) := by
  rw [operands get,operands read,same]

theorem block (get : t.nodes.val[n.val]? = some e) (shape : e.form = .Block i) :
    Contains t b (.row n) ↔ Contains t b (.body i) := by
  simp only [operands get,shape,uses,List.mem_singleton,exists_eq_left]

/-- Without declarations or opens a scope can carry a declaring
body only through its output. -/
theorem output (get : t.bodies.val[i.val]? = some s)
    (empty : s.declarations.val = []) (closed : rows t s.opens = [])
    (other : b ≠ i) :
    Contains t b (.body i) ↔ ∃ k ∈ rows t s.output, Contains t b k := by
  constructor
  · intro path
    cases path with
    | here => exact (other rfl).elim
    | field read hit prior =>
      cases Option.some.inj (read.symm.trans get)
      exact ⟨_,by simpa only [source_rows,closed,List.nil_append] using hit,prior⟩
    | member read mem _ _ =>
      cases Option.some.inj (read.symm.trans get)
      simp [empty] at mem
  rintro ⟨k,hit,prior⟩
  exact field get (List.mem_append_right _ hit) prior

/-- Extending a parser state preserves all prior paths if every old
edge remains at its address. New opens, outputs and arms may be added. -/
theorem transport
    (nodes : ∀ (k : raw.Node) x, a.nodes.val[k.val]? = some x →
      ∃ y, t.nodes.val[k.val]? = some y ∧ uses a x.form ⊆ uses t y.form)
    (scopes : ∀ (i : raw.Body) u, a.bodies.val[i.val]? = some u →
      ∃ v, t.bodies.val[i.val]? = some v ∧ source_rows a u ⊆ source_rows t v ∧
        ∀ d ∈ u.declarations.val, d ∈ v.declarations.val ∧ destinations a d ⊆ destinations t d)
    (path : Contains a b j) : Contains t b j := by
  induction path with
  | here => exact here
  | operand read hit _ ih =>
    obtain ⟨_,get,keep⟩ := nodes _ _ read
    exact operand get (keep hit) ih
  | field read hit _ ih =>
    obtain ⟨_,get,keep,_⟩ := scopes _ _ read
    exact field get (keep hit) ih
  | member read mem hit _ ih =>
    obtain ⟨_,get,_,keep⟩ := scopes _ _ read
    exact member get (keep _ mem).1 ((keep _ mem).2 hit) ih

end Contains

end RustM4.SourceAdmission.SourceBranches
