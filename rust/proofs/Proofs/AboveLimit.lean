import Proofs.Decisions

/-! A syntax error takes precedence over the execution-only length envelope. Neither a large valid input nor a blocking input can execute. -/

namespace RustM3.Fragment

open Aeneas.Std katlang_kernel lexer RustM2

variable {text : Text}

open diagnostics

variable {doc : raw.Document} {result : core.result.Result evaluation.Report source.Limit}

/-- The public run cannot return a value or a limit past a failed or divergent parser. -/
theorem parsed (done : katlang_kernel.run text = .ok result) :
    ∃ d, parser.parse text MAX_NOTICES .Native = .ok d := by
  rw [katlang_kernel.run] at done
  cases parse : parser.parse text MAX_NOTICES .Native with
  | ret d => exact ⟨d,rfl⟩
  | vis | div => simp [parse] at done

theorem overExecutionLimit (large : 4096 < text.val.length)
    (parse : parser.parse text MAX_NOTICES .Native = .ok doc) :
    (doc.diagnostics.errors.val = 0 ∧ katlang_kernel.run text = .ok (.Err .Length)) ∨
    (0 < doc.diagnostics.errors.val ∧ ∃ r, katlang_kernel.run text = .ok (.Ok r) ∧
      Refusal (refusal doc) r) := by
  rcases Nat.eq_zero_or_pos doc.diagnostics.errors.val with h|h
  · have clear : Notices.blocked doc.diagnostics = .ok false := by simp [Notices.blocked,eqval,h]
    have over : Slice.len text > 4096#usize := by simpa [UScalar.lt_equiv] using large
    exact .inl ⟨h,by simp [katlang_kernel.run,parse,elaboration.elaborate,over,clear]⟩
  exact .inr ⟨h,no_execution text doc parse h⟩

theorem overSourceLimit (large : 2097152 < text.val.length) :
    ∃ d r, parser.parse text MAX_NOTICES .Native = .ok d ∧
      d.root = none ∧ d.diagnostics.prefix.val =
        [⟨.SourceLength (Slice.len text),none,.Error⟩] ∧
      katlang_kernel.run text = .ok (.Ok r) ∧ Refusal (.Source d) r := by
  obtain ⟨d,get,root,_,_,_,_,reports,errors⟩ := RustM3.source_limit text MAX_NOTICES .Native large
  obtain ⟨r,done,refused⟩ := no_execution text d get (by omega)
  have stored : d.diagnostics.prefix.val = [⟨.SourceLength (Slice.len text),none,.Error⟩] := by
    rw [reports.stored,List.take_of_length_le (by simp [MAX_NOTICES])]
  have eq : refusal d = .Source d := by
    simp [refusal,stored]
  exact ⟨d,r,get,root,stored,done,eq ▸ refused⟩

/-- The historical outside-domain dichotomy is incompatible with a
source error taking precedence over the execution envelope. This proof
uses the real entry, without running a large term by reduction. -/
theorem retired_dichotomy : ¬ RustM2.ExactDomain := by
  let text : Text := Slice.from (List.replicate 2097153 32#u16)
    (by rw [List.length_replicate];have := spaceForSource;omega)
  have length : text.val.length = 2097153 := by
    unfold text
    rw [Slice.from_val,List.length_replicate]
  clear_value text
  obtain ⟨_,r,_,_,_,done,_⟩ := overSourceLimit (text := text) (by omega)
  intro h
  rcases h text with ⟨_,eq,_⟩|⟨_,_,_,inside⟩
  · simp [done] at eq
  have := inside.length
  omega

end RustM3.Fragment
