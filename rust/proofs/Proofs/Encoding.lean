import Relations.Encoding
import Proofs.Locations
import Proofs.AboveLimit

/-! Model the bounded UTF-16 read at the Rust string boundary. -/

namespace RustM2

open KatLang katlang_kernel

namespace Encoding

open Aeneas.Std

def read (s : String) : Text :=
  Slice.from ((units s).take 2097153) (by rw [List.length_take]; have := RustM3.spaceForSource; omega)

theorem low {i xs ts} (h : Spells i xs ts) : ∀ u ∈ xs, u.val ≤ 12288 := by
  induction h with
  | nil => simp
  | space white _ ih =>
    simp only [List.mem_cons]
    intro u mem
    rcases mem with rfl|tl
    · simp [horizontal] at white
      omega
    exact ih _ tl
  | symbol kind _ _ _ ih =>
    intro u mem
    rcases List.mem_cons.mp mem with rfl|tl
    · generalize u.val = n at kind ⊢
      cases kind <;> decide
    exact ih _ tl
  | word first tail _ _ _ _ _ ih =>
    intro u mem
    rcases List.mem_append.mp mem with left|right
    · have h' := word_ascii first tail _ left
      omega
    exact ih _ right

theorem scalar_roundtrip (cs : List Char)
    (bmp : ∀ u ∈ cs.flatMap utf16, u.val ≤ 12288) :
    (cs.flatMap utf16).map (fun u => Char.ofNat u.val) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons] at bmp ⊢
    have tail := ih fun u h => bmp u (List.mem_append_right _ h)
    rw [List.map_append,tail]
    unfold utf16 at bmp ⊢
    split
    · simp
    next large =>
      rw [dite_eq_right large] at bmp
      have h := bmp _ (.head _)
      rw [U16.ofNatCore_val_eq] at h
      omega

/-- The source judgement uses the *entire* scalar expansion. -/
def Source (s : String) (p : Parsed) : Prop :=
  ∃ t : Text, t.val = units s ∧ Input t p

variable {s : String} {p : Parsed}

theorem complete_read (h : Input (read s) p) : (read s).val = units s := by
  have bounded := h.length
  simp only [read,Slice.from_val,List.length_take] at bounded
  rw [read,Slice.from_val]
  exact List.take_of_length_le (by omega : (units s).length ≤ 2097153)

theorem represents : Source s p ↔ Input (read s) p := by
  constructor
  · rintro ⟨t,whole,input⟩
    have length := input.length
    rw [whole] at length
    have eq : read s = t := by
      apply Slice.ext
      rw [read,Slice.from_val]
      exact ((List.take_of_length_le (by omega : (units s).length ≤ 2097153)).trans whole.symm)
    rwa [eq]
  · intro input
    exact ⟨_,complete_read input,input⟩

theorem within_source (h : (units s).length ≤ 2097152) : (read s).val = units s := by
  rw [read,Slice.from_val,List.take_of_length_le (by omega)]

theorem overlength (large : 4096 < (units s).length)
    {r} (done : katlang_kernel.run (read s) = .ok r) :
    r = .Err .Length ∨ ∃ report issue, r = .Ok report ∧ Refusal issue report := by
  have h : 4096 < (read s).val.length := by simp [read,large]
  obtain ⟨d,get⟩ := RustM3.Fragment.parsed done
  rcases RustM3.Fragment.overExecutionLimit h get with ⟨_,limit⟩|⟨_,report,fail,info⟩
  · rw [done] at limit;exact .inl (by simpa using limit)
  rw [done] at fail
  exact .inr ⟨report,_,by simpa using fail,info⟩

theorem beyond_source (large : 2097152 < (units s).length) :
    ∃ d r, katlang_kernel.run (read s) = .ok (.Ok r) ∧ Refusal (.Source d) r ∧
      d.root = none ∧ d.diagnostics.prefix.val =
        [⟨.SourceLength (Slice.len (read s)),none,.Error⟩] := by
  obtain ⟨d,r,_,absent,first,done,refused⟩ := RustM3.Fragment.overSourceLimit
    (text := read s) (by simp [read,large])
  exact ⟨d,r,done,refused,absent,first⟩

theorem worksheet (inside : Source s p) :
    ∃ r, katlang_kernel.run (read s) = .ok (.Ok r) ∧ Locations.Safe (read s) r ∧
      match issueFor p with
      | some d => Refusal d r
      | none => Live (read s) p.worksheet r := by
  obtain ⟨r,run,spec⟩ := source_observation _ _ (represents.mp inside)
  exact ⟨r,run,Locations.reported (represents.mp inside) run,spec⟩

theorem spelling_roundtrip (inside : Source s p) :
    (read s).val = units s ∧ spelling (read s).val = s := by
  have input := represents.mp inside
  have whole := complete_read input
  refine ⟨whole,?_⟩
  obtain ⟨_,lex,_⟩ := input.grammar
  rw [whole] at lex ⊢
  exact (congrArg String.ofList (scalar_roundtrip s.toList (low lex))).trans String.ofList_toList

theorem limit_outside {limit} (unsupported : katlang_kernel.run (read s) = .ok (.Err limit)) :
    ¬∃ p, Source s p := by
  rintro ⟨p,h⟩
  exact RustM2.limit_outside unsupported ⟨p,represents.mp h⟩

end Encoding
end RustM2
