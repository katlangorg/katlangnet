import KatLangArityLaws.VerdictProvenanceBodies
import KatLangArityLaws.AddressInvariantProduction

open KatLang KatLang.EvaluatorCore

namespace KatLang.VerdictProvenance

/-- Production preserves the verdict invariant and the call's result contract on every outcome. -/
theorem production_sound_all (c : EvalCall) : SoundOver Inv (CallPre c) (evalUnbounded c) (CallPost c) :=
  production_sound evalStep_sound c

/-- The public runner starts with the prelude and an empty value environment. -/
theorem production_entry_runValue (e : Expr) :
    SoundOver Inv (fun _ => True) (evalRunValue e { callStack := [preludeAlg] } []) (fun r h => RV h r) :=
  fun s vs _ => production_sound_all (.evalRunValue e { callStack := [preludeAlg] } []) s vs
    ⟨AddressInvariant.entry_ctx_valid _, VEV.nil⟩

end KatLang.VerdictProvenance
