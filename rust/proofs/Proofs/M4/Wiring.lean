import Relations.M4.Wiring
import Proofs.M4.Provenance

namespace RustM4.Written

open Aeneas.Std katlang_kernel

def contexts : Option KatLang.ScopeCtx → Option KatLang.ScopeCtx → Bool
  | none,none => true
  | some p,some q => KatLang.sameDeclaringScope p q
  | _,_ => false

private theorem eqToken {g : graph.Graph} {i : graph.Parent} {l : graph.HostLevel} {x}
    (valid : Host.Encoding g.levels.val)
    (read : g.levels.val[i.val]? = some l) (token : l.token = some x) : i = x := by
  obtain ⟨⟨j,same,placed⟩,_⟩ := valid _ _ read
  cases Option.some.inj (token.symm.trans placed)
  exact UScalar.eq_of_val_eq same.symm

theorem same {g : graph.Graph} {params i j p q}
    (valid : Host.Encoding g.levels.val)
    (left : Wired g params i p) (right : Wired g params j q) :
    contexts p q = true ↔ i = j := by
  induction left generalizing j q with
  | none => cases right <;> simp [contexts]
  | @level x l a token parent xs ds read placed body _ ih =>
    cases right with
    | none => simp [contexts]
    | @level y m b tok par ys es found present seen rest =>
      have first := eqToken valid read placed
      have second := eqToken valid found present
      subst token tok
      have equal (i j : Nat) : (KatLang.PropertyIdentity.host i == .host j) = (i == j) := rfl
      by_cases eq : x = y
      · subst y
        cases Option.some.inj (found.symm.trans read)
        cases Option.some.inj (seen.symm.trans body)
        have eq := (ih rest).mpr rfl
        cases parent <;> cases par <;> simp [contexts] at eq ⊢ <;>
          unfold KatLang.sameDeclaringScope <;> simp [equal,eq]
      have different : x.val ≠ y.val := fun e => eq (UScalar.eq_of_val_eq e)
      cases parent <;> cases par <;> rw [contexts] <;> unfold KatLang.sameDeclaringScope <;>
        simp [equal,different,eq]

theorem publicWiring {s levels} (built : Host.Built s levels) {e out}
    (run : host.submit s e = .ok out) {params i j} (x y : KatLang.Algorithm)
    (left : Wired out.program params i x.parent)
    (right : Wired out.program params j y.parent) :
    KatLang.sameBlockWiring x y = true ↔ i = j := by
  have valid := (Host.submitted built.valid.1 run).1.2
  have paired := same valid left right
  have reads : KatLang.sameBlockWiring x y = contexts x.parent y.parent := by
    unfold KatLang.sameBlockWiring
    cases x.parent <;> cases y.parent <;> rfl
  rwa [reads]

theorem wiring (a b : graph.Algorithm) :
    blockCode a = blockCode b ↔
      native a.kind = native b.kind ∧ a.identity = b.identity ∧ a.parent = b.parent := by
  have eq {p q} : wire p = wire q ↔ p = q := by cases p <;> cases q <;> simp [wire]
  simp [blockCode,eq]

end RustM4.Written
