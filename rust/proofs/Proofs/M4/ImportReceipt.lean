import Proofs.M4.ImportOwed

/-! A cache hit reuses the same unit number and creates another
occurrence. For a first completion, no old splice referred to this
unit, so publishing it affects only the new receipt. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.source modules.acquire

variable {l b k : Loader} {r : Request} {u : graph.Unit} {s : Source}
    {g h : graph.Graph} {id : graph.Instance} {n out : reports.Reports}

private theorem attach {m : Modules} {e : Splice} (ok : ExactImports m)
    (known : Events m) (entry : Recorded m u s) (done : s.completed = true)
    (table : b.state.sources = m.sources) (unit : e.unit = u)
    (log : b.state.splices.val = m.splices.val ++ [e])
    (step : Direct b k e.owner u) : ExactImports k.state := by
  have pending := ok.paid (l := b) entry done table unit log
  exact pending.record (known.splice entry table unit log) step

theorem ExactImports.reuse (ok : ExactImports l.state) (known : Events l.state)
    (entry : Recorded l.state u s) (done : s.completed = true)
    (step : Reuse l g n r u s id k h out) : ExactImports k.state := by
  cases step with
  | over => exact ok.move rfl rfl
  | paid _ _ receipt _ add =>
    obtain ⟨spl,rfl,log⟩ := receipt
    let paid := charged l s.weight
    let mid := {paid with state := {paid.state with splices := spl}}
    exact attach (e := ⟨r.literal.node,u,r.context.owner,true⟩) (b := mid)
      ok known entry done rfl rfl log add

theorem ExactImports.publication {errors prior : Usize}
    (ok : ExactImports l.state) (known : Events l.state)
    (entry : Recorded l.state u s) (openUnit : s.completed = false)
    (first : ¬∃ e ∈ l.state.splices.val, e.unit = u)
    (receipt : Receipt (cleared l r) b r u false)
    (step : Publication b r u s errors prior k) : ExactImports k.state := by
  obtain ⟨spl,rfl,log⟩ := receipt
  let e : Splice := ⟨r.literal.node,u,r.context.owner,false⟩
  cases step with
  | failed => exact ok.unpaid (e := e) entry openUnit rfl rfl log
  | @saved v weight _ _ _ add =>
    let t := completed s v weight
    have old := ok.update (t := t) known entry rfl (.inr first)
    let mid := {cleared l r with state := {l.state with splices := spl}}
    exact attach (e := e) (b := publish mid r u s v weight) old (known.update entry t)
      (written entry t) rfl rfl rfl log add

theorem ExactImports.imports {m : Modules} {region : lower.Region} {d : raw.Document}
    (ok : ExactImports m) (saved : Closures m)
    (order : graph.Unit → Nat)
    (sites : ∀ e ∈ m.splices.val, order e.unit < order e.owner ∧
      (if e.owner = 0#usize then SourceImage.Address region d e.written
       else ∃ s base, Recorded m e.owner s ∧ s.region = some base ∧
         SourceImage.Address base s.tree e.written)) :
    Imports m region d :=
  ⟨order,sites,fun i x entry => ⟨ok i x entry,saved.exact i x entry⟩⟩

end RustM4.SourceImage.Imported
