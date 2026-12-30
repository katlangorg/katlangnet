import Proofs.M4.DiscoverFetch
import Proofs.M4.DiscoverOrigin
import Proofs.M4.ImportBoot

/-! Initial work-stack credit at the registered loader. The
submitted source has already been charged. Only its unused allowance
is available to the importer and its children. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel Configured Configured.Absent Imported modules.acquire

variable {d : raw.Document} {t : Slice U16} {ops : Slice prelude.Operation}
  {inputs : modules.source.Inputs} {cap : Usize} {profile : reader.Profile} {price : Nat}

theorem stack_credit (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0) (legal : ¬Loading.Over t (some inputs))
    (rate : ScanRate price) (fit : Imported.Fits price inputs) :
    volume d.tree + allowance price inputs t + 1 ≤ Usize.max := by
  have short : t.val.length ≤ 2097152 := by
    by_contra long
    obtain ⟨_,again,_,_,_,_,_,_,error⟩ := RustM3.source_limit t cap profile (by omega)
    cases Result.ok_injective (read.symm.trans again)
    omega
  have inside : t.val.length ≤ ceiling inputs := by
    apply le_min _ (by omega)
    exact Nat.le_of_not_gt fun over => legal ⟨inputs,rfl,short,over⟩
  have eq := congrArg (price * ·) (Nat.add_sub_of_le inside)
  rw [Nat.mul_add] at eq
  have := rate _ _ _ _ read clean
  unfold Imported.Fits at fit
  unfold allowance
  omega

theorem initial_reserve {g h v : graph.Graph} {p : prelude.Prelude}
    {l : Loader} {names : graph.Names} {cfg : Settings} {root : graph.Instance}
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (legal : ¬Loading.Over t (some inputs)) (rate : ScanRate price) (fit : Imported.Fits price inputs)
    (data : CallerTables.Fits ops (some inputs)) (policy : budget.Policy)
    (separate : Separated t d) (stage : Initial t d ops g h p v) (atRoot : d.root = some root)
    (built : Resources.Built v cfg inputs l names) (len : cfg.length = Slice.len t)
    (space : Capacity {v with names} (spare price l)) :
    ∃ xs : Sites, modules.discover.sites {v with names} l.directive (start root) = .ok xs ∧
      Reserve price l {v with names} (Loading.visits top xs.val) := by
  have valid := Unloaded.without_resources data
  obtain ⟨links,inside⟩ := source_links stage read valid policy
  have count := sufficient links (inside _ atRoot) (separate _ atRoot _ _ stage.first stage.appended)
  obtain ⟨xs,scan,slots⟩ := initial_scan stage read valid policy count built.names l.directive
  refine ⟨xs,scan,space,?_⟩
  rw [Imported.balance built len]
  have := lowered_size stage read
  have := stack_credit read clean legal rate fit
  simp only [Loading.visits,List.length_map]
  omega

end RustM4.SourceImage.Discovery
