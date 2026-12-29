import Proofs.M4.AbsentSeries
import Proofs.M4.AbsentAcquire

/-! Apply the actual native installation and the caller table
bound to the physical workload of the unavailable-module scan. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open SourceImage

variable {h v : graph.Graph} {ops : Slice prelude.Operation} {p : prelude.Prelude}
  {t : RustM3.Units} {d : raw.Document}

theorem install (call : prelude.install h ops = .ok (p,v)) :
    Frame h v (138 + 3 * ops.val.length) := by
  simp only [prelude.install,lift,bind_ok,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at call
  obtain ⟨⟨owner,base⟩,first,call⟩ := returned call
  obtain ⟨_,std,call⟩ := returned call
  obtain ⟨⟨_,_⟩,load,call⟩ := returned call
  obtain ⟨⟨math,space⟩,ns,call⟩ := returned call
  obtain ⟨⟨_,names⟩,_,call⟩ := returned call
  obtain ⟨⟨_,top⟩,key,call⟩ := returned call
  obtain ⟨_,pairs,call⟩ := returned call
  obtain ⟨extra,extensions,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,last⟩,_,call⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have built := ((fresh first).trans (builtins base owner _ std)).trans (register load)
  have prefixRows := ((built.trans (fresh ns)).trans (.names space names)).trans (member key)
  have all := (prefixRows.trans (functions top owner math _ pairs)).trans
    (operations (ops := ops.val) (rest_start _) extensions)
  exact all.trans (.names extra last)

theorem installed (stage : Initial t d ops g h p v) (fit : CallerTables.Fits ops none)
    (safe : Safe h) (small : size h ≤ 2936013796) : Readable v ∧ Fits v := by
  have work := install stage.install
  have lowered := PropertyOwners.append _ _ _ _ (PropertyOwners.empty g stage.first) _ stage.appended
  have placed := PropertyOwners.install _ _ lowered _ stage.install
  refine ⟨(work.holds safe).readable placed,?_⟩
  have cap := work.fits
  have wide := RustM3.Driver.platform
  simp only [CallerTables.Fits] at fit
  change size v + 1 ≤ Usize.max
  omega

end RustM4.Configured.Absent
