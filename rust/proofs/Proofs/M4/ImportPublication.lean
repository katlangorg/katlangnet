import Proofs.M4.ImportCarry

/-! A cache hit attaches only a completed unit. Publication computes
the new closure before attaching the child to its unfinished parent.
Neither transition may change an older completed unit. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.source modules.acquire

variable {m : Modules} {u : graph.Unit} {s : Source} {l k : Loader}
    {r : Request} {g h base : graph.Graph} {n out : reports.Reports}
    {cap : Usize} {profile : reader.Profile} {units : List graph.Unit}
    {ops : Slice prelude.Operation} {inputs : Option Inputs}

theorem Closures.install (ok : Closures m) (entry : Recorded m u s)
    (openUnit : s.completed = false) (root : graph.Instance) :
    Closures (replace m u (installed g u s root)) := by
  let t := installed g u s root
  have same := Retains.update entry openUnit t
  constructor
  · intro j a read i hit
    apply same.finished
    rcases read_after entry t read with ⟨rfl,rfl⟩|⟨_,prior⟩
    · exact ok.imports _ _ entry _ hit
    exact ok.imports _ _ prior _ hit
  intro j a read done
  rcases read_after entry t read with ⟨rfl,rfl⟩|⟨_,prior⟩
  · exact Bool.noConfusion (openUnit.symm.trans done)
  exact ok.retained same prior done

theorem Closures.reuse {id : graph.Instance} (ok : Closures l.state)
    (owner : ¬ Finished l.state r.context.owner) (done : Finished l.state u)
    (use : Reuse l g n r u s id k h out) : Closures k.state := by
  cases use with
  | over => exact ok.move rfl
  | paid _ _ receipt _ add =>
    obtain ⟨_,rfl,_⟩ := receipt
    refine Closures.direct ?_ add owner done
    exact ok.move rfl

theorem Closures.complete {v weight} (ok : Closures m)
    (entry : Recorded m u s) (openUnit : s.completed = false)
    (files : Files (CallerTables.resources inputs) cap profile base m g units)
    (fit : CallerTables.Fits ops inputs) (words : Words.Identifies g.names)
    (fresh : Unclaimed m u s) (result : Resolved m u s v weight) :
    Closures (replace m u (completed s v weight)) := by
  let t := completed s v weight
  have same := Retains.update entry openUnit t
  constructor
  · intro j a read i hit
    apply same.finished
    rcases read_after entry t read with ⟨rfl,rfl⟩|⟨_,prior⟩
    · exact ok.imports _ _ entry _ hit
    exact ok.imports _ _ prior _ hit
  intro j a read done
  rcases read_after entry t read with ⟨rfl,rfl⟩|⟨_,prior⟩
  · obtain ⟨one,members,amount,_⟩ := result.exact entry fresh files fit words (ok.children entry)
    exact ⟨one,members,amount⟩
  exact ok.retained same prior done

theorem Closures.publication {errors prior : Usize} (ok : Closures l.state)
    (entry : Recorded l.state u s) (openUnit : s.completed = false)
    (files : Files (CallerTables.resources inputs) cap profile base l.state g units)
    (fit : CallerTables.Fits ops inputs) (words : Words.Identifies g.names)
    (clean : errors = prior → Unclaimed l.state u s ∧ r.context.owner ≠ u ∧
      ¬ Finished l.state r.context.owner)
    (step : Publication l r u s errors prior k) : Closures k.state := by
  cases step with
  | failed => exact ok
  | @saved v weight _ eq result add =>
    obtain ⟨fresh,other,owner⟩ := clean eq
    have next : Closures (publish l r u s v weight).state :=
      ok.complete entry openUnit files fit words fresh result
    refine next.direct add ?_ ⟨_,written entry (completed s v weight),rfl⟩
    rintro ⟨a,get,yes⟩
    rcases read_after entry (completed s v weight) get with ⟨same,_⟩|⟨_,old⟩
    · exact other same
    exact owner ⟨_,old,yes⟩

end RustM4.SourceImage.Imported
