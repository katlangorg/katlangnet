import Proofs.M4.ImportEntries

/-! The two writes in Loader.parsed publish the same root. Earlier
events remain valid in the updated table and the newly appended source
appears exactly once at the end of the unit list. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.source

variable {m : Modules} {u : graph.Unit} {s : Source} {g h v : graph.Graph}
  {root : graph.Instance} {a : graph.Algorithm} {left : Nat}
  {resources : List SourceImage.Resource} {units : List graph.Unit} {events : List Splice}

def installed (g : graph.Graph) (u : graph.Unit) (s : Source) (root : graph.Instance) :=
  {s with region := some (Lowering.baseOf u g),root := some root}

def tag (h : graph.Graph) (u : graph.Unit) (root : graph.Instance) (a : graph.Algorithm) :=
  Lowering.put h root {a with module := some u}

theorem Placed.tagged (put : Placed u s g h root a left) :
    Marked h (tag h u root a) root (some u) :=
  ⟨a,_,put.atRoot,rfl,RustM3.write_val _ _ _⟩

theorem Placed.install (put : Placed u s g h root a left)
    (atUnit : Recorded m u s) (blank : s.root = none)
    (run : History resources m v g units events) :
    History resources (replace m u (installed g u s root)) v (tag h u root a)
      (units ++ [u]) events ∧ Lowering.Prepared (tag h u root a) left := by
  have fresh : u ∉ units := by
    intro mem
    obtain ⟨_,stored,nonempty⟩ := listed run mem
    cases Option.some.inj (stored.2.symm.trans atUnit.2)
    exact nonempty blank
  have next := advance (t := installed g u s root) atUnit (fun valid => (valid blank).elim)
  exact ⟨.source (next.history run) fresh (written atUnit (installed g u s root))
    rfl rfl rfl put.appended put.tagged,
    (marked put.remaining put.tagged).1⟩

end RustM4.SourceImage.Imported
