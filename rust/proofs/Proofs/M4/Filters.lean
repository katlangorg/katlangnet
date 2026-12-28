import Proofs.M4.Ancestry

namespace RustM4.Access

open Aeneas.Std katlang_kernel RustM2

variable {l : Levels} {i : graph.Instance} {paths : Site}

theorem maps (tree : Tree l paths) (bound : i.val < l.links.val.length) (n : exposure.Need) :
    ∃ k, exposure.levels.Levels.depth l i n.owner = .ok k ∧
      k.isSome = (distance n.owner (paths i)).isSome := by
  obtain ⟨k,run,get⟩ := depth (tree i bound) n.owner
  have eq := congrArg Option.isSome get
  exact ⟨k,run,by simpa using eq⟩

private theorem parent {level : Level} {j : graph.Instance} (tree : Tree l paths)
    (read : l.links.val[i.val]? = some level) (up : level.parent = some j) :
    j.val < l.links.val.length := by
  have chain := (tree i (List.getElem?_eq_some_iff.mp read).choose).1
  generalize paths i = xs at chain
  cases chain with
  | next a rest =>
    cases Option.some.inj (a.symm.trans read)
    rw [up] at rest
    cases rest with
    | next b _ => exact (List.getElem?_eq_some_iff.mp b).choose

theorem accepts {flow : exposure.Flow} (tree : Tree flow.levels paths)
    {f : exposure.Filter} (valid : ValidFilter flow.levels f) (n : exposure.Need) :
    exposure.settle.Flow.accepts flow f n = .ok (allowed paths flow.levels f n) := by
  cases f with
  | Trail => rfl
  | At i =>
    obtain ⟨_,run,eq⟩ := maps (i := i) tree valid n
    simp [exposure.settle.Flow.accepts,run,allowed,eq]
  | Outside i =>
    change i.val < flow.levels.links.val.length at valid
    let level := flow.levels.links.val[i.val]
    have read : flow.levels.links.val[i.val]? = some level := List.getElem?_eq_getElem valid
    have lookup : exposure.levels.Levels.parent flow.levels i = .ok level.parent := by
      simp [exposure.levels.Levels.parent,fetch,read]
    cases up : level.parent with
    | none => simp [exposure.settle.Flow.accepts,lookup,up,allowed,read]
    | some j =>
      obtain ⟨_,run,eq⟩ := maps (i := j) tree (parent tree read up) n
      simp [exposure.settle.Flow.accepts,lookup,up,allowed,read,run,eq]

end RustM4.Access
