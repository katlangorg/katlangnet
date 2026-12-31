import Proofs.M4.SourceRunsRefused

/-! Runs that select the pending clause, for every capacity. -/

open Aeneas Aeneas.Std Result

copy_text module_t := "public k = 5"
copy_text module_f := "public Other = 5"

namespace RustM4.SourceRuns

open katlang_kernel

/-- The module supplies the name: the first program waits, the selected clause is admitted. -/
noncomputable def settledRun (l m : List Nat) (c : Nat) : Prop :=
  chosen (loading l c (table' KernelRuns.text.address m)) KernelRuns.Look.waits
    (table' KernelRuns.text.address m) (KernelRuns.Look.settled (Vect.of KernelRuns.text.address)) =
      some ((least c 1000,least c 1000),(least c 1000,least c 1000))

/-- The first program waits, and the selected clause misses the name. -/
noncomputable def unsettledRun (l m : List Nat) (n : Nat) (dot : Bool) (c : Nat) : Prop :=
  chosen (loading l c (table' KernelRuns.text.address m)) KernelRuns.Look.waits
    (table' KernelRuns.text.address m) (KernelRuns.Look.unsettled n (Nat.add n 3)
      (Vect.of KernelRuns.text.address) (Vect.of KernelRuns.text.name_foo) dot) =
      some ((least c 1000,least c 1000),(least c 1000,least c 1000))

/-- The first program waits, and the selected clause has a conflict. -/
noncomputable def clashedRun (l m : List Nat) (n : Nat) (c : Nat) : Prop :=
  chosen (loading l c (table' KernelRuns.text.address m)) KernelRuns.Look.waits
    (table' KernelRuns.text.address m) (KernelRuns.Look.clashed n (Nat.add n 3)
      (Vect.of KernelRuns.text.address) (Vect.of KernelRuns.text.name_foo)) =
      some ((least c 1000,least c 1000),(least c 1000,least c 1000))

/-- The first program waits, and the selected clause has a useless marker. -/
noncomputable def markedRun (l m : List Nat) (n : Nat) (enclosing : Bool) (c : Nat) : Prop :=
  chosen (loading l c (table' KernelRuns.text.address m)) KernelRuns.Look.waits
    (table' KernelRuns.text.address m) (KernelRuns.Look.markedAfter n (Nat.add n 4)
      (Vect.of KernelRuns.text.address) (Vect.of KernelRuns.text.name_foo) enclosing) =
      some ((least c 1000,least c 1000),(least c 1000,least c 1000))

/-- The first program has a fixed conflict. -/
noncomputable def clashRun (l m : List Nat) (n : Nat) (c : Nat) : Prop :=
  seen (loading l c (table' KernelRuns.text.address m)) (KernelRuns.Look.clashes n (Nat.add n 3)
    (Vect.of KernelRuns.text.name_foo)) = some (least c 1000,least c 1000)

/-- The first program has a useless marker. -/
noncomputable def markRun (l m : List Nat) (n : Nat) (c : Nat) : Prop :=
  seen (loading l c (table' KernelRuns.text.address m)) (KernelRuns.Look.marks n (Nat.add n 4)
    (Vect.of KernelRuns.text.name_foo)) = some (least c 1000,least c 1000)

end RustM4.SourceRuns
