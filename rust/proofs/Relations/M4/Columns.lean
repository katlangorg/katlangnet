import Generated.KatlangKernel

/-! The table visible throughout one synchronous round. Rows in other
components must survive installation of the current component. -/

namespace RustM4.Rounds

open Aeneas.Std katlang_kernel

abbrev Table := signature.rounds.Reading

def cell (r : Table) (k : signature.Key) : Option signature.Answer :=
  (r.cells.val[k.val]?).join

def valid (r : Table) (ks : List signature.Key) : Prop :=
  ∀ k ∈ ks, k.val < r.cells.val.length

structure Updates (r u : Table) (ks : List signature.Key)
    (values : List (Option signature.Answer)) : Prop where
  size : u.cells.val.length = r.cells.val.length
  rest : ∀ k ∉ ks, cell u k = cell r k
  written : ks.map (cell u) = values
  classes : u.classes = r.classes
  waiting : u.waiting = r.waiting
  unresolved : u.unassigned = r.unassigned
  rounds : u.rounds = r.rounds
  count : u.classifications = r.classifications

end RustM4.Rounds
