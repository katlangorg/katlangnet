import Relations.M4.ComponentFacts

namespace RustM4.Support

open Aeneas.Std katlang_kernel

abbrev Block := alloc.vec.Vec Key
abbrev Blocks := List Block

/-- Only direct reads into an active dependency from a different
component must already have been scheduled. Prior-region imports are
allowed when their waiting bits are clear. A guard may be unassigned
only if it occurs in this region's classification. -/
structure Earlier (sys : signature.System) (d : Domain) (base : Reading) (atKey : Home)
    (i : Nat) (prior keys : List Key) : Prop where
  localRows : localKeys sys keys
  inside : ∀ k ∈ keys, k ∈ d.keys.val
  separate : ∀ k ∈ prior, k ∉ keys
  guards : ∀ k ∈ keys, ∀ e, sys.equations.val[k.val]? = some e → ∀ r ∈ e.reads.val,
    ∀ x, r.guard = some x → x ∈ d.links.val ∨ base.unassigned.val[x.val]? ≠ some true
  edges : ∀ k ∈ keys, ∀ e, sys.equations.val[k.val]? = some e → ∀ r ∈ e.reads.val,
    enabled base.classes.val r = true → ∀ x, r.target = .Equation x →
    (atKey x).map UScalar.val = some i ∨ x ∈ prior ∨
      (x ∉ d.keys.val ∧ base.waiting.val[x.val]? ≠ some true)

inductive Schedule (sys : signature.System) (d : Domain) (base : Reading) (atKey : Home) :
    Nat → List Key → Blocks → Prop
  | done {prior i} (cover : ∀ k ∈ d.keys.val, k ∈ prior) :
      Schedule sys d base atKey i prior []
  | next {prior i} {x : Block} {xs : Blocks}
      (bound : Earlier sys d base atKey i prior x.val)
      (rest : Schedule sys d base atKey (i+1) (prior ++ x.val) xs) :
      Schedule sys d base atKey i prior (x::xs)

structure Sized (d : Domain) (s : Reading) : Prop where
  valid : Rounds.valid s d.keys.val
  slots : ∀ k ∈ d.keys.val, k.val < s.waiting.val.length

structure Sweep (h : Table) (d : Domain) (decode : Decode) (a : Assignment)
    (base s : Reading) (prior : List Key) : Prop where
  size : Sized d s
  inside : ∀ k ∈ prior, k ∈ d.keys.val
  active : s.classes = base.classes
  guard : s.unassigned = base.unassigned
  other : ∀ k : Key, k ∉ prior → s.waiting.val[k.val]? = base.waiting.val[k.val]? ∧
    Rounds.cell s k = Rounds.cell base k
  agrees : Resolved h decode a s prior
  done : Complete a.values.val → Present s prior

/-- Frame and meaning of one active component. Equality of answers is
not required for other keys sharing a pattern or a declaration. Each
key has its own cell. -/
structure Evaluated (h : Table) (decode : Decode) (a : Assignment)
    (s t : Reading) (ks : List Key) : Prop where
  size : t.cells.val.length = s.cells.val.length
  active : t.classes = s.classes
  guard : t.unassigned = s.unassigned
  waiting : t.waiting = s.waiting
  other : ∀ k : Key, k ∉ ks → Rounds.cell t k = Rounds.cell s k
  agrees : Resolved h decode a t ks

end RustM4.Support
