import Relations.M4.Halted
import Relations.M4.Scan

/-! A guard is classified only when both the read mentioning it and
the guarded equation belong to the domain. Order follows the domain's
keys, not the order of the guarding references. -/

namespace RustM4.Support

open Aeneas.Std katlang_kernel

def guards (rs : List signature.Read) : List Key := rs.filterMap signature.Read.guard

def watching (sys : signature.System) (ks : List Key) : List Key :=
  ks.flatMap fun k => (sys.equations.val[k.val]?).toList.flatMap fun e => guards e.reads.val

def localLinks (sys : signature.System) (ks : List Key) :=
  ks.filter fun k => (watching sys ks).contains k

def Positioned (pos : scope.Index Usize) (ks : List Key) : Prop :=
  ∀ k j : Key, Ownership.Entry pos k 0#usize j ↔ ks[j.val]? = some k

structure Formed (sys : signature.System) (ks : List Key) (d : Domain) : Prop where
  keys : d.keys.val = ks
  links : d.links.val = localLinks sys ks
  positions : Positioned d.positions ks

end RustM4.Support
