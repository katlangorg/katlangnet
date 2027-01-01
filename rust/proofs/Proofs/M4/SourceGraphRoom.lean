import Proofs.M4.SourceCopyFunding
import Proofs.M4.SourceNarrowRates
import Proofs.M4.SourceGraphGuard

/-! Address arithmetic for the source checks. Each inequality concerns a table
length, including the next free slot. It makes no claim about available RAM.
The member table has its own test. It is absent from the host cell count. -/

namespace RustM4.Configured.SourceGraphRoom

open Aeneas.Std katlang_kernel
open Host.Storage (cells)
open Clauses.CopyWalk SourceImage.Imported

variable {g h : graph.Graph} {p : budget.Policy}

/-- A successful guard bounds the cell sum, including unused lists, and
the members separately. This calculation is the same on both platforms. -/
theorem sizes (fits : Fits g p) :
    cells g ≤ 268435456 ∧ g.members.val.length ≤ 268435456 ∧
    g.rows.val.length ≤ 134217728 ∧ g.patterns.val.length ≤ 134217728 := by
  unfold Fits quarter cells at fits
  unfold cells
  omega

/-- Count the written forest once. Its members belong to their owners,
and each arm has its own branch body. Imported module edges add no arms. -/
structure Forest {text : Slice materialization.Original} (c : Catalog g text) : Prop where
  nodes : c.expressions.length ≤ g.nodes.val.length
  bodies : c.domain.length ≤ g.bodies.val.length
  members : (c.domain.map c.properties).sum ≤ g.members.val.length
  arms : (c.domain.map c.arms).sum ≤ g.bodies.val.length

theorem copy_room {text : Slice materialization.Original} {c : Catalog g text}
    (fits : Fits g p) (forest : Forest c) (chains : g.links.val.length ≤ g.nodes.val.length) :
    Room g c.space := by
  obtain ⟨total,mem,_,_⟩ := sizes fits
  obtain ⟨one,two,three,four⟩ := forest
  have platform := RustM3.Driver.platform
  unfold cells at total
  have cost : c.space ≤ 2147483648 := by unfold Catalog.space; omega
  constructor <;> omega

/-- Amounts consumed in all earlier loads, including failed attempts.
Only cached splice costs can be refunded. That credit never buys a
second copy of an earlier parsed document. -/
def price (units requests : Nat) : Nat := 380 * units + 296 * requests

theorem load_reserve {used extra sent more headers payload : Nat}
    (lengths : used + extra ≤ 8388608) (count : sent + more ≤ 256)
    (caller : (16 * headers + 2 * payload : Nat) ≤ Usize.max) :
    price extra more + 1 ≤ 3187746817 ∧
    headers + 512 + price used sent + (price extra more + 1) ≤ Usize.max ∧
    (4 * 268435456 + (price extra more + 1) : Nat) ≤ Usize.max := by
  have platform := RustM3.Driver.platform
  unfold price
  omega

/-- Each prefix of the copy, from the empty prefix to the last close.
A copied expression can allocate one bundle or one comparison list.
Body entry reserves a slot without issuing a new written identity. -/
structure CopyPrefix (before after : graph.Graph) : Prop where
  nodes : after.nodes.val.length ≤ 2 * before.nodes.val.length
  bodies : after.bodies.val.length ≤ 2 * before.bodies.val.length
  rows : after.rows.val.length ≤ before.rows.val.length + before.nodes.val.length +
    2 * before.bodies.val.length
  patterns : after.patterns = before.patterns
  links : after.links.val.length ≤ before.links.val.length + before.nodes.val.length
  members : after.members.val.length ≤ 2 * before.members.val.length
  identities : after.next_identity = before.next_identity
  names : after.names = before.names

/-- Reserve the entire remaining loader allowance even at an intermediate copy.
Includes the slot used by a fetch error and the separate comparison offset. -/
theorem copy_load_room (fits : Fits g p) (part : CopyPrefix g h)
    (chains : g.links.val.length ≤ g.nodes.val.length)
    (issued : g.next_identity.val ≤ 2 * g.bodies.val.length)
    {used extra sent more headers payload : Nat}
    (words : g.names.words.val.length ≤ headers + 512 + price used sent)
    (lengths : used + extra ≤ 8388608) (count : sent + more ≤ 256)
    (caller : (16 * headers + 2 * payload : Nat) ≤ Usize.max)
    (indexed : Words.Indexed h.names) (counted : Lowering.Counted h) :
    Capacity h (price extra more + 1) := by
  obtain ⟨_,keys,room⟩ := load_reserve lengths count caller
  obtain ⟨total,mem,_,_⟩ := sizes fits
  obtain ⟨n,b,r,t,l,m,i,w⟩ := part
  unfold cells at total
  refine ⟨⟨indexed,counted,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [w]; omega
  · omega
  · omega
  · rw [t]; omega
  · omega
  · omega
  · rw [i]; omega
  · omega

/-- Spend one request on failure even when no document was appended. -/
theorem failed_request {amount : Nat} {names : graph.Names} {id word}
    (cap : Capacity g (amount + 296)) (ins : Words.Inserted g.names names id word) :
    Capacity {g with names} amount :=
  cap.interned (by omega) ins

/-- A prefix can mix successful imports, failed fetches and abandoned
parses. A fetch error uses one name and the whole request remains spent.
Rolling back a cache hit changes neither the parser nor the request count. -/
theorem loader_prefix {entries added units requests errors : Nat}
    (before : entries ≤ 4 * 268435456)
    (charged : added ≤ price units requests + errors)
    (volume : units ≤ 8388608) (count : requests + errors ≤ 256) :
    entries + added + 1 ≤ Usize.max := by
  have platform := RustM3.Driver.platform
  unfold price at charged
  omega

/-- Detect may create a spread and a call with one bundle for a lowered
dot. In both passes a publication uses at most two new row containers.
The meter pays only for the new records inside successful occurrences. -/
theorem publications {initial occurrences detects rewrites paid growth : Nat}
    (small : initial ≤ 268435456) (visits : occurrences ≤ 33554432)
    (d : detects ≤ 33554432) (r : rewrites ≤ 33554432)
    (cost : paid ≤ 16777216)
    (adds : growth ≤ (3 * occurrences : Nat) + 2 * detects + 2 * rewrites + paid) :
    initial + growth ≤ 692060160 := by omega

theorem source_work {ticks : Nat} (cap : ticks ≤ Usize.max / 16) :
    16 * ticks ≤ Usize.max ∧ (4 * ticks : Nat) + 8 * 33554432 + 256 ≤ Usize.max := by
  have platform := RustM3.Driver.platform
  omega

/-- A binding contributes up to two expressions. A group contributes one
container on entry and at most one expression at close. An unfinished group
has so far contributed only the container. Thus the sum used by records
is exact even before the charge, including a failed construction. -/
theorem records_exact {extent binds groups rows nodes first second third : Nat}
    (paid : extent ≤ 692060160)
    (forward : first ≤ 402653184) (head : second ≤ 402653184) (tail : third ≤ 402653184)
    (walks : binds + groups ≤ first + second + third)
    (built : nodes ≤ 2 * binds + groups + 8) (lists : rows ≤ groups + 8) :
    min Usize.max (extent + nodes + rows) - min Usize.max extent = nodes + rows ∧
      extent + nodes + rows ≤ 3107979280 := by
  have platform := RustM3.Driver.platform
  omega

/-- Count the allocation of each complete or partial builder walk separately.
Each expanded pattern adds at most two nodes and one new row container.
The two subranges used for suffix sharing can even be counted as whole lists.
The bound includes the final unpaid occurrence, two rows for each publication,
and the extra admission node. The saved text used by renewal precedes all
these additions. Its copy cannot reach a generated expression. -/
theorem renewal_room {baseNodes baseBodies baseMembers priorExtent priorMembers
    first second third published copiedNodes copiedBodies copiedMembers roots : Nat}
    (guard : baseNodes + baseBodies ≤ 268435456) (separate : baseMembers ≤ 268435456)
    (paid : priorExtent + 2 * published ≤ 692060160) (unchanged : priorMembers = baseMembers)
    (forward : first ≤ 402653184) (head : second ≤ 402653184) (tail : third ≤ 402653184)
    (expressions : copiedNodes ≤ baseNodes) (bodies : copiedBodies ≤ baseBodies)
    (members : copiedMembers ≤ baseMembers) (requests : roots ≤ 256) :
    priorExtent + 2 * (first + second + third) + 8 + 1 + copiedNodes ≤ Usize.max ∧
    priorExtent + (first + second + third) + 8 + copiedNodes +
      2 * (published + copiedBodies) ≤ Usize.max ∧
    baseBodies + copiedBodies + roots ≤ Usize.max ∧ priorMembers + copiedMembers ≤ Usize.max ∧
    (2 * copiedNodes : Nat) + 6 * copiedBodies + 2 * copiedMembers + roots ≤ Usize.max ∧
    2 * baseBodies ≤ Usize.max := by
  have platform := RustM3.Driver.platform
  omega

end RustM4.Configured.SourceGraphRoom
