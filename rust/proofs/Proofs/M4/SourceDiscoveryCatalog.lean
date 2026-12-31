import Proofs.M4.SourcePoolBodies
import Proofs.M4.SourceCopyHeaders

/-! Turn the paid occurrences into a catalog for the copier.
Every body reads the rows saved before resolution. The property
and arm counts come from that same stored body. -/

namespace RustM4.Clauses.CopyWalk.Pool

open Aeneas.Std katlang_kernel SourceImage.Discovery

variable {g : graph.Graph} {text : Slice materialization.Original}
  {rs : List Record} {xs : List Job}

def properties (g : graph.Graph) (i : graph.Instance) :=
  (g.bodies.val[i.val]?.map (·.properties.val.length)).getD 0

def arms (g : graph.Graph) (i : graph.Instance) :=
  (g.bodies.val[i.val]?.map (·.arms.val.length)).getD 0

def catalog (bal : Balance rs xs) (source : ∀ r ∈ rs, Written g r)
    (readable : Configured.Absent.Readable g) (shapes : ∀ b ∈ g.bodies.val, SplitBody g b)
    (valid : ReadFallbacks g) (saved : Headers g text) : Catalog g text where
  domain := domain rs
  expressions := expressions g rs
  roots := roots g
  children := down g
  properties := properties g
  arms := arms g
  supply := paid_supply bal source valid
  nodes := covered_nodes bal source valid
  bodies := by
    intro i mem
    obtain ⟨a,read,hit⟩ := recorded source mem
    have old := List.mem_of_getElem? read
    have left := List.getElem?_eq_getElem (readable.opens a old)
    have right := List.getElem?_eq_getElem (readable.outputs a old)
    have shape := shapes a old
    refine ⟨a,header a,_,_,read,saved i a read,left,right,?_,nested bal hit shape,
      saved_rows read shape left right,by simp [properties,read],by simp [arms,read]⟩
    exact fun m atM => ⟨_,List.getElem?_eq_getElem (readable.properties a old m atM)⟩

theorem starting_body (bal : Balance rs xs)
    {i : graph.Instance} (hit : .body i ∈ xs) : i ∈ domain rs :=
  contains_body (bal.symm.subset (List.mem_append_left _ hit))

theorem copied_body (bal : Balance rs xs) (source : ∀ r ∈ rs, Written g r)
    (readable : Configured.Absent.Readable g) (shapes : ∀ b ∈ g.bodies.val, SplitBody g b)
    (valid : ReadFallbacks g) (saved : Headers g text) {i : graph.Instance}
    (hit : .body i ∈ xs) :
    ∃ b : Budget g text, i ∈ b.domain ∧ reserve b.cost b.domain ≤
      (2 * (expressions g rs).length : Nat) + 5 * (domain rs).length +
        2 * ((domain rs).map (properties g)).sum + ((domain rs).map (arms g)).sum := by
  obtain ⟨b,eq,room⟩ := (catalog bal source readable shapes valid saved).budget
  exact ⟨b,by rw [eq]; exact starting_body bal hit,room⟩

end RustM4.Clauses.CopyWalk.Pool
