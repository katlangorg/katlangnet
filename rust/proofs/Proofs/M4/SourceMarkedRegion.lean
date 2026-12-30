import Proofs.M4.DiscoverResponse

/-! A module tag or a pending flag changes one body in the extracted
graph. The pinned Aeneas vector model exposes the update as a list
write at the same address. Discovery still follows all written arms. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage.Discovery

namespace SourceMarkedRegion

open Host.Storage

variable {g h : graph.Graph} {root id : graph.Instance} {unit : Option graph.Unit}
  {bs : alloc.vec.Vec graph.Algorithm}

private theorem children_eq (g : graph.Graph) (bs : alloc.vec.Vec graph.Algorithm) :
    Ownership.children {g with bodies := bs} = Ownership.children g := by
  funext t
  cases t
  case Dot _ _ _ args _ => cases args <;> rfl
  all_goals rfl

private theorem termAddress (bs : alloc.vec.Vec graph.Algorithm) {count : Nat} {t : graph.Term}
    (valid : TermAddress g count t) : TermAddress {g with bodies := bs} count t := by
  cases valid with
  | ordinary ok =>
    apply TermAddress.ordinary
    cases t <;> exact ok
  | grace ok => exact .grace ok
  | hole => exact .hole

private theorem inRange {p : preflight.Part} (size : bs.val.length = g.bodies.val.length)
    (ok : InRange g p) : InRange {g with bodies := bs} p := by
  cases p <;> simp only [InRange,size] at ok ⊢ <;> exact ok

private theorem access (edges : Ownership.Edges g) (safe : Configured.Absent.Readable g)
    (mark : SourceImage.Marked g h id unit) :
    Ownership.Edges h ∧ Configured.Absent.Readable h := by
  obtain ⟨a,bodies,read,rfl,write⟩ := mark
  have size : bodies.val.length = g.bodies.val.length := by rw [write,List.length_set]
  have prior : ∀ b ∈ bodies.val, ∃ x ∈ g.bodies.val, ∃ u pending,
      b = {x with module := u, pending := pending} := by
    intro b mem
    rw [write] at mem
    rcases List.mem_or_eq_of_mem_set mem with old | rfl
    · exact ⟨b,old,b.module,b.pending,rfl⟩
    refine ⟨a,List.mem_of_getElem? read,?_⟩
    cases unit <;> exact ⟨_,_,rfl⟩
  have links : Ownership.Edges {g with bodies} := by
    refine ⟨edges.groups,?_,?_,?_,le_rfl,?_,?_,?_,edges.rows,edges.chains,?_⟩
    · intro b mem
      obtain ⟨x,old,_,_,rfl⟩ := prior b mem
      exact edges.properties x old
    · intro l mem
      change l.view.val < bodies.val.length
      rw [size]
      exact edges.levels l mem
    · refine ⟨?_,?_,edges.room.parents,edges.room.links⟩
      · simpa only [cells,size] using edges.room.slots
      intro b mem
      obtain ⟨x,old,_,_,rfl⟩ := prior b mem
      exact edges.room.arms x old
    · intro b mem
      obtain ⟨x,old,_,_,rfl⟩ := prior b mem
      change Host.Bounds.Body g bodies.val.length x
      rw [size]
      exact edges.entries x old
    · intro m mem
      change m.body.val < bodies.val.length
      rw [size]
      exact edges.members m mem
    · intro e mem
      rcases edges.termsAt e mem with term | bareRead
      · left
        change TermAddress {g with bodies} bodies.val.length e.term
        rw [size]
        exact termAddress bodies term
      exact .inr bareRead
    · intro ps mem p hit
      exact inRange size (edges.patternsAt ps mem p hit)
  refine ⟨links,fun b mem => (links.entries b mem).1,
    fun b mem => (links.entries b mem).2.1,links.properties,?_,safe.callees⟩
  intro e mem
  rw [children_eq]
  exact safe.terms e mem

private theorem addresses_eq (size : bs.val.length = g.bodies.val.length) :
    Host.Storage.addresses bs = Host.Storage.addresses g.bodies := by
  apply List.ext_getElem
  · simp only [Host.Storage.addresses,List.length_ofFn,size]
  intro i left right
  apply UScalar.eq_of_val_eq
  simp [Host.Storage.addresses]

/-- Equality in address order preserves the very same sublists used
by Single, even when some records are disconnected from this root. -/
private theorem table_eq (mark : SourceImage.Marked g h id unit) : table h = table g := by
  obtain ⟨a,bodies,read,rfl,write⟩ := mark
  have size : bodies.val.length = g.bodies.val.length := by rw [write,List.length_set]
  have body : atBody {g with bodies} = atBody g := by
    funext j
    simp only [atBody,write]
    by_cases same : id.val = j.val
    · have low := (List.getElem?_eq_some_iff.mp read).choose
      rw [← same,List.getElem?_set_self low,read]
      cases unit <;> rfl
    rw [List.getElem?_set_ne same]
    rfl
  have node : atNode {g with bodies} = atNode g := by
    funext n
    simp only [atNode,children_eq]
  simp only [table,addresses_eq size,body,node]

private theorem earlier {j : Job} (same : table h = table g) (visit : Needed h root j) :
    Needed g root j := by
  induction visit with
  | start => exact .start
  | next item _ child ih =>
    have hit := listed item
    rw [same] at hit
    exact .next (written hit) ih child

end SourceMarkedRegion

open SourceMarkedRegion

/-- Marking any stored body preserves the discovery region of the
original scan root relative to the same allocation boundary. -/
theorem source_marked_region {base g h : graph.Graph} {root id : graph.Instance}
    {unit : Option graph.Unit} (inside : Region base g root)
    (mark : SourceImage.Marked g h id unit) : Region base h root := by
  obtain ⟨edges,safe⟩ := access inside.edges inside.readable mark
  have same := table_eq mark
  refine ⟨edges,safe,?_,fun j hit => inside.fresh j (earlier same hit)⟩
  intro rs part live
  rw [same] at part
  exact inside.single rs part fun r mem => earlier same (live r mem)

end RustM4.SourceAdmission
