import Proofs.M4.SourceBatchStart
import Proofs.M4.SourceDistinctImage
import Proofs.M4.SourceWrittenScope

/-! A balanced table need only describe the original parse.
Rebasing and every private helper introduced by a declaration are
accounted for before the module-discovery traversal starts. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel Lowering SourceImage SourceImage.Discovery

variable {g a h : graph.Graph} {unit : graph.Unit} {t : Slice U16} {d : raw.Document}
  {cap : Usize} {profile : reader.Profile} {jobs : Nat → List Record}

theorem expand_one (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h))
    (linked : CoreView.Linked (baseOf unit g) t d h)
    (batches : Batches (baseOf unit g) d.tree a h g.bodies.val.length d.tree.bodies.val jobs)
    {entry : Record} (src : Original d.tree entry) :
    ∃ ys, Image (baseOf unit g) h [entry] ys (moreAt jobs entry.head) := by
  have valid := ParserRoom.Extent.indices read
  cases src with
  | @row i e get =>
    obtain ⟨_,stored,_⟩ := linked.tables.nodes _ _ get
    obtain ⟨j,_,pos⟩ := node_at (baseOf unit g) i
      (((List.getElem?_eq_some_iff.mp stored).choose).le.trans h.nodes.property)
    obtain ⟨y,hit⟩ := row_image get linked.tables pos (valid.terms _ (List.mem_of_getElem? get))
    exact ⟨[y],hit⟩
  | @scope i s get =>
    obtain ⟨_,all⟩ := linked.shells
    obtain ⟨x,seen,fields⟩ := all _ _ get
    obtain ⟨j,_,pos⟩ := body_at (baseOf unit g) i
      (((List.getElem?_eq_some_iff.mp seen).choose).le.trans h.bodies.property)
    rw [←pos] at seen
    obtain ⟨z,hit,kind⟩ := source_scope_kind index fit call i s get j pos
    cases Option.some.inj (seen.symm.trans hit)
    obtain ⟨lo,hi⟩ := valid.rows _ (List.mem_of_getElem? get)
    exact ⟨_,scope_image seen pos kind linked.tables fields.1.2.1 fields.1.2.2 lo hi
      (batches.member i.val s get j pos _ seen)⟩

theorem Occurrences.single {b : raw.Body} {root : graph.Instance}
    (seen : Occurrences d.tree b) (read : parser.parse t cap profile = .ok d)
    (eq : d.root = some b)
    (index : Words.Indexed g.names) (count : Counted g)
    (fit : Budget unit g t d) (empty : Ownership.containsRows g 0#usize [])
    (call : lower.append unit t d g = .ok (baseOf unit g,h))
    (hit : lower.root (baseOf unit g) d = .ok (some root)) :
    Single h root := by
  obtain ⟨out,done,_,_,linked,_⟩ := Lowering.append index count fit
  have sameOut := (Prod.mk.inj (Result.ok_injective (done.symm.trans call))).2
  subst out
  obtain ⟨a,jobs,bodies,nodes,batches⟩ := declaration_batches read index count fit empty call
  obtain ⟨_,atRoot,_,each⟩ := Lowering.root d (r := baseOf unit g) (by
    intro i rooted
    have := ((ParserRoom.Shells.links read).2 i rooted).1
    have := fit.slots.addresses
    unfold Room
    omega)
  rw [hit] at atRoot
  cases Result.ok_injective atRoot
  obtain ⟨_,same,edge⟩ := each _ eq
  cases Option.some.inj same
  obtain ⟨rs,original,balance,once⟩ := seen
  obtain ⟨rows,image⟩ := images (rs := rs) (jobs := jobs) fun entry pos =>
    expand_one read index fit call linked batches (original entry pos)
  obtain ⟨distinct,after⟩ := distinct_more batches.extra batches.apart once
  exact image.single edge balance once distinct
    (separate_more (r := baseOf unit g) bodies nodes original after)

theorem Documents.single (data : Documents) : OneDocument := by
  intro t cap profile d read clean unit g h index count fit empty call root hit _
  obtain ⟨b,eq⟩ := Option.isSome_iff_exists.mp (ParserRoom.clean_root read clean)
  exact Occurrences.single (data _ _ _ _ read clean b eq) read eq index count fit empty call hit

theorem supplied_of_occurrences (data : Documents) (live : LiveDeclarations) :
    Supplied := supplied_at_declarations data.single live

end RustM4.SourceAdmission.SourceBranches.Expansion
