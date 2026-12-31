import Proofs.M4.SourceIncomingJobs

/-! A raw block contributes a body job only through the expression
that stores its address. No bundle row or comparison link can do so.
Distinguish these uses from the assignments in a declaring scope. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.Incoming

open Aeneas.Std katlang_kernel ParserRoom SourceImage.Discovery

variable {d : raw.Document} {t : raw.Tree} {rs : List Record}
  {a : Record} {b : raw.Body} {k : Nat}

def BlockAt (t : raw.Tree) (n : raw.Node) (i : raw.Body) :=
  ∃ e, t.nodes.val[n.val]? = some e ∧ e.form = .Block i

def SingleBlocks (d : raw.Document) (b : raw.Body) :=
  ∀ n i, Pursued d (.row n) → BlockAt d.tree n i →
    i ≠ b ∧ ∀ m, Pursued d (.row m) → BlockAt d.tree m i → m = n

private theorem dropped {α : Type} (xs : List α) (f : α → raw.Node) :
    (xs.map fun x => Job.row (f x)).filterMap body = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem occurrences_row (t : raw.Tree) (f : raw.Form) :
    (SourceFormJobs.uses t f).filterMap body = Blocks.block f := by
  have noBody (i : raw.Bundle) : (SourceFormJobs.rows t i).filterMap body = [] :=
    dropped _ id
  cases f with
  | Capture i | List i => exact noBody i
  | Call _ i | Select _ i => exact noBody i
  | Dot _ _ xs _ => cases xs with
    | none => rfl
    | some i => exact noBody i
  | Comparison _ _ => exact dropped _ (fun l : raw.Link => l.operand)
  | _ => rfl

private theorem block_address (source : Original t a) (hit : k ∈ blocks a) :
    ∃ n, ∃ i : raw.Body, a.head = .row n ∧ k = i.val ∧ BlockAt t n i := by
  cases source with
  | scope => cases hit
  | @row n e read =>
    change k ∈ (SourceFormJobs.uses t e.form).filterMap body at hit
    rw [occurrences_row] at hit
    cases how : e.form <;> rw [how] at hit <;> try contradiction
    exact ⟨n,_,rfl,List.mem_singleton.mp hit,e,read,how⟩

private theorem one (source : Original t a) : (blocks a).Nodup := by
  cases source with
  | scope => exact .nil
  | @row n e _ =>
    change ((SourceFormJobs.uses t e.form).filterMap body).Nodup
    rw [occurrences_row]
    cases e.form <;> simp [Blocks.block]

theorem outside_cells {src cap profile} (read : parser.parse src cap profile = .ok d)
    (root : d.root = some b) (original : ∀ a ∈ rs, Original d.tree a) :
    List.Disjoint (b.val :: rs.flatMap blocks) (Shells.cells d.tree) := by
  obtain ⟨links,start⟩ := Shells.links read
  intro k hit
  rcases List.mem_cons.mp hit with rfl | rest
  · exact (start _ root).2
  obtain ⟨a,mem,here⟩ := List.mem_flatMap.mp rest
  obtain ⟨_,i,_,rfl,e,get,form⟩ := block_address (original a mem) here
  exact (links.blocks e (List.mem_of_getElem? get) i form).2

theorem SingleBlocks.distinct (single : SingleBlocks d b)
    (live : ∀ a ∈ rs, Pursued d a.head)
    (original : ∀ a ∈ rs, Original d.tree a) (once : (rs.map Record.head).Nodup) :
    (b.val :: rs.flatMap blocks).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · intro hit
    obtain ⟨a,mem,here⟩ := List.mem_flatMap.mp hit
    obtain ⟨n,i,row,eq,get⟩ := block_address (original a mem) here
    exact (single n i (row ▸ live a mem) get).1 (UScalar.eq_of_val_eq eq.symm)
  induction rs with
  | nil => exact .nil
  | cons a rs ih =>
    obtain ⟨fresh,more⟩ := List.nodup_cons.mp once
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp original
    obtain ⟨used,later⟩ := List.forall_mem_cons.mp live
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨one head,ih later tail more,?_⟩
    intro k hit j also eq
    obtain ⟨c,mem,here⟩ := List.mem_flatMap.mp also
    obtain ⟨n,i,atA,rfl,first⟩ := block_address head hit
    obtain ⟨m,l,atC,rfl,last⟩ := block_address (tail c mem) here
    cases UScalar.eq_of_val_eq eq
    have eq := (single n i (atA ▸ used) first).2 m (atC ▸ later c mem) last
    exact fresh (List.mem_map.mpr ⟨c,mem,by rw [atC,atA,eq]⟩)

end RustM4.SourceAdmission.SourceBranches.Expansion.Incoming
