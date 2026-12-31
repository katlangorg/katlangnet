import Proofs.M4.AbsentChains

/-! A dot stores the address of its fallback. The entry there is a read, or
one Grace over a read. Appending a document keeps this shape. Old entries
stay at their addresses. An imported entry and the operand of its Grace both
move by the length of the old table. The declaration pass adds only reads,
blocks and calls, so every dot in the result is an old or an imported one. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel Lowering Configured.Absent

namespace SourceAppendFallback

/-- The entry at this address is a read, or one Grace over a read. -/
private def Leaf (ns : List graph.Expression) (f : graph.Node) : Prop :=
  ∃ v, ns[f.val]? = some v ∧
    ((∃ key, v.term = .Read key) ∨
     ∃ j left right w key, v.term = .Grace j left right ∧
       ns[j.val]? = some w ∧ w.term = .Read key)

private theorem later {ns ms : List graph.Expression} {f : graph.Node}
    (keep : Keeps ns ms) (leaf : Leaf ns f) : Leaf ms f := by
  obtain ⟨v,read,shape⟩ := leaf
  refine ⟨v,keep _ _ read,shape.imp_right ?_⟩
  rintro ⟨j,left,right,w,key,grace,inner,bare⟩
  exact ⟨j,left,right,w,key,grace,keep _ _ inner,bare⟩

/-- The fallback and the operand of its Grace are separate entries of the
document. Follow the translated edge to each of them. -/
private theorem imported {r : lower.Region} {t : Slice U16} {d : raw.Document} {a : graph.Graph}
    (data : Rebased r t d a) {b : raw.Node} {f : graph.Node} (edge : Edge r.nodes b f)
    (leaf : ∃ v, d.tree.nodes.val[b.val]? = some v ∧
      ((∃ field, v.form = .Resolve field) ∨
       ∃ j flags w field, v.form = .Grace j flags ∧
         d.tree.nodes.val[j.val]? = some w ∧ w.form = .Resolve field)) :
    Leaf a.nodes.val f := by
  obtain ⟨v,read,shape⟩ := leaf
  obtain ⟨x,found,image,_⟩ := data.nodes _ _ read
  rw [←edge] at found
  generalize outer : x.term = z at image
  rcases shape with ⟨field,bare⟩ | ⟨j,flags,w,field,grace,inner,bare⟩
  · rw [bare] at image
    cases image
    exact ⟨x,found,.inl ⟨_,outer⟩⟩
  rw [grace] at image
  cases image with
  | grace next =>
    obtain ⟨y,below,last,_⟩ := data.nodes _ _ inner
    rw [←next] at below
    rw [bare] at last
    generalize operand : y.term = z at last
    cases last
    exact ⟨x,found,.inr ⟨_,_,_,y,_,outer,below,operand⟩⟩

/-- Before the declaration pass an entry is an old one or the image of an
entry of the document. The final table `h` contains both earlier tables, so
they agree at every old address. -/
private theorem origin {unit : graph.Unit} {t : Slice U16} {d : raw.Document}
    {g a h : graph.Graph} (data : Rebased (baseOf unit g) t d a) (sizes : Sizes g a d.tree)
    (first : Keeps g.nodes.val h.nodes.val) (last : Keeps a.nodes.val h.nodes.val)
    {e : graph.Expression} (mem : e ∈ a.nodes.val) :
    e ∈ g.nodes.val ∨
      ∃ x ∈ d.tree.nodes.val, Image (baseOf unit g) t d a.names x.form e.term := by
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  by_cases prior : i < g.nodes.val.length
  · have same := (last i e get).symm.trans (first i _ (List.getElem?_eq_getElem prior))
    cases Option.some.inj same
    exact .inl (List.getElem_mem prior)
  have bound := (List.getElem?_eq_some_iff.mp get).choose
  rw [sizes.nodes] at bound
  have inside : i - g.nodes.val.length < d.tree.nodes.val.length := by omega
  obtain ⟨_,found,image,_⟩ := data.nodes _ _ (List.getElem?_eq_getElem inside)
  change a.nodes.val[g.nodes.val.length + _]? = _ at found
  rw [Nat.add_sub_of_le (Nat.le_of_not_gt prior)] at found
  cases Option.some.inj (get.symm.trans found)
  exact .inr ⟨_,List.getElem_mem inside,image⟩

end SourceAppendFallback

open SourceAppendFallback

/-- Every stored fallback keeps its shape through the real append, provided
that the document has the same shape in its own table. The premises do not
say where the document came from or whether any of its work is deferred. -/
theorem source_append_fallback {unit : graph.Unit} {t : Slice U16} {d : raw.Document}
    {g h : graph.Graph}
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (old : ∀ e ∈ g.nodes.val, ∀ n k s a f, e.term = .Dot n k s a f →
      ∃ v, g.nodes.val[f.val]? = some v ∧
        ((∃ nameId, v.term = .Read nameId) ∨
         ∃ j left right w nameId, v.term = .Grace j left right ∧
           g.nodes.val[j.val]? = some w ∧ w.term = .Read nameId))
    (written : ∀ e ∈ d.tree.nodes.val, ∀ n k a f, e.form = .Dot n k a f →
      ∃ v, d.tree.nodes.val[f.val]? = some v ∧
        ((∃ field, v.form = .Resolve field) ∨
         ∃ j flags w field, v.form = .Grace j flags ∧
           d.tree.nodes.val[j.val]? = some w ∧ w.form = .Resolve field))
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    ∀ e ∈ h.nodes.val, ∀ n k s a f, e.term = .Dot n k s a f →
      ∃ v, h.nodes.val[f.val]? = some v ∧
        ((∃ nameId, v.term = .Read nameId) ∨
         ∃ j left right w nameId, v.term = .Grace j left right ∧
           h.nodes.val[j.val]? = some w ∧ w.term = .Read nameId) := by
  obtain ⟨keep,_⟩ := appended_arrays index fit.tables call
  obtain ⟨a,_,data,_,_,_,_,_,_,_,_,_,sizes,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨_,pass,done⟩ := returned call
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have rest : RustM2.Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have adds := (Growth.owners rest (by simp [enumerated]) pass).adds
  intro e mem n k s args f dot
  rcases adds.terms e mem with saved | extra
  · rcases origin data sizes keep adds.preserved saved with prior | ⟨x,hit,image⟩
    · exact later keep (old e prior n k s args f dot)
    rw [dot] at image
    generalize form : x.form = z at image
    cases image with
    | dot _ _ _ edge =>
      exact later adds.preserved (imported data edge (written x hit _ _ _ _ form))
  rw [dot] at extra
  cases extra

end RustM4.Clauses
