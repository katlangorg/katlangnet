import Proofs.M4.AbsentLowered

/-! Only the tables read by the visitor are needed here. A Call
also inspects the expression at its callee. Two initial positions
in a dot account for its receiver and stored fallback. -/

namespace RustM4.Configured.Absent

open Aeneas.Std katlang_kernel RustM2 modules

variable {g : graph.Graph} {s u : Walk} {xs ys : List Visit} {x : Visit}
  {i : Usize} {n : graph.Node} {b : graph.Instance} {o : Option graph.Node}

open Lowering

def Indexed (a : raw.Tree) : raw.Form → Prop
  | .Capture i | .List i | .Select _ i | .Dot _ _ (some i) _ => i.val < a.bundles.val.length
  | .Call n i => n.val < a.nodes.val.length ∧ i.val < a.bundles.val.length
  | .Comparison _ i => i.val < a.links.val.length
  | _ => True

structure Indices (a : raw.Tree) : Prop where
  rows : ∀ s ∈ a.bodies.val, s.opens.val < a.bundles.val.length ∧
    s.output.val < a.bundles.val.length
  terms : ∀ e ∈ a.nodes.val, Indexed a e.form
  width : ∀ xs ∈ a.bundles.val, xs.val.length + 2 ≤ Usize.max
  chain : ∀ xs ∈ a.links.val, xs.val.length + 1 ≤ Usize.max

variable {a : graph.Graph} {d : raw.Document} {t : Slice U16}
  {j : Usize}

private theorem row (tables : Tables g a t d) (valid : Indices d.tree)
    (link : Edge (baseOf 0#usize g).bundles i j) (ok : i.val < d.tree.bundles.val.length) :
    ∃ ys, a.rows.val[j.val]? = some ys ∧ ys.val.length + 2 ≤ Usize.max := by
  obtain ⟨ys,get,order⟩ := tables.data.rows _ _ (List.getElem?_eq_getElem ok)
  rw [←link] at get
  refine ⟨ys,get,?_⟩
  rw [←order.length_eq]
  exact valid.width _ (List.getElem_mem ok)

private theorem chain (tables : Tables g a t d) (valid : Indices d.tree)
    (link : Edge (baseOf 0#usize g).chains i j) (ok : i.val < d.tree.links.val.length) :
    ∃ ys, a.links.val[j.val]? = some ys ∧ ys.val.length + 1 ≤ Usize.max := by
  obtain ⟨ys,get,order⟩ := tables.data.links _ _ (List.getElem?_eq_getElem ok)
  rw [←link] at get
  refine ⟨ys,get,?_⟩
  rw [←order.length_eq]
  exact valid.chain _ (List.getElem_mem ok)

private theorem image {f : raw.Form} {z : graph.Term} (tables : Tables g a t d)
    (valid : Indices d.tree) (ok : Indexed d.tree f)
    (rep : Image (baseOf 0#usize g) t d a.names f z) :
    (∃ es, Ownership.children a z = some es ∧ es.length ≤ Usize.max) ∧
      ∀ k r, z = .Call k r → k.val < a.nodes.val.length := by
  have huge := RustM3.Driver.platform
  cases rep with
  | capture edge | list edge =>
    obtain ⟨ys,get,_⟩ := row tables valid edge ok
    simp [Ownership.children,get]
  | project _ edge =>
    obtain ⟨ys,get,space⟩ := row tables valid edge ok
    simp [Ownership.children,get]
    omega
  | call head edge =>
    obtain ⟨ys,get,space⟩ := row tables valid edge ok.2
    have low := ok.1
    simp only [Edge,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length] at head
    simp [Ownership.children,get,Ownership.arguments,tables.lengths.nodes]
    omega
  | chain _ edge =>
    obtain ⟨ys,get,space⟩ := chain tables valid edge ok
    simp [Ownership.children,get]
    omega
  | @dot _ _ args _ _ _ target _ _ _ route _ =>
    cases args <;> cases target <;> simp only [Optional] at route
    · simp [Ownership.children];omega
    obtain ⟨ys,get,space⟩ := row tables valid route ok
    simp [Ownership.children,get,Ownership.arguments]
    omega
  | _ =>
    refine ⟨⟨_,rfl,?_⟩,by simp⟩
    simp only [List.length_nil,List.length_cons]
    omega

theorem Tables.safe (tables : Tables g a t d) (base : ParserRoom.Base g)
    (valid : Indices d.tree) : Safe a := by
  have count := tables.lengths.rows
  have blank := base.rows
  refine ⟨by omega,?_,?_⟩
  · intro alg mem
    obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mem
    have low := (List.getElem?_eq_some_iff.mp get).choose
    rw [tables.count] at low
    obtain ⟨_,atId,⟨_,first,last⟩,_⟩ := tables.slots _ _ (List.getElem?_eq_getElem low)
    simp only [baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length,base.bodies,Nat.zero_add] at atId
    cases Option.some.inj (atId.symm.trans get)
    obtain ⟨left,right⟩ := valid.rows _ (List.getElem_mem low)
    simp only [Edge,baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length] at first last
    unfold Route
    omega
  intro e mem
  obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mem
  have low := (List.getElem?_eq_some_iff.mp get).choose
  rw [tables.lengths.nodes,base.nodes,Nat.zero_add] at low
  obtain ⟨_,atId,rep,_⟩ := tables.data.nodes _ _ (List.getElem?_eq_getElem low)
  simp only [baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length,base.nodes,Nat.zero_add] at atId
  cases Option.some.inj (atId.symm.trans get)
  exact image tables valid (valid.terms _ (List.getElem_mem low)) rep

theorem indexed {h v : graph.Graph} {p : prelude.Prelude} {ops : Slice prelude.Operation}
    {cap : Usize} {profile : reader.Profile} (stage : SourceImage.Initial t d ops g h p v)
    (fit : CallerTables.Fits ops none) (read : parser.parse t cap profile = .ok d)
    (valid : Indices d.tree) : Readable v ∧ Fits v := by
  obtain ⟨_,tbl,change⟩ := before_members stage read
  exact installed stage fit (change.holds (tbl.safe (ParserRoom.offsets stage.first) valid))
    ((lowered_size stage read).trans (small read))

end RustM4.Configured.Absent
