import Proofs.M4.SourceSheetResolutionIndex
import Proofs.M4.SourceSheetResolutionStorage
import Relations.M4.SheetFrame

/-! Composition of the two graph edits. The reference table is
indexed at the old expression. Its use can be a new expression, which
has to retain the old expression as its written origin. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

variable {o : Opening} {g h k : graph.Graph} {d : Cast}

def Points (facts : «structure».Facts) (n : graph.Node) (answer : «structure».Resolution) :=
  ∃ v, facts.references.val[n.val]? = some v ∧ v.resolution = answer

def Written (map : overlay.Map) (n old : graph.Node) :=
  ∃ v, map.places.val[n.val]? = some v ∧ v.origin = .Written old

/-- Two local questions about the reference table. Only calls at a
read of the declaration and a read from the sole body row are used. -/
structure AnswersAt (a : Settled o) (f : «structure».Facts) : Prop where
  direct : ∀ d, o.c = some d → ∀ (i : graph.Node) e n r,
    o.l.program.nodes.val[i.val]? = some e → e.term = .Call n r →
    Reads o.l.program n d.prop.name → Points f n (.Direct d.member)
  formal : ∀ d, o.c = some d → ∀ k, Reads o.l.program d.item k →
    (∃ h, Ownership.Entry a.u.captures d.proc.parameters k h) →
    Points f d.item (.Parameter d.prop.body)

abbrev Answers (a : Settled o) := AnswersAt a a.f

structure Move where
  node : graph.Node → graph.Node
  row : graph.Rows → graph.Rows

def Move.thenMove (u v : Move) : Move := ⟨v.node ∘ u.node,v.row ∘ u.row⟩

def Vacant (g : graph.Graph) (a : graph.Algorithm) : Prop :=
  ∃ ps, g.patterns.val[a.parameters.val]? = some ps ∧ ps.val = []

/-- A change to rows and nodes. Only fields that the stable placement
theorems leave open need a new proof. -/
structure Carries (g h : graph.Graph) (u : Move) : Prop where
  bodies : ∀ (i : graph.Instance) x, g.bodies.val[i.val]? = some x →
    ∃ y, h.bodies.val[i.val]? = some y ∧ y.kind = x.kind ∧
      y.opens = u.row x.opens ∧ y.output = u.row x.output ∧
      (x.kind = .Written ∨ x.kind = .Native .Namespace → y.parameters = x.parameters) ∧
      (i = 0#usize → Vacant g x → Vacant h y)
  rows : ∀ i ns, Bundle g i ns → Bundle h (u.row i) (ns.map u.node)
  nodes : ∀ (i : graph.Node) x, g.nodes.val[i.val]? = some x →
    ∃ y, h.nodes.val[(u.node i).val]? = some y ∧ Moved u.node u.row x y

/-- The two role changes on the detector's output. -/
structure Roles (q : Detected o) (u : Move) : Prop where
  direct : ∀ i k m, Reads o.l.program i k → Points q.f i (.Direct m) →
    Written q.map (u.node i) i ∧ Reads q.h (u.node i) k
  formal : ∀ i k b, Reads o.l.program i k → Points q.f i (.Parameter b) →
    Written q.map (u.node i) i ∧
      ∃ y, q.h.nodes.val[(u.node i).val]? = some y ∧ y.term = .Parameter k

/-- Rewriting retains the terms of the two kinds of resolved name.
The original expression may have moved during detection. -/
def Names (q : Edited o) (v : Move) : Prop :=
  ∀ (i n : graph.Node) x k, Written q.map n i → q.k.nodes.val[n.val]? = some x →
    (x.term = .Read k ∨ x.term = .Parameter k) →
    Written q.overlay (v.node n) i ∧
      ∃ y, q.z.nodes.val[(v.node n).val]? = some y ∧ y.term = x.term

variable {u v : Move}

private theorem compose {x y z : graph.Expression}
    (one : Moved u.node u.row x y) (two : Moved v.node v.row y z) :
    Moved (u.thenMove v).node (u.thenMove v).row x z := by
  refine ⟨two.site.trans one.site,two.extent.trans one.extent,?_⟩
  have a := one.shape
  have b := two.shape
  generalize x.term = t at a ⊢
  cases t <;> simp only at a ⊢ <;> rw [a] at b <;> exact b

theorem Carries.trans (one : Carries g h u) (two : Carries h k v) :
    Carries g k (u.thenMove v) := by
  constructor
  · intro i x get
    obtain ⟨y,hit,kind,opens,out,formal,empty⟩ := one.bodies i x get
    obtain ⟨z,at_,defn,targets,rows,head,full⟩ := two.bodies i y hit
    exact ⟨z,at_,defn.trans kind,by rw [targets,opens]; rfl,by rw [rows,out]; rfl,
      fun eq => (head (by rwa [kind])).trans (formal eq),fun e old => full e (empty e old)⟩
  · intro i ns bundle
    simpa only [Move.thenMove,List.map_map,Function.comp_apply] using two.rows _ _ (one.rows _ _ bundle)
  intro i x get
  obtain ⟨y,hit,first⟩ := one.nodes i x get
  obtain ⟨z,at_,last⟩ := two.nodes _ _ hit
  exact ⟨z,at_,compose first last⟩

private theorem earlier {α : Type} {xs ys : List α} (old : xs <+: ys) :
    Lowering.Keeps xs ys := by
  obtain ⟨tail,rfl⟩ := old
  intro i x get
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).1]

theorem Carries.chosen (one : Carries g h u) (lists : Lists h k)
    (old : h.patterns.val <+: k.patterns.val) : Carries g k u := by
  have same := congrArg graph.Graph.bodies lists.eq
  refine ⟨?_,by rw [lists.eq]; exact one.rows,by rw [lists.eq]; exact one.nodes⟩
  intro i x get
  obtain ⟨y,hit,kind,opens,out,formal,empty⟩ := one.bodies i x get
  refine ⟨y,by rw [same]; exact hit,kind,opens,out,formal,?_⟩
  intro eq vac
  obtain ⟨ps,read,nil⟩ := empty eq vac
  exact ⟨ps,earlier old _ _ read,nil⟩

structure Printed (o : Opening) (r : Analysis) (u : Move) : Prop where
  stable : Access.Placement.Stable o.l.program r.program
  moved : Carries o.l.program r.program u
  direct : ∀ i k m, Reads o.l.program i k → Points r.facts i (.Direct m) →
    Written r.map (u.node i) i ∧ Reads r.program (u.node i) k
  formal : ∀ i k b, Reads o.l.program i k → Points r.facts i (.Parameter b) →
    Written r.map (u.node i) i ∧
      ∃ y, r.program.nodes.val[(u.node i).val]? = some y ∧ y.term = .Parameter k

variable {q : Edited o} {r : Analysis}

theorem Reported.printed (seen : Reported q r)
    (one : Carries o.l.program q.h u) (roles : Roles q.toDetected u)
    (old : q.h.patterns.val <+: q.k.patterns.val)
    (two : Carries q.k q.z v) (names : Names q v) : Printed o r (u.thenMove v) := by
  have same : q.k.nodes = q.h.nodes := by rw [q.toPicked.lists.eq]
  constructor
  · rw [seen.program]
    exact (q.toDetected.kept.stable.trans q.toPicked.lists.spine.stable).trans q.kept.stable
  · rw [seen.program]; exact (one.chosen q.toPicked.lists old).trans two
  · intro i k m get ref
    rw [seen.facts] at ref
    obtain ⟨written,x,hit,term⟩ := roles.direct i k m get ref
    obtain ⟨first,y,read,eq⟩ := names _ _ x k written (by rw [same]; exact hit) (.inl term)
    rw [seen.map,seen.program]
    exact ⟨first,y,read,eq.trans term⟩
  intro i k b get ref
  rw [seen.facts] at ref
  obtain ⟨written,x,hit,term⟩ := roles.formal i k b get ref
  obtain ⟨first,y,read,eq⟩ := names _ _ x k written (by rw [same]; exact hit) (.inr term)
  rw [seen.map,seen.program]
  exact ⟨first,y,read,eq.trans term⟩

theorem Kept.tables (k : Kept g h) :
    Lowering.Keeps g.nodes.val h.nodes.val ∧ Lowering.Keeps g.patterns.val h.patterns.val :=
  ⟨earlier k.nodes,earlier k.patterns⟩

end RustM4.Sheet.SourceSheetResolution
