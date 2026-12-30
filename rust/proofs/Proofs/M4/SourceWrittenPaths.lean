import Proofs.M4.SourceFormJobs
import Proofs.M4.SourceDeclaredJobs
import Proofs.M4.SourceDeclaringScope

/-! Follow a raw source path through the append that produced
the physical graph. A family needs a second body edge. An unpacked
assignment reaches its source through the holder, without visiting
a projection in place of the original body. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Discovery Lowering
open SourceFormJobs SourceDeclaredJobs

def source_rows (tree : raw.Tree) (s : raw.Scope) :=
  SourceFormJobs.rows tree s.opens ++ SourceFormJobs.rows tree s.output

inductive Pursued (d : raw.Document) : Job → Prop where
  | start {b} : d.root = some b → Pursued d (.body b)
  | field {b : raw.Body} {s j} : Pursued d (.body b) → d.tree.bodies.val[b.val]? = some s →
      j ∈ source_rows d.tree s → Pursued d j
  | member {b : raw.Body} {s q k} : Pursued d (.body b) →
      d.tree.bodies.val[b.val]? = some s → q ∈ s.declarations.val →
      k ∈ destinations d.tree q → Pursued d (.body k)
  | operand {n : raw.Node} {e j} : Pursued d (.row n) → d.tree.nodes.val[n.val]? = some e →
      j ∈ uses d.tree e.form → Pursued d j

/-- Only written scopes with declarations need a path. Unused
temporary expressions such as a replaced open path need none. -/
def LiveDeclarations :=
  ∀ t cap profile d, parser.parse t cap profile = .ok d → d.diagnostics.errors.val = 0 →
    ∀ (i : raw.Body) s, d.tree.bodies.val[i.val]? = some s →
      s.declarations.val ≠ [] → Pursued d (.body i)

namespace Pursued

variable {r : lower.Region} {unit : graph.Unit} {t : Slice U16} {cap : Usize}
  {profile : reader.Profile} {d : raw.Document} {g h : graph.Graph} {root : graph.Instance}

private theorem pick {α β : Type} {rel : α → β → Prop} {xs ys} {x : α}
    (pairs : List.Forall₂ rel xs ys) (mem : x ∈ xs) :
    ∃ y ∈ ys, rel x y := by
  induction pairs with
  | nil => contradiction
  | cons pair _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,List.mem_cons_self,pair⟩
    obtain ⟨y,hit,pos⟩ := ih tail
    exact ⟨y,List.mem_cons_of_mem _ hit,pos⟩

private theorem bundle (data : Rebased r t d h) {i j : Usize}
    (addr : Edge r.bundles i j) (low : i.val < d.tree.bundles.val.length)
    {x : Job} (mem : x ∈ SourceFormJobs.rows d.tree i) :
    ∃ y ∈ rowJobs h j, placed r x y := by
  have get := List.getElem?_eq_getElem low
  obtain ⟨ys,hit,pair⟩ := data.rows _ _ get
  rw [←addr] at hit
  simp only [SourceFormJobs.rows,get,Option.map_some,Option.getD_some] at mem
  obtain ⟨k,inside,rfl⟩ := List.mem_map.mp mem
  obtain ⟨z,inRows,atNode⟩ := pick pair inside
  refine ⟨.row z,?_,atNode⟩
  simp only [rowJobs,hit,Option.map_some,Option.getD_some]
  exact List.mem_map_of_mem inRows

private theorem ordinary (h : graph.Graph) {a : graph.Algorithm} (kind : a.kind ≠ .Family) :
    contents h a = rowJobs h a.opens ++
      (a.properties.val.map (propJob h) ++ rowJobs h a.output) := by
  unfold contents
  split <;> first | contradiction | rfl

private theorem scope (index : Words.Indexed g.names) (fit : Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h))
    (linked : CoreView.Linked (baseOf unit g) t d h)
    {i : raw.Body} {s} (get : d.tree.bodies.val[i.val]? = some s)
    (visit : ∃ k, placed (baseOf unit g) (.body i) k ∧ Needed h root k) :
    ∃ j a, Needed h root (.body j) ∧ h.bodies.val[j.val]? = some a ∧
      Edge (baseOf unit g).bodies i j ∧ Fields (baseOf unit g) s a ∧ a.kind ≠ .Family := by
  obtain ⟨k,loc,path⟩ := visit
  cases k with
  | row | rest => simp [placed] at loc
  | body j =>
    change Edge (baseOf unit g).bodies i j at loc
    obtain ⟨a,hit,kind⟩ := source_scope_kind index fit call i s get j loc
    obtain ⟨_,all⟩ := linked.shells
    obtain ⟨x,seen,fields⟩ := all _ _ get
    rw [←loc] at seen
    cases Option.some.inj (seen.symm.trans hit)
    exact ⟨j,_,path,seen,loc,fields.1,kind⟩

theorem translate (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Budget unit g t d)
    (call : lower.append unit t d g = .ok (baseOf unit g,h))
    (linked : CoreView.Linked (baseOf unit g) t d h)
    (hit : lower.root (baseOf unit g) d = .ok (some root))
    {x} (path : Pursued d x) :
    ∃ y, placed (baseOf unit g) x y ∧ Needed h root y := by
  have valid := ParserRoom.Extent.indices read
  induction path with
  | start eq =>
    obtain ⟨_,atRoot,_,each⟩ := Lowering.root d (r := baseOf unit g) (by
      intro b rooted
      have := ((ParserRoom.Shells.links read).2 b rooted).1
      have := fit.slots.addresses
      unfold Room
      omega)
    rw [hit] at atRoot
    cases Result.ok_injective atRoot
    obtain ⟨_,same,edge⟩ := each _ eq
    cases Option.some.inj same
    exact ⟨.body _,edge,.start⟩
  | field _ get mem ih =>
    obtain ⟨j,a,live,stored,_,fields,kind⟩ := scope index fit call linked get ih
    obtain ⟨lo,hi⟩ := valid.rows _ (List.mem_of_getElem? get)
    rcases List.mem_append.mp mem with first | last
    · obtain ⟨y,inRows,loc⟩ := bundle linked.tables fields.2.1 lo first
      refine ⟨y,loc,.next (.body stored) live ?_⟩
      change y ∈ contents h a
      rw [ordinary h kind]
      exact List.mem_append_left _ inRows
    obtain ⟨y,inRows,loc⟩ := bundle linked.tables fields.2.2 hi last
    refine ⟨y,loc,.next (.body stored) live ?_⟩
    change y ∈ contents h a
    rw [ordinary h kind]
    exact List.mem_append_right _ (List.mem_append_right _ inRows)
  | member _ get mem dest ih =>
    obtain ⟨j,a,live,stored,edge,_,kind⟩ := scope index fit call linked get ih
    have ms := linked.members _ _ get _ _ edge stored
    have visits : ∀ m ∈ a.properties.val, Needed h root (propJob h m) := by
      intro m pos
      refine .next (.body stored) live ?_
      change propJob h m ∈ contents h a
      rw [ordinary h kind]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem pos))
    obtain ⟨child,whereAt,reach⟩ := source_declared_jobs ms visits _ mem _ dest
    exact ⟨.body child,whereAt,reach⟩
  | operand _ get mem ih =>
    obtain ⟨k,edge,live⟩ := ih
    cases k with
    | body | rest => simp [placed] at edge
    | row n =>
      obtain ⟨z,seen,form,_⟩ := linked.tables.nodes _ _ get
      simp only [placed,Edge] at edge
      rw [←edge] at seen
      obtain ⟨es,children,order⟩ := source_form_jobs linked.tables form
        (valid.terms _ (List.mem_of_getElem? get)) n
      obtain ⟨y,inRows,loc⟩ := pick order mem
      refine ⟨y,loc,.next (.row seen children) ?_ inRows⟩
      have head : (expression n es z.term).head = .row n := by cases z.term <;> rfl
      rwa [head]

end Pursued
end RustM4.SourceAdmission.SourceBranches
