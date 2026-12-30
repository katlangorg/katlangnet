import Proofs.M4.SourceDeclJobs

/-! A row of the occurrence table corresponds to one stored expression
or one written scope. Its raw children exclude helper declarations.
Only the lowered image of a scope may have extra records. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion

open Aeneas.Std katlang_kernel SourceImage.Discovery Lowering

inductive Original (tree : raw.Tree) : Record → Prop where
  | row {i : raw.Node} {e} : tree.nodes.val[i.val]? = some e →
      Original tree ⟨.row i,SourceFormJobs.uses tree e.form,0⟩
  | scope {i : raw.Body} {s} : tree.bodies.val[i.val]? = some s →
      Original tree ⟨.body i,source_rows tree s ++ declared tree s.declarations.val,0⟩

/-- Count only the live records. An abandoned expression in an arena
does not by itself add a request to discovery. -/
def Occurrences (tree : raw.Tree) (b : raw.Body) :=
  ∃ rs, (∀ a ∈ rs, Original tree a) ∧ Balance rs [.body b] ∧ (rs.map Record.head).Nodup

def Documents :=
  ∀ t cap profile d, parser.parse t cap profile = .ok d → d.diagnostics.errors.val = 0 →
    ∀ b, d.root = some b → Occurrences d.tree b

variable {r : lower.Region} {g : graph.Graph} {tree : raw.Tree}
  {t : Slice U16} {d : raw.Document} {i j : Usize}

private theorem map_rows (data : Rebased r t d g) (edge : Edge r.bundles i j)
    (low : i.val < d.tree.bundles.val.length) :
    (SourceFormJobs.rows d.tree i).map (atBase r) = (rowJobs g j).map here := by
  have get := List.getElem?_eq_getElem low
  obtain ⟨ys,hit,pair⟩ := data.rows _ _ get
  rw [←edge] at hit
  apply addresses
  simp only [SourceFormJobs.rows,rowJobs,hit,get,Option.map_some,Option.getD_some]
  exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr pair)

theorem row_image {e} (get : d.tree.nodes.val[i.val]? = some e)
    (data : Rebased r t d g) (translated : Edge r.nodes i j)
    (valid : Configured.Absent.Indexed d.tree e.form) :
    ∃ a, Image r g [⟨.row i,SourceFormJobs.uses d.tree e.form,0⟩] [a] [] := by
  obtain ⟨z,read,form,_⟩ := data.nodes _ _ get
  rw [←translated] at read
  obtain ⟨es,children,order⟩ := source_form_jobs data form valid j
  have head : (expression j es z.term).head = .row j := by cases z.term <;> rfl
  have pos : atBase r (.row i) = here (.row j) :=
    address (r := r) (x := .row i) (y := .row j) translated
  refine ⟨expression j es z.term,?_,?_,?_⟩
  · intro a mem
    cases List.mem_singleton.mp mem
    exact .row read children
  · simp [head,pos]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_nil,addresses order]
  exact List.Perm.refl _

private theorem ordinary_fields (g : graph.Graph) {a : graph.Algorithm} (kind : a.kind ≠ .Family) :
    contents g a = rowJobs g a.opens ++
      (a.properties.val.map (propJob g) ++ rowJobs g a.output) := by
  cases eq : a.kind <;> simp [eq,contents] at kind ⊢

theorem scope_image {s : raw.Scope} {a : graph.Algorithm} {rs}
    (read : g.bodies.val[j.val]? = some a) (translated : Edge r.bodies i j)
    (kind : a.kind ≠ .Family) (data : Rebased r t d g)
    (front : Edge r.bundles s.opens a.opens) (back : Edge r.bundles s.output a.output)
    (lo : s.opens.val < d.tree.bundles.val.length)
    (hi : s.output.val < d.tree.bundles.val.length)
    (extra : Emits r g (declared d.tree s.declarations.val) a.properties.val rs) :
    Image r g [⟨.body i,source_rows d.tree s ++ declared d.tree s.declarations.val,0⟩]
      (⟨.body j,contents g a,1⟩ :: rs) (rs.map Record.head) := by
  have pos : atBase r (.body i) = here (.body j) :=
    address (r := r) (x := .body i) (y := .body j) translated
  constructor
  · intro b mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact .body read
    exact extra.actual _ old
  · simp [pos]
  have edges := extra.order
  rw [List.map_append] at edges
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,source_rows,
    ordinary_fields g kind,map_rows data front lo,map_rows data back hi,List.append_assoc]
  have swap : (((a.properties.val.map (propJob g)).map here ++ (rowJobs g a.output).map here) ++
      (rs.flatMap Record.below).map here).Perm
      (((rowJobs g a.output).map here ++ (a.properties.val.map (propJob g)).map here) ++
        (rs.flatMap Record.below).map here) := List.Perm.append_right _ List.perm_append_comm
  simp only [List.append_assoc] at swap
  exact (swap.trans (edges.append_left _)).append_left _

end RustM4.SourceAdmission.SourceBranches.Expansion
