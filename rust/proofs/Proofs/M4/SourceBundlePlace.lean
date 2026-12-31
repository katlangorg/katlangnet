import Proofs.M4.SourceBundleJobs
import Proofs.M4.SourceListTransfer

/-! While a callback holds a bundle, appending to it changes one
frame and no recorded edge. For a scope output the same operation
adds an edge to the owning body instead. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel parser SourceFormJobs SourceImage.Discovery

variable {a b : raw.Tree} {out : raw.Bundle} {n : raw.Node}
    {p : Parser} {xs : List Action}

def Separate (out : raw.Bundle) (s : raw.Scope) :=
  s.opens ≠ out ∧ s.output ≠ out

/-- An unfinished bundle has not been installed in an expression. -/
def UnusedOperand (a : raw.Tree) (out : raw.Bundle) :=
  ∀ e ∈ a.nodes.val, operand e.form ≠ some out

private theorem fixed_fields (edit : AddedRow a b out n) (s : raw.Scope)
    (other : Separate out s) : source_rows b s = source_rows a s := by
  rw [source_rows,source_rows,edit.same _ other.1,edit.same _ other.2]

private theorem keeps (edit : AddedRow a b out n) (free : UnusedOperand a out)
    (r : Record) (old : Original a r)
    (away : ∀ (i : raw.Body) u, r.head = .body i →
      a.bodies.val[i.val]? = some u → Separate out u) : Original b r := by
  cases old with
  | row get =>
    rw [←edit.arguments _ (free _ (List.mem_of_getElem? get))]
    exact .row (by rw [edit.shape]; exact get)
  | scope get =>
    rw [←fixed_fields edit _ (away _ _ rfl get)]
    rw [edit.shape]
    exact .scope get

private theorem same_waiting (edit : AddedRow a b out n) (gs : List raw.Group) :
    waiting b gs = waiting a gs := by
  rw [edit.shape]
  rfl

theorem pending_bundle (pre post : List Action) (x : Action)
    (free : UnusedOperand p.tree out)
    (away : ∀ s ∈ p.tree.bodies.val, Separate out s)
    (active : buffer x = some out)
    (idle : ∀ y ∈ pre ++ post, buffer y ≠ some out) :
    Receives p (pre ++ x :: post) out := by
  intro n t _ put roots
  have edit := added_row put
  have move : (parked {p with tree := t} (pre ++ x :: post)).Perm
      (.row n :: parked p (pre ++ x :: post)) := by
    unfold parked
    dsimp only
    rw [same_waiting edit]
    exact (edit.pending pre post x active idle).append_right _
  constructor
  · apply Frontier.permute _ move.symm
    obtain ⟨rs,before,bal,once⟩ := roots
    exact ⟨rs,fun r h => keeps edit free r (before r h)
      (fun _ _ _ get => away _ (List.mem_of_getElem? get)),bal,once⟩
  intro paths i s get nonempty
  have read : p.tree.bodies.val[i.val]? = some s := by rw [edit.shape] at get; exact get
  obtain ⟨j,mem,path⟩ := paths i s read nonempty
  exact ⟨j,move.symm.subset mem,edit.carried path⟩

/-- A scope can adopt a normalized open target or an output row.
The other field keeps its old list in either case. -/
theorem AddedRow.adopt (edit : AddedRow a b out n) {i : raw.Body} {s : raw.Scope}
    (read : a.bodies.val[i.val]? = some s)
    (owner : (s.output = out ∧ s.opens ≠ out) ∨ (s.opens = out ∧ s.output ≠ out))
    (free : UnusedOperand a out)
    (away : ∀ (j : raw.Body) u, j ≠ i → a.bodies.val[j.val]? = some u → Separate out u)
    {js : List Job} (prior : Frontier a (.row n :: js))
    (inside : Job.body i ∈ js) : Frontier b js := by
  obtain ⟨pre,tail,rfl⟩ := List.mem_iff_append.mp inside
  have move : (Job.row n :: (pre ++ .body i :: tail)).Perm
      (.body i :: (.row n :: (pre ++ tail))) := by
    exact (List.perm_middle.cons _).trans (List.Perm.swap _ _ _)
  have get : b.bodies.val[i.val]? = some s := by rw [edit.shape]; exact read
  apply Frontier.permute _ List.perm_middle.symm
  refine (prior.permute move).adopt (ys := [Job.row n]) (.scope read) (.scope get) rfl ?_ ?_
  · change ((source_rows a s ++ declared a s.declarations.val) ++ [Job.row n]).Perm
      (source_rows b s ++ declared b s.declarations.val)
    have same : declared b s.declarations.val = declared a s.declarations.val := by
      rw [edit.shape]
      rfl
    rcases owner with ⟨eq,other⟩ | ⟨eq,other⟩
    · rw [source_rows,source_rows,eq,edit.same _ other,edit.appends,same]
      simp only [List.append_assoc]
      exact (List.perm_append_comm.append_left _).append_left _
    rw [source_rows,source_rows,eq,edit.same _ other,edit.appends,same]
    simp only [List.append_assoc]
    apply List.Perm.append_left
    rw [←List.append_assoc]
    exact List.perm_append_comm
  intro r old diff
  apply keeps edit free r old
  intro j u head hit
  apply away j u _ hit
  rintro rfl
  exact diff head

/-- A row of an enclosing output is already reachable from the
waiting body job. The register gives up exactly that root. -/
theorem output_bundle {i : raw.Body} {s : raw.Scope}
    (read : p.tree.bodies.val[i.val]? = some s)
    (owner : s.output = out) (other : s.opens ≠ out)
    (free : UnusedOperand p.tree out)
    (away : ∀ (j : raw.Body) u, j ≠ i → p.tree.bodies.val[j.val]? = some u → Separate out u)
    (idle : ∀ x ∈ xs, buffer x ≠ some out)
    (inside : Job.body i ∈ parked p xs) : Receives p xs out := by
  intro n t _ put roots
  have edit := added_row put
  have jobs : xs.flatMap (held t) = xs.flatMap (held p.tree) := by
    apply List.flatMap_congr
    exact fun x mem => edit.still x (idle x mem)
  have same : parked {p with tree := t} xs = parked p xs := by
    unfold parked saved
    dsimp only
    rw [same_waiting edit,jobs]
  rw [same]
  refine ⟨edit.adopt read (.inl ⟨owner,other⟩) free away roots inside,?_⟩
  intro paths j u get full
  have before : p.tree.bodies.val[j.val]? = some u := by rw [edit.shape] at get; exact get
  obtain ⟨k,mem,path⟩ := paths j u before full
  rcases List.mem_cons.mp mem with rfl | earlier
  · refine ⟨_,inside,.field (s := s) (by rw [edit.shape]; exact read) ?_ (edit.carried path)⟩
    rw [source_rows,owner,edit.appends]
    exact List.mem_append_right _ (List.mem_append_right _ (.head _))
  exact ⟨_,earlier,edit.carried path⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
