import Proofs.M4.SourceHeldGroups
import Proofs.M4.SourceBodyPaths

/-! Changing the branches of a suspended family does not affect a
published declaration. Until the family is published, only the
waiting list sees the new body. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel ParserRoom SourceDeclaredJobs SourceFormJobs
open SourceImage.Discovery (Job)

variable {a b : raw.Tree} {xs : List Job}

private theorem unchanged {ds : List raw.Declaration}
    (stable : ∀ d ∈ ds, destinations b d = destinations a d) :
    declared b ds = declared a ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have head := stable d List.mem_cons_self
    have tail := ih (fun y mem => stable y (List.mem_cons_of_mem _ mem))
    unfold declared at tail ⊢
    rw [List.flatMap_cons,List.flatMap_cons,head,List.map_append,List.map_append,tail]

theorem update_groups (frame : b = {a with groups := b.groups})
    (stable : ∀ s ∈ a.bodies.val, ∀ d ∈ s.declarations.val, destinations b d = destinations a d) :
    (∀ ys, saved b ys = saved a ys) ∧
    (Frontier a xs → Frontier b xs) ∧ (Covers a xs → Covers b xs) := by
  have nodes := congrArg raw.Tree.nodes frame
  have bodies := congrArg raw.Tree.bodies frame
  have forms (x) : uses b x = uses a x := by rw [frame]; cases x <;> rfl
  have fields (u) : source_rows b u = source_rows a u := by rw [frame]; rfl
  refine ⟨saved_of_rows (fun j => by rw [frame];rfl) (by rw [frame]),?_,?_⟩
  · rintro ⟨rs,source,bal,once⟩
    refine ⟨rs,?_,bal,once⟩
    intro r hit
    cases source r hit with
    | row get =>
      rw [←forms]
      exact .row (by rw [nodes];exact get)
    | scope get =>
      rw [←fields,←unchanged (stable _ (List.mem_of_getElem? get))]
      exact .scope (by rw [bodies];exact get)
  intro paths i u get nonempty
  obtain ⟨j,mem,path⟩ := paths i u (by rwa [←bodies]) nonempty
  refine ⟨j,mem,Contains.transport ?_ ?_ path⟩
  · intro l x hit
    exact ⟨x,by rw [nodes];exact hit,by rw [forms]⟩
  intro l x hit
  exact ⟨x,by rw [bodies];exact hit,by rw [fields],
    fun d m => ⟨m,by rw [stable x (List.mem_of_getElem? hit) d m]⟩⟩

theorem replace_group {k : Nat} (frame : b = {a with groups := b.groups})
    (rest : ∀ j : Nat, j ≠ k → b.groups.val[j]? = a.groups.val[j]?)
    (absent : k ∉ Registry.published a) :
    (∀ ys, saved b ys = saved a ys) ∧
    (Frontier a xs → Frontier b xs) ∧ (Covers a xs → Covers b xs) := by
  have stable (s : raw.Scope) (mem : s ∈ a.bodies.val) (d) (hit : d ∈ s.declarations.val) :
      destinations b d = destinations a d := by
    cases d with
    | Clauses id =>
      have ne : id.val ≠ k := by
        rintro rfl
        exact absent (List.mem_flatMap.mpr ⟨s,mem,List.mem_flatMap.mpr ⟨_,hit,.head _⟩⟩)
      simp only [destinations,rest _ ne]
    | _ => rfl
  exact update_groups frame stable

theorem rearrange {ys : List Job} (order : xs.Perm ys)
    (prior : Covers a xs) : Covers a ys := by
  intro j u read full
  obtain ⟨k,mem,path⟩ := prior j u read full
  exact ⟨_,order.subset mem,path⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
