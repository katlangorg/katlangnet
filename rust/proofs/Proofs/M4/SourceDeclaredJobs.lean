import Proofs.M4.DiscoverTable
import Relations.M4.CoreBridge

/-! Follow a written declaration from its physical members to the body
or bodies it contributed to the source graph. -/

namespace RustM4.SourceAdmission
open Aeneas.Std katlang_kernel SourceImage.Discovery

namespace SourceDeclaredJobs

def destinations (tree : raw.Tree) : raw.Declaration → List raw.Body
  | .Property _ b _ _ | .Assignment _ _ _ b => [b]
  | .Clauses i => ((tree.groups.val[i.val]?.map (·.branches.val)).getD []).map (·.body)

end SourceDeclaredJobs

namespace SourceDeclaredJobs

variable {r : lower.Region} {t : Slice U16} {tree : raw.Tree} {g : graph.Graph}
  {owner root : graph.Instance} {m : graph.Member}

private theorem member {p} (read : g.members.val[m.val]? = some p)
    (live : Needed g root (propJob g m)) : Needed g root (.body p.body) := by
  simpa only [propJob,read] using live

/-- An ordinary head records its own body. A conditional family
schedules each arm from the reached family record. -/
private theorem arm {group : raw.Clauses} {id : graph.Instance} {a : graph.Algorithm}
    (read : g.bodies.val[id.val]? = some a) (arms : Lowering.Arms r group id a)
    (live : Needed g root (.body id)) {x} (hit : x ∈ a.arms.val) :
    Needed g root (.body x.body) := by
  obtain ⟨_,shape⟩ := arms
  split at shape
  · obtain ⟨_,_,sole,here,_⟩ := shape
    rw [sole,List.mem_singleton] at hit
    rwa [hit,here]
  · refine Needed.next (Written.body read) live ?_
    change Job.body x.body ∈ contents g a
    simp only [contents,shape.1]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨x,hit,rfl⟩)

private theorem direct {q} (placed : CoreView.Direct r t tree g owner q m)
    (live : Needed g root (propJob g m)) :
    ∀ b ∈ destinations tree q, ∃ j, Lowering.Edge r.bodies b j ∧ Needed g root (.body j) := by
  intro b hit
  cases placed with
  | property read _ edge =>
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨_,edge,member read live⟩
  | @group _ _ _ _ _ _ _ a get _ read _ body arms _ =>
    simp only [destinations,get,Option.map_some,Option.getD_some] at hit
    obtain ⟨c,seen,rfl⟩ := List.mem_map.mp hit
    obtain ⟨k,inside,rfl⟩ := List.mem_iff_getElem.mp seen
    have valid : k < a.arms.val.length := by rwa [←arms.1.length_eq]
    exact ⟨a.arms.val[k].body,(arms.1.get inside valid).1,
      arm body arms (member read live) (List.getElem_mem valid)⟩

end SourceDeclaredJobs

open SourceDeclaredJobs

/-- An unpacking assignment reaches its source body through the holder.
The following declaration starts after the holder and all its projections. -/
theorem source_declared_jobs {r : lower.Region} {t : Slice U16} {tree : raw.Tree} {g : graph.Graph}
    {owner root : graph.Instance} {ds : List raw.Declaration} {ms : List graph.Member}
    (placed : CoreView.Declarations r t tree g owner ds ms)
    (live : ∀ m ∈ ms, Needed g root (propJob g m)) :
    ∀ q ∈ ds, ∀ b ∈ SourceDeclaredJobs.destinations tree q,
      ∃ j, Lowering.Edge r.bodies b j ∧ Needed g root (.body j) := by
  induction placed with
  | nil => simp
  | cons first _ ih =>
    intro q hit
    rcases List.mem_cons.mp hit with rfl | tail
    · exact direct first (live _ (List.mem_cons_self ..))
    exact ih (fun m mem => live m (List.mem_cons_of_mem _ mem)) q tail
  | assignment packed _ ih =>
    intro q hit
    rcases List.mem_cons.mp hit with rfl | tail
    · obtain ⟨_,m,_,_,_,_,_,rfl,read,_,edge,_⟩ := packed
      intro b seen
      obtain rfl := List.mem_singleton.mp seen
      exact ⟨_,edge,member read (live m (List.mem_append_left _ (List.mem_cons_self ..)))⟩
    exact ih (fun m mem => live m (List.mem_append_right _ mem)) q tail

end RustM4.SourceAdmission
