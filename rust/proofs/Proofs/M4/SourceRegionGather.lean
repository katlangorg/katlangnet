import Proofs.M4.SourceRegionCollectors
import Proofs.M4.SourceRegionGatherUnion

/-! Source region collection for every returned operation. A non-body
reuses a single place unless the physical scan finds distinct nonzero
places. In that case it runs the same union as a body, with no level. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children Part Arc child)
open HostRules.Regions

namespace SourceRegionGather

variable {g : graph.Graph} {r : Network} {i : graph.Node} {p : Part} {xs : List Part}
    {t : Store} {held j k : Usize} {b : Bool} {ns ls : List graph.Name}

/-- Relate the two tests inside the extracted loop to the host's place
selection. Once two different nonzero places occur, the flag stays set. -/
private theorem choose (held j : Usize) (b : Bool) :
    (if held = 0#usize then Result.ok (j,b)
     else do
       let many ← if j != 0#usize then
         if j != held then Result.ok true else .ok b
         else .ok b
       .ok (held,many)) = .ok (combine held j b) := by
  by_cases zero : held = 0#usize
  · simp [combine,zero]
  by_cases empty : j = 0#usize
  · simp [combine,zero,empty]
  by_cases same : j = held <;> simp [combine,zero,empty,same]

private theorem combine_rows (zero : Row t 0#usize []) (left : Row t held ns)
    (right : Row t j ls) (b : Bool) :
    ∃ cs, Row t (combine held j b).1 cs ∧
      ((combine held j b).2 = false → b = false ∧ ∀ x, x ∈ cs ↔ x ∈ ns ∨ x ∈ ls) := by
  by_cases first : held = 0#usize
  · subst held
    exact ⟨ls,by simpa [combine] using right,by simp [combine,left.same zero]⟩
  by_cases empty : j = 0#usize
  · subst j
    exact ⟨ns,by simpa [combine,first] using left,by simp [combine,first,right.same zero]⟩
  by_cases same : j = held
  · subst j
    exact ⟨ns,by simpa [combine,first] using left,by simp [combine,first,right.same left]⟩
  exact ⟨ns,by simpa [combine,first,empty,same] using left,by simp [combine,first,empty,same]⟩

private theorem reuse {es : List Arc} {pos : Usize} (h : Visit g r i p t xs)
    (tail : (r.children p).drop pos.val = es) (row : Row t held ns)
    (call : admission.regions.Regions.below_loop t g p held b pos = .ok (k,false)) :
    b = false ∧ ∃ vs, Row t k vs ∧
      ∀ x, x ∈ vs ↔ x ∈ ns ∨ ∃ e ∈ es, Free t e.part x := by
  induction es generalizing pos b held ns with
  | nil =>
    have last : (r.children p)[pos.val]? = none := List.getElem?_eq_none (by simpa using tail)
    rw [admission.regions.Regions.below_loop,child h.children,last,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨rfl,ns,row,by simp⟩
  | cons e es ih =>
    obtain ⟨get,rest⟩ := next_arc h.bound tail
    obtain ⟨j,ls,read,_⟩ := h.rows e (List.mem_of_getElem? get)
    rw [admission.regions.Regions.below_loop,child h.children,get,bind_ok] at call
    simp only [read.place h.storage.ok,bind_ok,choose,lift] at call
    obtain ⟨cs,link,step⟩ := combine_rows h.storage.zero row read.2 b
    cases pair : combine held j b with
    | mk next many =>
      rw [pair] at call link step
      obtain ⟨single,vs,valid,after⟩ := ih rest link call
      obtain ⟨before,merge⟩ := step single
      refine ⟨before,vs,valid,fun x => ?_⟩
      rw [after,merge,or_assoc]
      apply or_congr Iff.rfl
      rw [← read.free h.storage.ok]
      simp [or_and_right,exists_or]

private theorem below {s : admission.order.Order} {links : Aliases} {m a z}
    (h : Visit g r i p t xs) (plain : ∀ j, p ≠ .Body j)
    (many : admission.regions.Regions.union t g s links p m = .ok (k,a,z) →
      Collected g (selected g r) (.Expr i) t p m k a z)
    (call : admission.regions.Regions.below t g s links p m = .ok (k,a,z)) :
    Collected g (selected g r) (.Expr i) t p m k a z := by
  rw [admission.regions.Regions.below] at call
  obtain ⟨⟨held,b⟩,loop,call⟩ := returned call
  cases b with
  | true => exact many call
  | false =>
    cases Result.ok_injective call
    obtain ⟨_,vs,row,names⟩ := reuse h (es := r.children p) (by simp) h.storage.zero loop
    refine h.publish (.refl _) rfl rfl (Nat.le_succ _) (fun hit => hit) row ?_
    intro x
    have noAlias : ¬FromAlias g x p := fun ⟨j,_,same,_⟩ => plain j same
    have visible : ¬Hidden g (level p) x := by
      rintro ⟨j,eq,_⟩
      cases p <;> simp [level] at eq
      exact plain _ rfl
    simp [names,Input,noAlias,visible]

/-- Every selected step still has its original preflight edge. -/
private theorem inside {d : Diagram} (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (nodes : r.nodes = d.nodes)
    (edges : ∀ q ∈ r.nodes, Children g true q (r.children q) ∧ (r.children q).Perm (d.edges q))
    (hit : Reached (selected g r) (.Expr i) p) : p ∈ d.nodes ∧ Structural.Below d p 300 := by
  induction hit with
  | here => exact ⟨start,depth⟩
  | @next q _ _ step ih =>
    obtain ⟨e,edge,rfl⟩ := List.mem_map.mp step
    have mem : q ∈ r.nodes := by rw [nodes]; exact ih.1
    have prior := (edges q mem).2.mem_iff.mp (List.mem_filter.mp edge).1
    exact ⟨layout.closed q ih.1 e prior,(ih.2.drop prior).2.raise (Nat.sub_le ..)⟩

end SourceRegionGather

/-- The scan supplies the local member lookup and physical child reads.
The selected network determines the inputs and the origin of each name. -/
theorem source_region_collectors :
    ∀ (g : graph.Graph) (id : graph.Instance) (v : admission.Verdict)
      (i : graph.Node) (acc : Slice host.Access),
      Wrapper g id v i acc → Remaining g →
      ∀ (d : Diagram) (r : Network),
        Layout g .Evaluation d → .Expr i ∈ d.nodes →
        Structural.Below d (.Expr i) 300 → Active g i (selected g r) →
        r.nodes = d.nodes →
        (∀ p ∈ r.nodes, Children g true p (r.children p) ∧
          (r.children p).Perm (d.edges p)) →
        ∀ s, admission.order.declarations g (.Expr i) = .ok s →
          RegionCollectors g r i s := by
  intro g _ _ i _ _ _ d r layout start depth _ nodes edges s _
    aligned links tracked p xs _ _ here children bound known t storage rows inputs rel m k a z op
  have visit : SourceRegionGather.Visit g r i p t xs :=
    ⟨here,children,bound,storage,rows,inputs,rel⟩
  obtain ⟨mem,fit⟩ := SourceRegionGather.inside layout start depth nodes edges here.2
  have collect := SourceRegionGather.union (m := m) (k := k) (a := a) (z := z)
    layout mem fit visit tracked aligned known
  rcases op with ⟨_,call⟩|⟨plain,call⟩
  · exact collect call
  exact SourceRegionGather.below visit plain collect call

end RustM4.SourceAdmission
