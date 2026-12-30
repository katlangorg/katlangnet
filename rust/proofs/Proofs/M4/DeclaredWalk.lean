import Proofs.M4.DeclaredBlock

/-! A witness for one declaration vector, starting at an empty slot.
The two prelude bodies install their public declarations first.
Each scheduled body runs its own duplicate census before publication. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root RustM2
open katlang_kernel.«structure»

variable {g : graph.Graph} {s : scope.Scopes} {f t : Facts} {id : graph.Instance}
  {n : graph.Name} {m : graph.Member}

inductive Schedule (g : graph.Graph) (s : scope.Scopes) (n : graph.Name) :
    Facts → List graph.Instance → Facts → List graph.Instance → Prop
  | none (f : Facts) : Schedule g s n f [] f []
  | next {id : graph.Instance} {a f x y t owners localIds ids}
      (body : g.bodies.val[id.val]? = some a)
      (prepare : f = x ∨ Facts.census f g s id = .ok x)
      (save : Facts.publish x g s id = .ok y)
      (this : Issued id (Selected g s x id n) a.properties.val localIds)
      (rest : Schedule g s n y owners t ids) :
      Schedule g s n f (id :: owners) t (localIds ++ ids)

def DistinctSlots (g : graph.Graph) (owners : List graph.Instance) : Prop :=
  ∀ i ∈ owners, ∀ a, g.bodies.val[i.val]? = some a → a.properties.val.Nodup

theorem Schedule.sublist {owners ids} (h : Schedule g s n f owners t ids)
    (slots : DistinctSlots g owners) : ids.Sublist owners := by
  induction h with
  | none => exact .slnil
  | @next i a _ _ _ _ owners _ ids body _ _ localBlock _ ih =>
    have tail := ih fun k mem => slots k (List.mem_cons_of_mem _ mem)
    rcases localBlock.once (slots i (by simp) a body) with skip | one
    · rw [skip,List.nil_append]
      exact tail.cons i
    rw [one,List.singleton_append]
    exact tail.cons_cons i

theorem Schedule.distinct {owners ids} (h : Schedule g s n f owners t ids)
    (slots : DistinctSlots g owners) (once : owners.Nodup) : ids.Nodup :=
  once.sublist (h.sublist slots)

theorem scheduled {ids : List graph.Instance} {it : Iter graph.Instance} {v}
    (tail : Rest it ids) (fresh : Blank f)
    (read : f.offers.declaring.val[n.val]? = some v)
    (run : Facts.extend_loop2 it f g.levels g.next_identity g.names g.nodes g.rows g.links
      g.patterns g.bodies g.members s.levels s.order s.earlier s.start s.regions s.unused s.sites
      s.properties s.captures s.inferred s.excluded s.indexed s.module_reads 0#usize = .ok t) :
    ∃ w extra, t.offers.declaring.val[n.val]? = some w ∧ w.val = v.val ++ extra ∧
      Schedule g s n f ids t extra := by
  induction ids generalizing it f v with
  | nil =>
    rw [Facts.extend_loop2,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨v,[],read,(List.append_nil _).symm,.none _⟩
  | cons i ids ih =>
    obtain ⟨j,step,rest⟩ := more tail
    have old : ¬ i < 0#usize := by simp [UScalar.lt_equiv]
    rw [Facts.extend_loop2,step,bind_ok] at run
    simp only [uncurry_apply_pair,old,↓reduceIte,bind_ok] at run
    obtain ⟨x,one,run⟩ := returned run
    obtain ⟨y,two,run⟩ := returned run
    have h := Unpublished.census (o := f.offers) ⟨fresh,rfl⟩ one
    have before : x.offers.declaring.val[n.val]? = some v := by rwa [h.2]
    obtain ⟨a,u,localIds,body,get,atOwner,record⟩ := issued before two
    obtain ⟨w,extra,final,eq,history⟩ := ih rest (h.1.publish two) get run
    exact ⟨w,localIds ++ extra,final,by rw [eq,atOwner,List.append_assoc],.next body (.inr one) two record history⟩

end RustM4.Lookup.Census
