import Proofs.M4.SourceParserRoots
import Proofs.M4.SourceRawCarriers

/-! The parser can drop its own job for a declared body once the owning
scope holds the declaration, because the owner then leads to that body.
The write changes only the owner's slot, so every earlier path remains. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceBranches.Expansion

namespace SourceDeclarePaths

open RustM3 SourceBranches SourceDeclaredJobs

variable {a b : raw.Tree} {i k : raw.Body} {d : raw.Declaration} {j : Job}

/-- The owner keeps its opens and output and gains `d` after any
declarations it had. Every other handle reads as before. -/
private theorem slots (call : raw.Tree.declare a i d = .ok b) :
    ∃ s v w, b = {a with bodies := w} ∧ a.bodies.val[i.val]? = some s ∧
      w.val[i.val]? = some {s with declarations := v} ∧
      v.val = s.declarations.val ++ [d] ∧
      ∀ k : raw.Body, k ≠ i → w.val[k.val]? = a.bodies.val[k.val]? := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Scope)
      a.bodies.slice i = .ok (a.bodies.val[i.val]?,a.bodies.slice.set_opt i) := RustM3.update _ _
  simp only [raw.Tree.declare,lift,alloc.vec.Vec.deref_mut,access,bind_ok,
    uncurry_apply_pair] at call
  cases hit : a.bodies.val[i.val]? with
  | none => simp [hit] at call
  | some s =>
    rw [hit] at call
    obtain ⟨v,push,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨s,v,write a.bodies i {s with declarations := v},rfl,rfl,Arena.written hit _,
      Host.pushedAny push,fun k other =>
        Arena.untouched _ _ _ _ fun same => other (UScalar.eq_of_val_eq same)⟩

/-- Nodes, source rows, older declarations and the group table stay the
same, so every path of the earlier tree remains. -/
private theorem kept (call : raw.Tree.declare a i d = .ok b) (path : Contains a k j) :
    Contains b k j := by
  obtain ⟨_,_,_,rfl,old,new,add,others⟩ := slots call
  refine Contains.transport (a := a) (fun _ x get => ⟨x,get,List.Subset.refl _⟩)
    (fun m u get => ?_) path
  by_cases same : m = i
  · subst m
    cases Option.some.inj (old.symm.trans get)
    refine ⟨_,new,List.Subset.refl _,fun q mem => ⟨?_,List.Subset.refl _⟩⟩
    rw [add]
    exact List.mem_append_left _ mem
  exact ⟨u,(others m same).trans get,List.Subset.refl _,fun _ mem => ⟨mem,List.Subset.refl _⟩⟩

/-- A path from any body that `d` names is now a path from the owner. -/
private theorem through (call : raw.Tree.declare a i d = .ok b) (mem : j ∈ declared a [d])
    (path : Contains a k j) : Contains b k (.body i) := by
  have path := kept call path
  obtain ⟨_,_,_,rfl,_,new,add,_⟩ := slots call
  obtain ⟨x,hit,rfl⟩ := List.mem_map.mp mem
  rw [List.flatMap_cons,List.flatMap_nil,List.append_nil] at hit
  refine .member new ?_ hit path
  rw [add]
  exact List.mem_append_right _ List.mem_cons_self

end SourceDeclarePaths

open SourceDeclarePaths

/-- The owner takes over the roots that `d` contributed. It may hold its
first declaration only now, and then it covers itself. A family can name
no body or several, and `xs` may repeat any of them. -/
theorem source_declare_paths {a b : raw.Tree} {i : raw.Body} {d : raw.Declaration} {xs : List Job}
    (call : raw.Tree.declare a i d = .ok b) :
    b = {a with bodies := b.bodies} ∧
      (ParserJobs.Covers a (.body i :: (declared a [d] ++ xs)) →
        ParserJobs.Covers b (.body i :: xs)) := by
  obtain ⟨_,_,_,rfl,_,_,_,others⟩ := slots call
  refine ⟨rfl,fun prior k s get full => ?_⟩
  by_cases same : k = i
  · subst k
    exact ⟨_,List.mem_cons_self,.here⟩
  obtain ⟨j,mem,path⟩ := prior k s ((others k same).symm.trans get) full
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨_,List.mem_cons_self,kept call path⟩
  rcases List.mem_append.mp mem with mem | mem
  · exact ⟨_,List.mem_cons_self,through call mem path⟩
  exact ⟨j,List.mem_cons_of_mem _ mem,kept call path⟩

end RustM4.SourceAdmission
