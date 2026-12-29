import Proofs.M4.RootInspect
import Proofs.M4.ScopeNew
import Proofs.M4.CaptureIndex

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel Access.Root

variable {root : graph.Instance} {s t : scope.Scopes} {g : graph.Graph}

theorem RootIndex.extended (h : RootIndex s root) (ok : scope.Scopes.extend s g = .ok t) :
    RootIndex t root := by
  obtain ⟨levels,build,size⟩ := new_levels g s rfl
  simp only [scope.Scopes.extend,build,padded,bind_ok,uncurry_apply_pair] at ok
  obtain ⟨_,_,ok⟩ := returned ok
  obtain ⟨_,_,ok⟩ := returned ok
  cases Result.ok_injective ok
  obtain ⟨l,atId,kind⟩ := h.level
  refine ⟨⟨h.head,l,?_,kind⟩,h.index⟩
  change levels.val[root.val]? = some l
  rw [size,List.getElem?_append_left (List.getElem?_eq_some_iff.mp atId).choose]
  exact atId

def SameLevels (s t : scope.Scopes) :=
  t.order = s.order ∧ t.levels = s.levels ∧ (Aligned s.captures → Aligned t.captures)

theorem SameLevels.chain {u : scope.Scopes} (a : SameLevels s t) (b : SameLevels t u) :
    SameLevels s u :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,fun h => b.2.2 (a.2.2 h)⟩

private theorem pattern_kept (s : scope.Scopes) (id : graph.Patterns) (p : graph.Pattern) :
    Returns (SameLevels s) (scope.Scopes.register_pattern s id p) := by
  unfold scope.Scopes.register_pattern
  cases p.kind <;> try exact Deferred.final ⟨rfl,rfl,fun h => h⟩
  intro t call
  obtain ⟨⟨_,_⟩,put,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨rfl,rfl,fun h => h.inserted put⟩

theorem signature_kept (g : graph.Graph) (id : graph.Patterns) :
    ∀ s w, Returns (SameLevels s)
      (scope.Scopes.register_signature_loop g s id w) := by
  apply scope.Scopes.register_signature_loop.fixpoint_induct g id
    (motive := fun loop => ∀ s w, Returns (SameLevels s) (loop s w))
  · frame_admissible
  · intro loop ih s w u run
    dsimp only at run
    obtain ⟨⟨o,w'⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨rfl,rfl,fun h => h⟩
    | some p =>
      obtain ⟨t,put,run⟩ := returned run
      have first := pattern_kept s id p t put
      have rest := ih t w' u run
      exact first.chain rest

private theorem index_kept (root : graph.Instance) (g : graph.Graph) :
    ∀ s i, RootIndex s root → Returns (fun p => RootIndex (Deferred.after p) root)
      (scope.Scopes.complete_loop s g i) := by
  apply scope.Scopes.complete_loop.fixpoint_induct g
    (motive := fun loop => ∀ s i, RootIndex s root →
      Returns (fun p => RootIndex (Deferred.after p) root) (loop s i))
  · frame_admissible
  · intro loop ih s i h out run
    dsimp only at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      obtain ⟨a,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨o,_⟩,_,run⟩ := returned run
      obtain ⟨t,put,run⟩ := returned run
      obtain ⟨j,_,run⟩ := returned run
      refine ih t j ?_ _ run
      rcases o with _|(_|_)
      · cases Result.ok_injective put; exact h.same rfl rfl rfl
      · simp only [Bool.false_eq_true,ite_false,scope.Scopes.register_signature] at put
        obtain ⟨w,_,put⟩ := returned put
        have same := signature_kept g _ _ w _ put
        exact ⟨⟨by rw [same.1];exact h.head,by rw [same.2.1];exact h.level⟩,same.2.2 h.index⟩
      · cases Result.ok_injective put; exact h.same rfl rfl rfl

theorem RootIndex.completed (h : RootIndex s root) (ok : scope.Scopes.complete s g = .ok t) :
    RootIndex t root := by
  unfold scope.Scopes.complete at ok
  obtain ⟨u,extend,ok⟩ := returned ok
  obtain ⟨p,done,ok⟩ := returned ok
  have indexed := index_kept root g u _ (h.extended extend) p done
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := p
  cases Result.ok_injective ok
  exact indexed

end RustM4.Ownership
