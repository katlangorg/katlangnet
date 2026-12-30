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

private def Intact (s t : scope.Scopes) : Prop := SameLevels s t ∧ t.sites = s.sites ∧
  t.properties = s.properties ∧ t.inferred = s.inferred ∧ t.excluded = s.excluded

private theorem Intact.thenStep {u : scope.Scopes} (a : Intact s t) (b : Intact t u) : Intact s u :=
  ⟨a.1.chain b.1,b.2.1.trans a.2.1,b.2.2.1.trans a.2.2.1,
    b.2.2.2.1.trans a.2.2.2.1,b.2.2.2.2.trans a.2.2.2.2⟩

private theorem pattern_kept (s : scope.Scopes) (id : graph.Patterns) (p : graph.Pattern) :
    Returns (Intact s) (scope.Scopes.register_pattern s id p) := by
  unfold scope.Scopes.register_pattern
  cases p.kind <;> try exact Deferred.final ⟨⟨rfl,rfl,fun h => h⟩,rfl,rfl,rfl,rfl⟩
  intro t call
  obtain ⟨⟨_,_⟩,put,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨⟨rfl,rfl,fun h => h.inserted put⟩,rfl,rfl,rfl,rfl⟩

private theorem signature_frame (g : graph.Graph) (id : graph.Patterns) :
    ∀ s w, Returns (Intact s)
      (scope.Scopes.register_signature_loop g s id w) := by
  apply scope.Scopes.register_signature_loop.fixpoint_induct g id
    (motive := fun loop => ∀ s w, Returns (Intact s) (loop s w))
  · frame_admissible
  · intro loop ih s w u run
    dsimp only at run
    obtain ⟨⟨o,w'⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨⟨rfl,rfl,fun h => h⟩,rfl,rfl,rfl,rfl⟩
    | some p =>
      obtain ⟨t,put,run⟩ := returned run
      have first := pattern_kept s id p t put
      have rest := ih t w' u run
      exact first.thenStep rest

theorem signature_kept (g : graph.Graph) (id : graph.Patterns) :
    ∀ s w, Returns (SameLevels s)
      (scope.Scopes.register_signature_loop g s id w) :=
  fun _ _ _ ok => (signature_frame g id _ _ _ ok).1

theorem signature_excluded (g : graph.Graph) (id : graph.Patterns) :
    ∀ (s : scope.Scopes) w, Returns (fun t => t.excluded = s.excluded)
      (scope.Scopes.register_signature_loop g s id w) :=
  fun _ _ _ ok => (signature_frame g id _ _ _ ok).2.2.2.2

private theorem index_kept (g : graph.Graph) :
    ∀ s i, Returns (fun p => Intact s (Deferred.after p))
      (scope.Scopes.complete_loop s g i) := by
  apply scope.Scopes.complete_loop.fixpoint_induct g
    (motive := fun loop => ∀ s i, Returns (fun p => Intact s (Deferred.after p)) (loop s i))
  · frame_admissible
  · intro loop ih s i out run
    dsimp only at run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact ⟨⟨rfl,rfl,fun x => x⟩,rfl,rfl,rfl,rfl⟩
    | some id =>
      obtain ⟨a,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨⟨o,_⟩,_,run⟩ := returned run
      obtain ⟨t,put,run⟩ := returned run
      obtain ⟨j,_,run⟩ := returned run
      refine Intact.thenStep (t := t) ?_ (ih t j _ run)
      rcases o with _|(_|_)
      · cases Result.ok_injective put; exact ⟨⟨rfl,rfl,fun x => x⟩,rfl,rfl,rfl,rfl⟩
      · simp only [Bool.false_eq_true,ite_false,scope.Scopes.register_signature] at put
        obtain ⟨w,_,put⟩ := returned put
        have same := signature_frame g _ _ w _ put
        exact ⟨⟨same.1.1,same.1.2.1,same.1.2.2⟩,same.2⟩
      · cases Result.ok_injective put; exact ⟨⟨rfl,rfl,fun x => x⟩,rfl,rfl,rfl,rfl⟩

private theorem completion_frame {s g t} (ok : scope.Scopes.complete s g = .ok t) :
    ∃ u, scope.Scopes.extend s g = .ok u ∧ Intact u t := by
  unfold scope.Scopes.complete at ok
  obtain ⟨u,extend,ok⟩ := returned ok
  obtain ⟨p,done,ok⟩ := returned ok
  have indexed := index_kept g u _ p done
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := p
  cases Result.ok_injective ok
  exact ⟨u,extend,indexed⟩

private theorem padding (ok : scope.Scopes.complete s g = .ok t) :
    t.levels.val = s.levels.val ++ List.replicate (g.bodies.val.length - s.levels.val.length) vacant ∧
    t.sites.val = s.sites.val ++ List.replicate (g.nodes.val.length - s.sites.val.length) none := by
  obtain ⟨u,extend,⟨_,same,_⟩,whereAt,_⟩ := completion_frame ok
  obtain ⟨levels,build,size⟩ := new_levels g s rfl
  obtain ⟨sites,init,whereIs⟩ := new_sites g s.sites
  simp only [scope.Scopes.extend,build,padded,init,bind_ok,uncurry_apply_pair] at extend
  obtain ⟨_,_,extend⟩ := returned extend
  cases Result.ok_injective extend
  rw [same,whereAt]
  exact ⟨size,whereIs⟩

theorem completed_levels (ok : scope.Scopes.complete s g = .ok t) :
    t.levels.val = s.levels.val ++ List.replicate (g.bodies.val.length - s.levels.val.length) vacant :=
  (padding ok).1

theorem completed_sites (ok : scope.Scopes.complete s g = .ok t) :
    t.sites.val = s.sites.val ++ List.replicate (g.nodes.val.length - s.sites.val.length) none :=
  (padding ok).2

theorem completed_indices (ok : scope.Scopes.complete s g = .ok t) :
    t.properties = s.properties ∧ t.inferred = s.inferred ∧ t.excluded = s.excluded ∧
    (Aligned s.captures → Aligned t.captures) := by
  obtain ⟨_,extend,⟨_,_,aligned⟩,_,members,names,reject⟩ := completion_frame ok
  obtain ⟨levels,build,_⟩ := new_levels g s rfl
  simp only [scope.Scopes.extend,build,padded,bind_ok,uncurry_apply_pair] at extend
  obtain ⟨_,_,extend⟩ := returned extend
  obtain ⟨_,_,extend⟩ := returned extend
  cases Result.ok_injective extend
  exact ⟨members,names,reject,aligned⟩

theorem RootIndex.completed (h : RootIndex s root) (ok : scope.Scopes.complete s g = .ok t) :
    RootIndex t root := by
  obtain ⟨_,extend,⟨order,levels,aligned⟩,_⟩ := completion_frame ok
  have earlier := h.extended extend
  exact ⟨⟨by rw [order]; exact earlier.head,by rw [levels]; exact earlier.level⟩,
    aligned earlier.index⟩

end RustM4.Ownership
