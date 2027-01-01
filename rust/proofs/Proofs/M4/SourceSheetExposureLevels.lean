import Proofs.M4.SourceSheetExposureShape

/-! From the lexical scope order to the physical parent of the written
body. Completing a signature does not introduce a deferred region.
The holder pass cannot redirect any of the three levels on this path. -/

namespace RustM4.Sheet.SourceSheetExposure

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open Ownership Access.Root

variable {g h : graph.Graph} {s u : scope.Scopes}

private def Fixed (s u : scope.Scopes) : Prop := u.order = s.order ∧ u.regions = s.regions

private theorem names (g : graph.Graph) (id : graph.Patterns) :
    ∀ s w, Returns (Fixed s) (scope.Scopes.register_signature_loop g s id w) := by
  apply scope.Scopes.register_signature_loop.fixpoint_induct g id
    (motive := fun loop => ∀ s w, Returns (Fixed s) (loop s w))
  · frame_admissible
  · intro loop ih s w t call
    dsimp only at call
    obtain ⟨⟨o,w'⟩,_,call⟩ := returned call
    cases o with
    | none => cases Result.ok_injective call; exact ⟨rfl,rfl⟩
    | some q =>
      obtain ⟨v,put,call⟩ := returned call
      have kept := ih v w' t call
      unfold scope.Scopes.register_pattern at put
      split at put
      · obtain ⟨⟨_,_⟩,_,put⟩ := returned put
        cases Result.ok_injective put
        exact kept
      all_goals cases Result.ok_injective put; exact kept

private theorem heads (g : graph.Graph) :
    ∀ s i, Returns (fun p => Fixed s (Deferred.after p)) (scope.Scopes.complete_loop s g i) := by
  apply scope.Scopes.complete_loop.fixpoint_induct g
    (motive := fun loop => ∀ s i, Returns (fun p => Fixed s (Deferred.after p)) (loop s i))
  · frame_admissible
  · intro loop ih s i t call
    dsimp only at call
    obtain ⟨o,_,call⟩ := returned call
    cases o with
    | none => cases Result.ok_injective call; exact ⟨rfl,rfl⟩
    | some id =>
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      obtain ⟨⟨o,_⟩,_,call⟩ := returned call
      obtain ⟨v,put,call⟩ := returned call
      obtain ⟨j,_,call⟩ := returned call
      have last := ih v j t call
      rcases o with _|(_|_)
      · cases Result.ok_injective put; exact last
      · simp only [Bool.false_eq_true,ite_false,scope.Scopes.register_signature] at put
        obtain ⟨w,_,put⟩ := returned put
        have first := names g _ _ w _ put
        exact ⟨last.1.trans first.1,last.2.trans first.2⟩
      · cases Result.ok_injective put; exact last

theorem completed (call : scope.Scopes.complete s g = .ok u) :
    u.order = s.order ∧ u.regions = s.regions := by
  unfold scope.Scopes.complete at call
  obtain ⟨t,extend,call⟩ := returned call
  obtain ⟨out,run,call⟩ := returned call
  have kept := heads g t _ out run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := out
  cases Result.ok_injective call
  obtain ⟨_,pad,_⟩ := new_levels g s rfl
  simp only [scope.Scopes.extend,pad,padded,bind_ok,uncurry_apply_pair] at extend
  obtain ⟨_,_,extend⟩ := returned extend
  obtain ⟨_,_,extend⟩ := returned extend
  cases Result.ok_injective extend
  exact kept

theorem stands {i j e} (call : scope.Scopes.complete s g = .ok u) (level : Stands s i j e) :
    Stands u i j e := by
  obtain ⟨l,at_,up,way⟩ := level
  rw [Stands,completed_levels call,List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]
  exact ⟨l,at_,up,way⟩

theorem unchanged {i : Nat} {x} (stable : Access.Placement.Stable g h)
    (read : g.bodies.val[i]? = some x) (whole : x.assignment = none) :
    ∃ y, h.bodies.val[i]? = some y ∧ y.assignment = none ∧ y.properties = x.properties := by
  have eq := congrArg (fun xs : List graph.Algorithm => xs[i]?) stable.fields
  simp only [List.getElem?_map,read,Option.map_some] at eq
  obtain ⟨y,at_,same⟩ := Option.map_eq_some_iff.mp eq
  have props := congrArg graph.Algorithm.properties same
  exact ⟨y,at_,(congrArg graph.Algorithm.assignment same).trans whole,props⟩

open Access in
private theorem ordinary_link {i : graph.Instance} {x l} (read : g.bodies.val[i.val]? = some x)
    (whole : x.assignment = none) (at_ : s.levels.val[i.val]? = some l) :
    (physical g s)[i.val]? = some (placed s x l) := by
  have stay (ls : List Level) (ps : List graph.Property) :
      (ps.foldl (owned g) ls)[i.val]? = ls[i.val]? := by
    induction ps generalizing ls with
    | nil => rfl
    | cons p ps ih =>
      rw [List.foldl_cons,ih]
      by_cases eq : p.body.val = i.val
      · simp [owned,eq,read,whole]
      unfold owned
      split
      · exact List.getElem?_set_ne eq
      · rfl
  rw [physical,stay,specified,List.getElem?_zipWith,read,at_]

open Access in
theorem outside {i top : graph.Instance} {m : graph.Member} {x y z}
    (root : g.bodies.val[(0#usize : Usize).val]? = some x) (main : x.assignment = none)
    (body : g.bodies.val[i.val]? = some y) (own : y.assignment = none)
    (above : g.bodies.val[top.val]? = some z) (free : z.assignment = none)
    (first : Stands s 0#usize top .Root) (second : Stands s i 0#usize (.Member m))
    (endAt : ∃ l, s.levels.val[top.val]? = some l ∧ l.parent = none ∧ l.ingress = some .Prelude)
    (ne : i ≠ 0#usize)
    (f : exposure.Flow) (links : f.levels.links.val = physical g s) (k : graph.Name) :
    exposure.settle.Flow.accepts f (.Outside i) ⟨k,i⟩ = .ok false := by
  obtain ⟨l0,zero,up,how⟩ := first
  obtain ⟨l1,child,back,gate⟩ := second
  obtain ⟨l2,outer,stop,way⟩ := endAt
  have diff : top ≠ i := by
    rintro rfl
    cases Option.some.inj (outer.symm.trans child)
    cases way.symm.trans gate
  have one : f.levels.links.val[(0#usize : Usize).val]? = some ⟨some top,false⟩ := by
    rw [links,ordinary_link (i := 0#usize) root main zero]
    simp [placed,lexicalParent,how,up]
  have two : f.levels.links.val[top.val]? = some ⟨none,false⟩ := by
    rw [links,ordinary_link (i := top) above free outer]
    simp [placed,lexicalParent,way,stop]
  have three : f.levels.links.val[i.val]? = some ⟨some 0#usize,false⟩ := by
    rw [links,ordinary_link (i := i) body own child]
    simp [placed,lexicalParent,gate,back]
  have path : Valid f.levels (some 0#usize) [some 0#usize,some top] :=
    ⟨.next one (.next two .endAt),by simp; scalar_tac⟩
  obtain ⟨depth,run,eq⟩ := Access.depth path i
  have empty : depth = none := by simpa [distance,ne.symm,diff] using eq
  simp [exposure.settle.Flow.accepts,exposure.levels.Levels.parent,fetch,three,run,empty]

end RustM4.Sheet.SourceSheetExposure
