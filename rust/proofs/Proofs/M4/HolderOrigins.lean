import Proofs.M4.HolderSites

/-! Initial scope placement is a consequence of the actual traversal.
The three inspection flags on a pending scope have no bearing on the
lexical parent, the writer or the site of any block. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel Ownership

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
    {entry : Option graph.Instance}

structure Roots (g : graph.Graph) (p : prelude.Prelude) (entry : Option graph.Instance) : Prop where
  prelude : ¬Holder g p.owner.val
  math : ¬Holder g p.math.val
  root : ∀ i, entry = some i → ¬Holder g i.val

private def link (l : scope.Level) := (l.ingress,l.parent)

private theorem inspected {xs ys} (same : List.Forall₂ (fun old now : scope.Level =>
    now = {old with
      reaches := now.reaches
      opens_module := now.opens_module
      fixed_list := now.fixed_list}) xs ys) : ys.map link = xs.map link := by
  induction same with
  | nil => rfl
  | cons head _ ih => rw [List.map_cons,List.map_cons,ih,head]; rfl

theorem origins (data : Addresses g) (roots : Roots g p entry)
    (source : Completion.ScopeOrigins g p entry s) : Good g s s.levels.val := by
  obtain ⟨_,_,u,t,_,start,_,_,_,history,_,_,_,_,sites,_,_,flags⟩ := source
  have ready := initial start roots.prelude roots.math
  have reached : Good g t t.levels.val := by
    cases entry with
    | none =>
      change t = u at history
      rw [history]
      exact ready
    | some i =>
      obtain ⟨a,_,events⟩ := history
      suffices ok : Active g u (firstTask p i a) from (path data ok events).1
      refine ⟨ready,?_⟩
      intro j hit
      simp only [firstTask,List.mem_singleton] at hit
      subst j
      exact ⟨roots.root i rfl,fun _ h => by cases h⟩
  intro i l get
  have same := congrArg (fun ls : List (Option scope.Ingress × Option graph.Instance) => ls[i]?) (inspected flags)
  simp only [List.getElem?_map,get,Option.map_some] at same
  obtain ⟨prior,read,eq⟩ := Option.map_eq_some_iff.mp same.symm
  have old := reached _ _ read
  have atI : l.ingress = prior.ingress := congrArg Prod.fst eq.symm
  have up : l.parent = prior.parent := congrArg Prod.snd eq.symm
  rw [atI,up]
  simpa only [Valid,Site,sites] using old

def Authors (g : graph.Graph) : Prop :=
  ∀ i p, Writer g i p → p.val < g.bodies.val.length ∧ ¬Holder g p.val ∧ ∀ q, Writer g i q → q = p

theorem hoisting (ok : Good g s s.levels.val) (authors : Authors g) : Hoisting g s := by
  refine ⟨authors,fun i l read => (ok i l read).1,fun i l read => (ok i l read).2.1,?_⟩
  intro i b l j site get read normal kind stored
  obtain ⟨p,edge,q,hit,rfl,writer⟩ := (ok _ _ read).2.2 _ kind _ get normal
  rw [hit,Option.join_some] at stored
  cases Option.some.inj stored
  rcases writer with direct | held
  · exact .inl (by rw [direct,edge])
  exact .inr ⟨_,edge,held⟩

theorem located (data : Addresses g) (roots : Roots g p entry) (authors : Authors g)
    (bound : Traversable g p entry) (call : scope.build g p entry = .ok s) :
    Hoisting g s := hoisting (origins data roots (built_table bound call).2.1) authors

end RustM4.Access.Placement
