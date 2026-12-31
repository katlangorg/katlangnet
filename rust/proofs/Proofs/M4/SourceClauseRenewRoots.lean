import Proofs.M4.Iteration

/-! A clause that does not join leaves the modules that it completed. The
renewal first lists the root of every completed source whose closure
holds a module that the latest operation entered. The scan reads the
table once and keeps its order, so a root that two sources share is
listed twice. Unit zero, an absent handle, a source without a root and
a body without a level are answers here, not failures. The scan returns
for any graph, table and closures. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 modules.source

namespace SourceClauseRenewRoots

/-- Unit zero is the program, which has no source. -/
private theorem source_returns (m : Modules) (u : graph.Unit) :
    ∃ o, Modules.source m u = .ok o := by
  unfold Modules.source
  split
  · exact ⟨_,rfl⟩
  · exact ⟨_,bind_ok _ _⟩

/-- The latest operation entered no body without a level. -/
private theorem current_returns (s : scope.Scopes) (id : graph.Instance) :
    ∃ b, scope.Scopes.current s id = .ok b := by
  unfold scope.Scopes.current
  simp only [fetch,bind_ok]
  split
  · exact ⟨_,rfl⟩
  · split <;> exact ⟨_,rfl⟩

/-- A module that was entered does not end the walk. -/
private theorem used_rest (a : Analysis) {it : Iter graph.Unit} {us : List graph.Unit}
    (tail : Rest it us) (found : Bool) :
    ∃ b, materialization.used_loop it a found = .ok b := by
  induction us generalizing it found with
  | nil =>
    rw [materialization.used_loop,exhausted tail,bind_ok]
    exact ⟨found,rfl⟩
  | cons u us ih =>
    obtain ⟨j,step,next⟩ := more tail
    obtain ⟨o,read⟩ := source_returns a.modules u
    rw [materialization.used_loop,step,bind_ok]
    simp only [uncurry_apply_pair,read,bind_ok]
    cases o with
    | none => exact ih next found
    | some s =>
      cases root : s.root with
      | none => simpa only [root] using ih next found
      | some id =>
        obtain ⟨b,serial⟩ := current_returns a.scopes id
        simp only [root,serial,bind_ok]
        split
        · exact ih next true
        · exact ih next found

private theorem used_returns (a : Analysis) (units : Slice graph.Unit) :
    ∃ b, materialization.used a units = .ok b := by
  obtain ⟨b,run⟩ := used_rest a (rest_start units) false
  exact ⟨b,(bind_ok _ _).trans run⟩

private theorem unread {it : Iter Source} {xs : List Source} (tail : Rest it xs) :
    xs.length ≤ Usize.max := by
  have eq : it.slice.val.drop it.i = xs := tail
  have whole := it.slice.property
  rw [←eq,List.length_drop]
  omega

private abbrev scan (a : Analysis) (it : Iter Source) (roots : Vec graph.Instance) :=
  materialization.renew_loop0 it a.deferred a.clause a.admission a.document a.program
    a.root a.region a.prelude a.scopes a.facts a.meter a.map a.selection a.provisional
    a.structural a.modules.enabled a.modules.syntax_blocked a.modules.missing
    a.modules.cancelled a.modules.requests a.modules.sources a.modules.splices
    a.modules.deferred a.modules.aggregate a.modules.published a.withheld a.reports
    a.rewrites a.exposure roots

/-- Every unread source can add a root, so the list needs room for all of them. -/
private theorem scanned (a : Analysis) {keep : Source → Bool}
    (reads : ∀ s : Source, materialization.used a (alloc.vec.Vec.deref s.closure) = .ok (keep s))
    {it : Iter Source} {xs : List Source} (tail : Rest it xs) (v : Vec graph.Instance)
    (room : v.val.length + xs.length ≤ Usize.max) :
    ∃ w, scan a it v = .ok w ∧
      w.val = v.val ++ xs.filterMap (fun x => if x.completed && keep x then x.root else none) := by
  induction xs generalizing it v with
  | nil =>
    rw [scan,materialization.renew_loop0,exhausted tail,bind_ok]
    exact ⟨v,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,step,next⟩ := more tail
    have used := reads x
    simp only [List.length_cons] at room
    obtain ⟨w,run,eq⟩ := ih next v (by omega)
    rw [scan,materialization.renew_loop0,step,bind_ok]
    cases done : x.completed with
    | false => exact ⟨w,by simpa [done] using run,by simp [done,eq]⟩
    | true =>
      cases root : x.root with
      | none => exact ⟨w,by simpa [done,root] using run,by simp [root,eq]⟩
      | some id =>
        cases hit : keep x with
        | false =>
          rw [hit] at used
          exact ⟨w,by simpa [done,root,used] using run,by simp [hit,eq]⟩
        | true =>
          rw [hit] at used
          obtain ⟨v',pushed,grown⟩ := RustM2.push v id (by omega)
          obtain ⟨w,run,eq⟩ := ih next v' (by simp [grown]; omega)
          exact ⟨w,by simpa [done,root,used,pushed] using run,by simp [done,root,hit,eq,grown]⟩

end SourceClauseRenewRoots

open SourceClauseRenewRoots in
theorem source_clause_renew_roots (a : Analysis) {it : Iter Source} {xs : List Source}
    (tail : Rest it xs) :
    ∃ (roots : Vec graph.Instance) (keep : Source → Bool),
      materialization.renew_loop0 it a.deferred a.clause a.admission a.document a.program
        a.root a.region a.prelude a.scopes a.facts a.meter a.map a.selection a.provisional
        a.structural a.modules.enabled a.modules.syntax_blocked a.modules.missing
        a.modules.cancelled a.modules.requests a.modules.sources a.modules.splices
        a.modules.deferred a.modules.aggregate a.modules.published a.withheld a.reports
        a.rewrites a.exposure (alloc.vec.Vec.new graph.Instance) = .ok roots ∧
      (∀ s : Source, materialization.used a (alloc.vec.Vec.deref s.closure) = .ok (keep s)) ∧
      roots.val = xs.filterMap (fun x => if x.completed && keep x then x.root else none) := by
  choose keep reads using fun s : Source => used_returns a (alloc.vec.Vec.deref s.closure)
  obtain ⟨roots,run,eq⟩ := scanned a reads tail (alloc.vec.Vec.new graph.Instance)
    (by simpa using unread tail)
  exact ⟨roots,keep,run,reads,by simpa using eq⟩

end RustM4.Clauses
