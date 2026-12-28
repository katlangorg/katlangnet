import Proofs.M4.Network

/-! Saving deferred requirements moves four lists out of each selected
set. The hierarchy and the work meter observed by the caller survive
both the owner pass and the extra visits to assignment holders. -/

namespace RustM4.Access.Saved

open Aeneas.Std katlang_kernel RustM2

abbrev Store := Vec (Option exposure.published.Needs)

def observed (f : Flow) := (f.levels,f.clock)

variable {f t : Flow} {g : graph.Graph} {s : scope.Scopes}

theorem taken {i v} (h : exposure.published.Flow.taken f i = .ok (v,t)) :
    observed t = observed f := by
  rw [exposure.published.Flow.taken] at h
  obtain ⟨⟨_,_⟩,_,h⟩ := returned h
  obtain ⟨⟨o,_⟩,_,h⟩ := returned h
  cases o <;> cases Result.ok_injective h <;> rfl

theorem keep {i v w} (h : exposure.published.Flow.keep f i v = .ok (t,w)) :
    observed t = observed f := by
  rw [exposure.published.Flow.keep] at h
  obtain ⟨_,_,h⟩ := returned h
  obtain ⟨⟨_,_⟩,a,h⟩ := returned h
  obtain ⟨⟨_,_⟩,b,h⟩ := returned h
  obtain ⟨⟨_,_⟩,c,h⟩ := returned h
  obtain ⟨⟨_,_⟩,d,h⟩ := returned h
  obtain ⟨⟨o,_⟩,_,h⟩ := returned h
  have eq := (taken d).trans ((taken c).trans ((taken b).trans (taken a)))
  cases o <;> cases Result.ok_injective h <;> exact eq

def helpers (g : graph.Graph) (it : Iter graph.Member) (f : Flow) (v : Store) :=
  exposure.published.Flow.save_loop1_loop0 it f g.levels g.next_identity g.names g.nodes g.rows
    g.links g.patterns g.bodies g.members v

theorem holders {it : Iter graph.Member} {ms v w}
    (tail : Rest it ms) (h : helpers g it f v = .ok (t,w)) : observed t = observed f := by
  induction ms generalizing it f v with
  | nil =>
    rw [helpers,exposure.published.Flow.save_loop1_loop0,exhausted tail,bind_ok] at h
    cases Result.ok_injective h
    rfl
  | cons m ms ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [helpers,exposure.published.Flow.save_loop1_loop0,get,bind_ok] at h
    obtain ⟨_,_,h⟩ := returned h
    obtain ⟨a,_,h⟩ := returned h
    cases ad : a.assignment with
    | none =>
      simp [ad] at h
      exact ih rest h
    | some q =>
      cases q with
      | Projection | Helper =>
        simp [ad] at h
        exact ih rest h
      | Holder =>
        simp only [ad,bind_ok] at h
        obtain ⟨⟨_,_⟩,_,h⟩ := returned h
        obtain ⟨⟨_,_⟩,kept,h⟩ := returned h
        exact (ih rest h).trans (keep kept)

def main (g : graph.Graph) (it : Iter graph.Instance) (f : Flow) (v : Store) :=
  exposure.published.Flow.save_loop1 it f g.levels g.next_identity g.names g.nodes g.rows
    g.links g.patterns g.bodies g.members v

theorem owners {it : Iter graph.Instance} {ids v w}
    (tail : Rest it ids) (h : main g it f v = .ok (w,t)) : observed t = observed f := by
  induction ids generalizing it f v with
  | nil =>
    rw [main,exposure.published.Flow.save_loop1,exhausted tail,bind_ok] at h
    cases Result.ok_injective h
    rfl
  | cons i ids ih =>
    obtain ⟨j,get,rest⟩ := more tail
    rw [main,exposure.published.Flow.save_loop1,get,bind_ok] at h
    obtain ⟨⟨_,_⟩,_,h⟩ := returned h
    obtain ⟨⟨f',_⟩,kept,h⟩ := returned h
    obtain ⟨a,_,h⟩ := returned h
    simp only [core.slice.Slice.iter,bind_ok] at h
    obtain ⟨⟨_,_⟩,nested,h⟩ := returned h
    have rows : Rest ⟨alloc.vec.Vec.deref a.properties,0⟩ a.properties.val := by simp [Rest]
    exact (ih rest h).trans ((holders (g := g) (f := f') rows nested).trans (keep kept))

theorem save {v w} (run : exposure.published.Flow.save f g s v = .ok (w,t)) :
    t.levels = f.levels ∧ t.clock = f.clock := by
  rw [exposure.published.Flow.save] at run
  obtain ⟨⟨l,i,n,ns,rs,cs,ps,bs,ms,_⟩,_,run⟩ := returned run
  simp only [core.slice.Slice.iter,bind_ok] at run
  have order : Rest ⟨alloc.vec.Vec.deref s.order,0⟩ s.order.val := by simp [Rest]
  exact Prod.mk.inj (owners (g := ⟨l,i,n,ns,rs,cs,ps,bs,ms⟩) (f := f) (t := t) order run)

end RustM4.Access.Saved
