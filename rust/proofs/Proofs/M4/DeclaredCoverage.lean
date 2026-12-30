import Proofs.M4.DeclaredWalk
import Proofs.M4.SearchOffers

/-! Read back a declaration at its publication point. A later census
can add the first public declaration for another body, but cannot
alter a post for the body just visited. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership «structure»

variable {g : graph.Graph} {s : scope.Scopes} {f t x : Facts} {id : graph.Instance}
  {n : graph.Name} {m : graph.Member} {os ids : List graph.Instance}

private theorem prepare (ok : Aligned f.offered)
    (action : f = x ∨ Facts.census f g s id = .ok x) : Additions g id f x := by
  rcases action with rfl | run
  · exact .still ok rfl
  exact additions ok run

theorem Schedule.entries (h : Schedule g s n f os t ids) (ok : Aligned f.offered) :
    ∀ i j k, (Entry f.offered i j k → Entry t.offered i j k) ∧
      (Entry t.offered i j k → Entry f.offered i j k ∨ i ∈ os ∧ LocatedMember g i j k) := by
  induction h with
  | none => exact fun _ _ _ => ⟨fun e => e,Or.inl⟩
  | next _ action save _ _ ih =>
    have step := (prepare ok action).keep (fixed_offers save)
    intro i j k
    obtain ⟨keep,more⟩ := ih step.table i j k
    refine ⟨fun e => keep (step.kept i j k e),?_⟩
    intro e
    rcases more e with seen | ⟨later,slot⟩
    · rcases step.read _ _ _ seen with old | ⟨rfl,slot⟩
      · exact .inl old
      exact .inr ⟨List.mem_cons_self,slot⟩
    exact .inr ⟨List.mem_cons_of_mem _ later,slot⟩

private theorem earlier (h : Shown g s t id n (some m))
    (same : ∀ k, Entry t.offered id n k ↔ Entry x.offered id n k) :
    Shown g s x id n (some m) := by
  cases h with
  | first hit read pub => exact .first hit read pub
  | later hit read priv other =>
    exact .later hit read priv fun k => (other k).trans (same k)

theorem Schedule.includes (h : Schedule g s n f os t ids) (ok : Aligned f.offered)
    (index : Aligned s.properties) (once : os.Nodup) (present : id ∈ os)
    (slot : LocatedMember g id n m) (shown : Shown g s t id n (some m)) : id ∈ ids := by
  induction h with
  | none => contradiction
  | @next i a _ x y _ _ _ _ body action save written tail ih =>
    have step := prepare ok action
    have same := fixed_offers save
    have valid : Aligned y.offered := by rw [same]; exact step.table
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp once
    rcases List.mem_cons.mp present with eq | later
    · subst id
      have old : Shown g s x i n (some m) := by
        apply earlier shown
        intro k
        rw [←same]
        obtain ⟨keep,more⟩ := tail.entries valid i n k
        exact ⟨fun e => (more e).resolve_right (fun added => fresh added.1),keep⟩
      obtain ⟨⟨p,read,label⟩,b,get,mem⟩ := slot
      cases Option.some.inj (body.symm.trans get)
      exact List.mem_append.mpr (.inl ((written.mem i).mpr
        ⟨rfl,m,mem,p,read,label,old.run index step.table⟩))
    exact List.mem_append.mpr (.inr (ih valid rest later shown))

end RustM4.Lookup.Census
