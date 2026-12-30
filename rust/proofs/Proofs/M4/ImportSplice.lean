import Proofs.M4.DiscoverAcquire
import Proofs.M4.SpliceSite

/-! A splice preserves graph capacity. Its receipt extends the acquisition
history with the same unit that supplied the installed root. The cache
bit is justified by the preceding receipts for that unit. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel modules.acquire

variable {l k : Loader} {r : Request} {u : graph.Unit} {cached : Bool}
    {g h base : graph.Graph} {s : modules.source.Source} {id : graph.Instance}
    {rs : List Resource} {units : List graph.Unit}

theorem splice_site (literal : FromLiteral rs g r.literal.node s)
    (which : ∀ m, r.literal.holder = some m ↔ Holds g r.literal.node m) :
    AtSite g r.literal.node r.literal.holder := by
  cases atHolder : r.literal.holder with
  | none =>
    obtain ⟨_,_,⟨_,_,_,_,_,_,_,_,_,_,_,_,read,_⟩,_⟩ := literal
    exact (List.getElem?_eq_some_iff.mp read).choose
  | some m =>
    obtain ⟨_,_,_,_,_,read,_⟩ := (which m).mp atHolder
    exact (List.getElem?_eq_some_iff.mp read).choose

theorem Capacity.splice {n : Nat} {node holder} (ok : Capacity g n)
    (step : Replacement g h node holder id) : Capacity h n := by
  obtain ⟨⟨index,count,space⟩,links⟩ := ok
  cases holder with
  | none =>
    obtain ⟨_,nodes,_,rfl,eq⟩ := step
    refine ⟨⟨index,count,space.words,?_,space.rows,space.patterns,space.members,
      space.bodies,space.identities⟩,links⟩
    simpa [eq] using space.nodes
  | some m =>
    obtain ⟨_,members,_,rfl,eq⟩ := step
    refine ⟨⟨index,?_,space.words,space.nodes,space.rows,space.patterns,?_,
      space.bodies,space.identities⟩,links⟩
    · intro i a read
      simpa [eq] using count i a read
    simpa [eq] using space.members

theorem Files.splice {cap profile}
    (prior : Files rs cap profile base l.state g units)
    (atUnit : Recorded l.state u s) (root : s.root = some id)
    (literal : FromLiteral rs g r.literal.node s)
    (which : ∀ m, r.literal.holder = some m ↔ Holds g r.literal.node m)
    (earlier : cached = true ↔ ∃ e ∈ l.state.splices.val, e.unit = u)
    (complete : cached = true → s.completed = true)
    (receipt : Receipt l k r u cached)
    (step : Replacement g h r.literal.node r.literal.holder id) :
    Files rs cap profile base k.state h units := by
  obtain ⟨splices,rfl,log⟩ := receipt
  have names : h.names = g.names := by
    cases dest : r.literal.holder <;> rw [dest] at step <;>
      obtain ⟨_,_,_,rfl,_⟩ := step <;> rfl
  have later : Extends l.state {l.state with splices} :=
    ⟨fun _ _ entry _ => ⟨_,entry,.refl _⟩,fun _ hit => hit⟩
  have placed := prior.rooted u s atUnit (by simp [root])
  refine ⟨?_,prior.requests,?_,prior.rooted,prior.unique⟩
  · change History rs _ base h units splices.val
    rw [log]
    exact .splice (later.history prior.history) placed earlier
      ⟨s,id,r.literal.holder,atUnit,root,literal,which,step,complete⟩
  intro t hit
  apply parsed_later (prior.parsed t hit) _ rfl rfl rfl
  rw [names]
  exact fun _ _ h => h

end RustM4.SourceImage.Imported
