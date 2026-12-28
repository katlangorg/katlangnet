import Proofs.M4.Classify
import Proofs.M4.Outlook

namespace RustM4.Support

open Aeneas.Std katlang_kernel RustM2

variable {h : Table} {d : Domain} {decode : Decode}
variable {sys : signature.System} {ready : Ready} {env : scope.Scopes}

abbrev started (s : Reading) : Reading :=
  {s with classifications := core.num.Usize.saturating_add s.classifications 1#usize, consulted := none}

/-- The decomposition into active SCCs and semantics of one simultaneous
component. Neither the safety of the iteration nor the soundness of
partial-vector pruning is a premise. -/
structure Components (h : Table) (d : Domain) (sys : signature.System) (env : scope.Scopes)
    (ready : Ready) (decode : Decode) : Prop where
  slots : ∀ {g s}, ready g s → space s d.links.val
  data : ∀ {g s u} {a : Assignment}, ready g s →
    a.values.val.length = d.links.val.length → Marked s u d.links.val a.values.val →
    ready g (started u) ∧ Sized d u ∧
    ∃ p atKey, signature.components.Domain.groups d sys (alloc.vec.Vec.deref u.classes) false =
        .ok p ∧ Ownership.Aligned p.owners ∧ Located p atKey ∧
      Schedule sys d u atKey 0 [] p.groups.val ∧ PerGroup h d sys env ready decode a u atKey

theorem computed (components : Components h d sys env ready decode) (order : KeyOrder h d)
    (room : d.links.val.length + 2 ≤ Usize.max) :
    Computes (stateView h d decode ready) d env sys := by
  refine ⟨room,order.distinct,components.slots,?_⟩
  intro g s u a m start size mark _
  obtain ⟨beginAt,fits,p,atKey,call,index,home,sched,walk⟩ := components.data start size mark
  let it : Cursor Block := ⟨⟨alloc.vec.Vec.deref p.groups,0⟩,0#usize⟩
  have empty : Sweep h d decode a u (started u) [] :=
    ⟨⟨fits.valid,fits.slots⟩,by simp,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩,by simp [Resolved],
      by simp [Present]⟩
  obtain ⟨t,z,clock,run,final⟩ := classify_loop (it := it) (xs := p.groups.val) index home
    walk order mark.fresh beginAt empty (by simp [it,Rest])
    (by simp [it]) (by simpa [it] using sched) m
  refine ⟨t,z,clock,?_,fun clear => ?_⟩
  · simpa [signature.rounds.Reading.classify,lift,call,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,it,started] using run
  obtain ⟨valid,bounds,rest⟩ := final clear
  exact ⟨valid,fun k mem => bounds k (order.inside k mem),rest⟩

end RustM4.Support
