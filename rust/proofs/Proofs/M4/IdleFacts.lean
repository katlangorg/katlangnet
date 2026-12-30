import Proofs.M4.IdlePublish
import Proofs.M4.IdleArrays
import Proofs.M4.PreludeScope

/-! Enter the real structure solver with only prelude levels.
The initial arrays cover the whole acquired graph. No source body
can add offers through the empty scheduling order. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel Ownership SourceImage RustM2

variable {g : graph.Graph} {p : prelude.Prelude} {s : scope.Scopes}
  {base math : graph.Algorithm} {ops : Slice prelude.Operation}
  {f : «structure».Facts}

theorem fresh (init : «structure».Facts.empty p = .ok f) :
    f.prelude = p ∧ f.summaries.val = [] ∧ f.references.val = [] ∧ f.offers.declaring.val = [] := by
  simp only [«structure».Facts.empty,«structure».opens.Offers.new,scope.Index.new,
    catalog.Catalog.new,bind_ok] at init
  cases Result.ok_injective init
  exact ⟨rfl,rfl,rfl,rfl⟩

structure Initialized (g : graph.Graph) (v : «structure».Facts) : Prop where
  size : v.summaries.val.length = g.bodies.val.length
  empty : Blank v.summaries
  references : v.references.val = List.replicate g.nodes.val.length unseen
  unsettled : v.settled = false

theorem extended_plain (cat : Catalogue g p ops) (data : Outer g p base math)
    (init : Ambient s g p base math)
    (opens : ∀ a ∈ g.bodies.val, a.opens.val < g.rows.val.length)
    (start : «structure».Facts.empty p = .ok f) :
    ∃ v, «structure».Facts.extend f g s = .ok v ∧ Initialized g v ∧ v.spreads = false := by
  obtain ⟨top,group⟩ := namespaces_public cat data
  have quietGraph := quiet top group data init opens
  obtain ⟨same,empty,refs,declared⟩ := fresh start
  have zero : alloc.vec.Vec.len f.summaries = 0#usize :=
    UScalar.eq_of_val_eq (by simp [empty])
  obtain ⟨v,placed,len,ok⟩ :=
    summaries quietGraph f.summaries (by simp [empty]) (by simp [Blank,empty])
  obtain ⟨w,positions,unseenAt⟩ := references g.nodes f.references (by simp [refs])
  obtain ⟨o,created,room⟩ := offer_table g declared
  let before := {f with summaries := v, references := w, settled := false, offers := o}
  obtain ⟨next,last,first,second,_⟩ := publish_both (f := before) top group init data room
  have done : Rest ⟨alloc.vec.Vec.deref s.order,0⟩ [] := by simp [Rest,init.order]
  have plain : f.spreads = false := by
    simp only [«structure».Facts.empty,«structure».opens.Offers.new,scope.Index.new,
      catalog.Catalog.new,bind_ok] at start
    cases Result.ok_injective start
    rfl
  refine ⟨{before with offers := last},?_,⟨len,ok,?_,rfl⟩,plain⟩
  · subst p
    unfold before at first second ⊢
    simp only [«structure».Facts.extend,placed,bind_ok,uncurry_apply_pair,positions,created,
      zero,ite_true,first,second,core.slice.Slice.iter]
    rw [«structure».Facts.extend_loop2,exhausted done,bind_ok]
    rfl
  change w.val = _
  simpa [refs] using unseenAt

theorem extended (cat : Catalogue g p ops) (data : Outer g p base math)
    (init : Ambient s g p base math)
    (opens : ∀ a ∈ g.bodies.val, a.opens.val < g.rows.val.length)
    (start : «structure».Facts.empty p = .ok f) :
    ∃ v, «structure».Facts.extend f g s = .ok v ∧ Initialized g v := by
  obtain ⟨v,run,ok,_⟩ := extended_plain cat data init opens start
  exact ⟨v,run,ok⟩

theorem plain (cat : Catalogue g p ops) (data : Outer g p base math)
    (opens : ∀ a ∈ g.bodies.val, a.opens.val < g.rows.val.length)
    (entry : scope.build g p none = .ok s) (start : «structure».Facts.empty p = .ok f)
    {v} (run : «structure».Facts.extend f g s = .ok v) : v.spreads = false := by
  obtain ⟨_,call,init,_⟩ := no_input data
  cases Result.ok_injective (call.symm.trans entry)
  obtain ⟨_,step,_,no⟩ := extended_plain cat data init opens start
  cases Result.ok_injective (step.symm.trans run)
  exact no

theorem build (cat : Catalogue g p ops) (data : Outer g p base math)
    (opens : ∀ a ∈ g.bodies.val, a.opens.val < g.rows.val.length)
    (entry : scope.build g p none = .ok s) (start : «structure».Facts.empty p = .ok f) :
    ∃ v, «structure».Facts.extend f g s = .ok v ∧ Initialized g v := by
  obtain ⟨_,call,init,_⟩ := no_input data
  cases Result.ok_injective (call.symm.trans entry)
  exact extended cat data init opens start

end RustM4.Configured.Idle
