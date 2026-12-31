import Proofs.M4.SourceScheduleLists
import Proofs.M4.SourceRegionRecord

/-! Propagate the physical list bounds from one successful record to
the next. The meter evidence is for the returned record operation
itself and includes allocation and work failures. -/

namespace RustM4.Configured.Schedule.Collection

open Aeneas.Std katlang_kernel RustM2 Structural Ownership HostRules HostRules.Regions

variable {g : graph.Graph} {s : Order} {r : Store} {p : Part} {m : Meter}
    {d : Diagram} {links : Aliases}

def Readable (g : graph.Graph) (d : Diagram) (p : Part) : Prop :=
  p ∈ d.nodes ∧ Structural.Below d p 300 ∧
    ∃ xs, Children g true p xs ∧ xs.length ≤ Usize.max

private theorem next (layout : Layout g .Evaluation d) (part : Readable g d p)
    (store : Places r) (members : Aligned s.members) (index : Aligned links)
    (account : Account g m) (room : r.lists.val.length < Usize.max)
    (cap : r.places.entries.val.length < Usize.max) :
    ∃ t w, admission.regions.Regions.record r g s links p m = .ok (t,w) ∧ Places t ∧
      t.places.entries.val.length ≤ r.places.entries.val.length + 1 ∧
      t.lists.val.length ≤ r.lists.val.length + 1 := by
  obtain ⟨here,depth,_,read,bound⟩ := part
  have filled := collect_names store members index account layout here depth read bound room
  rw [admission.regions.Regions.record.eq_def]
  let current := p
  cases p
  case Body i =>
    have data : ∃ a, graph.Graph.body g i = .ok a := by
      cases read with
      | body h _ _ => exact ⟨_,(Admit.body_iff ..).mpr h⟩
    obtain ⟨a,get⟩ := data
    cases stamp : a.module with
    | some id =>
      obtain ⟨t,run,ok,size,width⟩ := store.idle.write (.Body i) m cap
      refine ⟨t,m,?_,ok,size,width⟩
      simp only [get,bind_ok,stamp,core.option.Option.is_some,Option.isSome_some,
        ↓reduceIte,uncurry_apply_pair]
      exact run
    | none =>
      obtain ⟨_,_,w,step,pick⟩ := filled
      obtain ⟨t,run,ok,size,width⟩ := pick.write (.Body i) w cap
      refine ⟨t,w,?_,ok,size,width⟩
      simp only [get,bind_ok,stamp,core.option.Option.is_some,Option.isSome_none,
        Bool.false_eq_true,↓reduceIte,step,uncurry_apply_pair]
      exact run
  case Level i =>
    obtain ⟨t,run,ok,size,width⟩ := store.idle.write (.Level i) m cap
    refine ⟨t,m,?_,ok,size,width⟩
    rw [bind_ok,uncurry_apply_pair,uncurry_apply_pair]
    exact run
  all_goals
    obtain ⟨_,_,w,step,pick⟩ := collect_below store read bound filled
    obtain ⟨t,run,ok,size,width⟩ := pick.write current w cap
    refine ⟨t,w,?_,ok,size,width⟩
    simp only [step,bind_ok,uncurry_apply_pair]
    exact run

theorem rows (layout : Layout g .Evaluation d) (members : Aligned s.members)
    (index : Aligned links) {ps : List Part} {it} (tail : Rest it ps)
    (all : ∀ q ∈ ps, Readable g d q) (store : Places r) (account : Account g m)
    (room : r.lists.val.length + ps.length ≤ Usize.max)
    (cap : r.places.entries.val.length + ps.length ≤ Usize.max) :
    ∃ w t, admission.regions.Regions.new_loop it g s.before s.after s.duplicate s.members
      s.repeated s.heads s.active s.shared s.identities m r links = .ok (w,t) := by
  induction ps generalizing it r m with
  | nil =>
    refine ⟨m,r,?_⟩
    rw [admission.regions.Regions.new_loop,exhausted tail,bind_ok]
    rfl
  | cons p ps ih =>
    rw [List.length_cons] at room cap
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    have part := all p List.mem_cons_self
    obtain ⟨a,b,step,held,size,width⟩ :=
      next layout part store members index account (by omega) (by omega)
    obtain ⟨_,read,bound⟩ := part.2.2
    have paid := (SourceAdmission.SourceMeter.record read bound step).charge account
    obtain ⟨w,t,run⟩ := ih rest (fun q mem => all q (List.mem_cons_of_mem _ mem))
      held paid (by omega) (by omega)
    refine ⟨w,t,?_⟩
    rw [admission.regions.Regions.new_loop,get,bind_ok]
    cases s
    simp [step,run]

end RustM4.Configured.Schedule.Collection
