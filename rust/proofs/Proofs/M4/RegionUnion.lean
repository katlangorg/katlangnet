import Proofs.M4.RegionSeed

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order}
    {l : Option graph.Instance} {u : Group} {n : graph.Name} {m : Meter}
    {r : Store} {xs : List Part} {ns : List graph.Name}

def Input (g : graph.Graph) (d : Network) (r : Store) (p : Part) (n : graph.Name) : Prop :=
  FromAlias g n p ∨ ∃ e ∈ d.children p, Free r e.part n

structure Collected (g : graph.Graph) (d : Network) (root : Part) (r : Store)
    (p : Part) (m : Meter) (k : Usize) (t : Store) (w : Meter) : Prop where
  bills : Advances m w
  same : t.places = r.places
  flags : t.absent = r.absent
  size : t.lists.val.length ≤ r.lists.val.length + 1
  keeps : ∀ {i a}, Row r i a → Row t i a
  result : ∃ ns, Row t k ns ∧ (∀ n ∈ ns, Used g d root n) ∧
    (w.failure = none → Relevant g p → ∀ n, Input g d r p n → n ∈ ns ∨ Hidden g (level p) n) ∧
    (w.failure = none → ∀ n ∈ ns, Relevant g p ∧ ¬ Hidden g (level p) n ∧ Input g d r p n)

theorem Collected.zero (ok : Storage g d root r xs) {w : Meter} (adv : Advances m w)
    (empty : w.failure = none → Relevant g p → ∀ n, Input g d r p n → Hidden g (level p) n) :
    Collected g d root r p m 0#usize r w :=
  ⟨adv,rfl,rfl,by omega,fun h => h,[],ok.zero,by simp,
    (fun clean relevant n use => .inr (empty clean relevant n use)),by simp⟩

private theorem reserve (m : Meter) (n : Usize) :
    ∃ i b w, n / 8#usize = Result.ok i ∧
      budget.Meter.allocate m (core.num.Usize.saturating_add i 1#usize) = .ok (b,w) ∧
      Advances m w ∧ (b = true ↔ w.failure = none) := by
  obtain ⟨i,div,_⟩ := RustBinder.total (Usize.div_spec n (y := 8#usize) (by simp))
  obtain ⟨b,w,run,adv,iff,_⟩ := allocated m (core.num.Usize.saturating_add i 1#usize)
  exact ⟨i,b,w,div,run,adv,iff⟩

theorem union (table : Table g d) (sv : Surveyed g d root s)
    {links : Aliases} (tracked : Tracks g links) (here : OpenAt d root p)
    (relevant : Relevant g p) (ok : Storage g d root r xs) (short : xs.length ≤ d.nodes.length)
    (all : ∀ e ∈ d.children p, e.part ∈ xs) (m : Meter) :
    ∃ k t w, admission.regions.Regions.union r g s links p m = .ok (k,t,w) ∧
      Collected g d root r p m k t w := by
  obtain ⟨u,make,empty,packed⟩ := fresh g d root (level p)
  obtain ⟨m₁,v,read,bill,named,start,first⟩ := seeded table sv tracked here packed empty m
  obtain ⟨t,m₂,f,init,run,more,found,step⟩ := gather table sv here ok named (i := 0#usize) all
    (by simp) (by simp) m₁
  have adv := bill.trans more
  have seen (clean : m₂.failure = none) (n : graph.Name) (input : Input g d r p n) :
      n ∈ f.names.val ∨ Hidden g (level p) n := by
    rcases input with own|⟨e,mem,need⟩
    · exact (start (more.clean clean) n own).imp_left ((step clean).1 n)
    exact (step clean).2.1 _ mem n need
  have source (clean : m₂.failure = none) (n : graph.Name) (mem : n ∈ f.names.val) :
      Relevant g p ∧ ¬ Hidden g (level p) n ∧ Input g d r p n := by
    rcases (step clean).2.2 n mem with earlier|⟨visible,hit⟩
    · obtain ⟨own,visible⟩ := first n earlier
      exact ⟨relevant,visible,.inl own⟩
    exact ⟨relevant,visible,.inr hit⟩
  rw [admission.regions.Regions.union.eq_def]
  conv =>
    enter [1,k,1,t,1,w,1,1,1]
    tactic =>
      refine Eq.trans (b := Result.ok (level p)) ?_ rfl
      cases p <;> rfl
  rw [bind_ok,make,bind_ok]
  conv =>
    enter [1,k,1,t,1,w,1,1,1]
    tactic =>
      refine Eq.trans (b := seed u g s links m (level p)) ?_ rfl
      generalize level p = l
      cases l <;> rfl
  rw [read,bind_ok,uncurry_apply_pair,init,bind_ok,run,bind_ok,uncurry_apply_pair]
  cases size : decide (alloc.vec.Vec.len f.names = 0#usize) with
  | true =>
    have zero := of_decide_eq_true size
    have empty : f.names.val = [] :=
      List.length_eq_zero_iff.mp (by simpa using congrArg UScalar.val zero)
    refine ⟨0#usize,r,m₂,by simp [zero],Collected.zero ok adv ?_⟩
    intro clean _ n use
    simpa [empty] using seen clean n use
  | false =>
    have pos := of_decide_eq_false size
    obtain ⟨i,b,w,div,pay,progress,iff⟩ := reserve m₂ (alloc.vec.Vec.len f.names)
    simp only [ite_eq_right pos,div,lift,bind_ok,pay,uncurry_apply_pair]
    cases b
    · exact ⟨0#usize,r,w,rfl,Collected.zero ok (adv.trans progress)
        (fun clean => (Bool.false_ne_true (iff.mpr clean)).elim)⟩
    have room := ok.width
    have bound := table.space.parts
    obtain ⟨ls,push,eq⟩ := RustM2.push r.lists f.names (by omega)
    refine ⟨alloc.vec.Vec.len r.lists,{r with lists := ls},w,by simp [push],
      adv.trans progress,rfl,rfl,by simp [eq],?_,f.names.val,
      ⟨f.names,by simp [eq],rfl⟩,found.source,
      (fun clean _ => seen (progress.clean clean)),fun clean => source (progress.clean clean)⟩
    rintro a ns ⟨v,get,content⟩
    exact ⟨v,by simp [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose,get],
      content⟩

end RustM4.HostRules.Regions
