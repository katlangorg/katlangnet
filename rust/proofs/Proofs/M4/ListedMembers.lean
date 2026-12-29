import Proofs.M4.PlacementCalls
import Proofs.M4.Builder

/-! The address of a declared property belongs to the instance whose
member list contains it. A module splice may change the body named by
a property, never the declaration's owner. There are no host levels. -/

namespace RustM4.SourceImage.PropertyOwners

open Aeneas.Std katlang_kernel Access.Placement.Pass Access.Root

abbrev Listed (g : graph.Graph) : Prop :=
  g.levels.val = [] ∧ ∀ (i : graph.Instance) a, g.bodies.val[i.val]? = some a →
    ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p ∧ p.owner = i

abbrev Built {α : Type} [Output α] (call : Result α) :=
  Returns (fun p => Listed (Output.arena p)) call

variable {g : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph}

theorem empty : Built graph.Graph.empty := by
  intro u call
  unfold graph.Graph.empty at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨rfl,?_⟩
  intro i a hit
  change ([] : List graph.Algorithm)[i.val]? = some a at hit
  simp at hit

private theorem slotOf (edit : graph.Graph.edit g i = .ok (a,back)) :
    g.bodies.val[i.val]? = some a ∧ back = Lowering.put g i := by
  cases get : g.bodies.val[i.val]? with
  | none =>
    have getAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
        .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,getAt,get] at edit
  | some b =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (edit.symm.trans (Lowering.edit get)))
    exact ⟨rfl,rfl⟩

private theorem updated (edit : graph.Graph.edit g i = .ok (a,back)) (prior : Listed g)
    (b : graph.Algorithm) (preserves : b.properties = a.properties) : Listed (back b) := by
  obtain ⟨hit,rfl⟩ := slotOf edit
  refine ⟨prior.1,?_⟩
  intro j x read
  by_cases same : j = i
  · subst j
    cases Option.some.inj (read.symm.trans (Lowering.put_self hit b))
    rw [preserves]
    exact prior.2 i a hit
  rw [Lowering.put_other _ same] at read
  exact prior.2 _ _ read

theorem slot {k} (prior : Listed g) : Built (graph.Graph.slot g k) := by
  rintro ⟨id,u⟩ call
  unfold graph.Graph.slot graph.Graph.fresh at call
  obtain ⟨⟨_,_⟩,fresh,call⟩ := returned call
  obtain ⟨_,_,fresh⟩ := returned fresh
  cases Result.ok_injective fresh
  obtain ⟨v,push,call⟩ := returned call
  have added := Host.pushedAny push
  cases Result.ok_injective call
  refine ⟨prior.1,?_⟩
  intro j x read
  change v.val[j.val]? = some x at read
  rw [added] at read
  by_cases inside : j.val < g.bodies.val.length
  · rw [List.getElem?_append_left inside] at read
    exact prior.2 _ _ read
  rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at read
  have mem := List.mem_of_getElem? read
  rw [List.mem_singleton] at mem
  subst x
  intro m hit
  cases hit

theorem declare {p} (prior : Listed g) : Built (graph.Graph.declare g p) := by
  rintro ⟨m,u⟩ run
  rw [graph.Graph.declare] at run
  obtain ⟨v,add,run⟩ := returned run
  obtain ⟨⟨b,put⟩,edit,run⟩ := returned run
  obtain ⟨w,append,run⟩ := returned run
  obtain ⟨read,rfl⟩ := slotOf edit
  cases Result.ok_injective run
  have table := Host.pushedAny add
  have written := Host.pushedAny append
  refine ⟨prior.1,?_⟩
  intro j x atBody k mem
  have older {b} (old : g.bodies.val[j.val]? = some b) (atKey : k ∈ b.properties.val) :
      ∃ item, v.val[k.val]? = some item ∧ item.owner = j := by
    obtain ⟨item,hit,owner⟩ := prior.2 _ _ old k atKey
    refine ⟨item,?_,owner⟩
    rwa [table,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  by_cases same : j = p.owner
  · subst j
    cases Option.some.inj (atBody.symm.trans (Lowering.put_self read {b with properties := w}))
    change k ∈ w.val at mem
    rw [written,List.mem_append,List.mem_singleton] at mem
    rcases mem with before | rfl
    · exact older read before
    exact ⟨p,by change v.val[g.members.val.length]? = some p; simp [table],rfl⟩
  change (Lowering.put {g with members := v} p.owner {b with properties := w}).bodies.val[j.val]? =
    some x at atBody
  rw [Lowering.put_other _ same] at atBody
  exact older atBody mem

variable {α β : Type}

theorem skip [Output β] {m : Result α} {k : α → Result β}
    (tail : ∀ a, Built (k a)) : Built (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,_,step⟩ := returned get
  exact tail a v step

theorem carry [Output α] [Output β] {m : Result α} {k : α → Result β}
    (first : Built m) (tail : ∀ a, Listed (Output.arena a) → Built (k a)) :
    Built (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨a,call,step⟩ := returned get
  exact tail a (first a call) v step

theorem modify [Output β] {k : graph.Algorithm × (graph.Algorithm → graph.Graph) → Result β}
    (old : Listed g)
    (tail : ∀ (a : graph.Algorithm) (back : graph.Algorithm → graph.Graph),
      (∀ x : graph.Algorithm, x.properties = a.properties → Listed (back x)) → Built (k (a,back))) :
    Built (Aeneas.Std.bind (graph.Graph.edit g i) k) := by
  intro v get
  obtain ⟨⟨a,b⟩,call,step⟩ := returned get
  exact tail a b (updated call old) v step

theorem finish [Output α] (a : α) (ok : Listed (Output.arena a)) :
    Built (.ok a) := by
  intro b get
  cases Result.ok_injective get
  exact ok

theorem failed [Output α] (e : Error) : Built (Result.fail e : Result α) := by
  simp [Built,Returns]

private theorem restore {x y : graph.Algorithm}
    (saved : ∀ a : graph.Algorithm, a.properties = y.properties → Listed (back a))
    (same : x.properties = y.properties) : Listed (back x) :=
  saved x same

scoped macro "owner_fact" : tactic => `(tactic|
  first | assumption | (eapply restore; assumption; rfl))

scoped macro "owner_step" : tactic => `(tactic|
  first
  | apply PropertyOwners.failed
  | (apply PropertyOwners.finish; owner_fact)
  | (apply PropertyOwners.modify; owner_fact; intro; intro; intro)
  | (apply PropertyOwners.carry; rotate_left; port_arg; intro)
  | (apply PropertyOwners.skip; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair,Function.uncurry])

end RustM4.SourceImage.PropertyOwners
