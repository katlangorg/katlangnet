import Proofs.M4.HostField
import Relations.M4.ExternalHeads
import Proofs.M4.Pigeonhole

/-! Free lexical names are gathered once per shared part. Each retained
name comes from a distinct alias body of the submission. In particular
the bound for a union is independent of the number of paths to a body. -/

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)

abbrev Group := admission.regions.Union
abbrev Order := admission.order.Order
abbrev Store := admission.regions.Regions

variable {g : graph.Graph} {d : Network} {root : Part} {s : Order}
    {l : Option graph.Instance} {u : Group} {n : graph.Name}

def Used (g : graph.Graph) (d : Network) (root : Part) (n : graph.Name) : Prop :=
  ∃ a ∈ d.nodes, Reached d root a ∧ FromAlias g n a

theorem Used.listed {i : graph.Instance} (h : Used g d root n)
    (there : Submitted g d root i) (occupied : declared g i n ≠ none) :
    Listed g d root i := by
  obtain ⟨_,_,below,j,t,rfl,tar,lead,_⟩ := h
  exact ⟨there,j,t,n,⟨_,below,rfl⟩,tar,lead,Option.isSome_iff_ne_none.mpr occupied⟩

private theorem one {p : Part} {m : graph.Name} (a : FromAlias g n p) (b : FromAlias g m p) :
    n = m := by
  obtain ⟨i,t,rfl,tar,⟨h,ns,e,spine,read,form⟩,_⟩ := a
  obtain ⟨j,t',same,tar',⟨h',ns',e',spine',read',form'⟩,_⟩ := b
  cases same
  cases tar.symm.trans tar'
  cases (spine.same spine').1
  cases read.symm.trans read'
  cases form.symm.trans form'
  rfl

structure Packed (g : graph.Graph) (d : Network) (root : Part) (l : Option graph.Instance)
    (u : Group) : Prop where
  level : u.level = l
  ok : Aligned u.seen
  size : u.seen.entries.val.length = u.names.val.length
  hits : ∀ n, Entry u.seen n 0#usize () ↔ n ∈ u.names.val
  unique : u.names.val.Nodup
  source : ∀ n ∈ u.names.val, Used g d root n

theorem Packed.room (table : Table g d) (h : Packed g d root l u) :
    u.names.val.length < Usize.max := by
  have fit : u.names.val.length ≤ d.nodes.length :=
    fits (FromAlias g) h.unique (fun m mem => by
      obtain ⟨p,there,_,src⟩ := h.source m mem
      exact ⟨p,there,src⟩) (fun _ _ _ _ _ => one)
  have := table.space.parts
  omega

theorem fresh (g : graph.Graph) (d : Network) (root : Part) (l : Option graph.Instance) :
    ∃ u, admission.regions.Union.new l = .ok u ∧ u.names.val = [] ∧ Packed g d root l u := by
  obtain ⟨t,run,ok,eq,absent⟩ := empty Unit
  refine ⟨⟨l,alloc.vec.Vec.new _,t⟩,by simp [admission.regions.Union.new,run],rfl,
    rfl,ok,by simp [eq],?_,by simp,by simp⟩
  intro n
  exact (absent n 0#usize ()).symm.trans (by simp)

open Aeneas in
def record (u : Group) (n : graph.Name) : Result Group := do
  let (add,t) ← scope.Index.insert u.seen n 0#usize ()
  if add then
    let ns ← alloc.vec.Vec.push u.names n
    .ok {u with seen := t, names := ns}
  else .ok {u with seen := t}

theorem Packed.recorded (table : Table g d) (h : Packed g d root l u) (src : Used g d root n) :
    ∃ v, record u n = .ok v ∧ Packed g d root l v ∧
      ∀ m, m ∈ v.names.val ↔ m ∈ u.names.val ∨ m = n := by
  have room := h.room table
  obtain ⟨b,t,put,ok,new,update⟩ := Ownership.insert h.ok n 0#usize () (by rw [h.size]; exact room)
  cases b with
  | false =>
    have same : t = u.seen := update
    have old : n ∈ u.names.val := by
      by_contra no
      have yes := new.mpr (by rintro ⟨⟨⟩,hit⟩; exact no ((h.hits n).mp hit))
      cases yes
    refine ⟨u,by simp [record,put,same],h,?_⟩
    exact fun m => ⟨.inl,fun xs => xs.elim id fun e => e.symm ▸ old⟩
  | true =>
    simp only [↓reduceIte] at update
    have absent : n ∉ u.names.val := fun mem => new.mp rfl ⟨(),(h.hits _).mpr mem⟩
    obtain ⟨v,push,eq⟩ := RustM2.push u.names n room
    refine ⟨{u with names := v,seen := t},by simp [record,put,push],
      ⟨h.level,ok,by simp [update.1,eq,h.size],?_,?_,?_⟩,by simp [eq]⟩
    · simp [update.2,h.hits,eq]
    · simp [eq,List.nodup_append,h.unique]
      intro x mem same
      exact absent ((UScalar.eq_of_val_eq same) ▸ mem)
    · intro m mem
      simp only [eq,List.mem_append,List.mem_singleton] at mem
      exact mem.elim (h.source m) fun same => same.symm ▸ src

theorem add (table : Table g d) (aligned : Aligned s.members)
    (known : ∀ i, l = some i → Declares g s.members i)
    (h : Packed g d root l u) (src : Used g d root n) :
    ∃ v, admission.regions.Union.add u s n = .ok v ∧ Packed g d root l v ∧
      ∀ m, m ∈ v.names.val ↔ m ∈ u.names.val ∨ m = n ∧ ¬Hidden g l n := by
  obtain ⟨v,run,ok,names⟩ := h.recorded table src
  cases l with
  | none =>
    refine ⟨v,?_,ok,by simp [names,Hidden]⟩
    simpa only [admission.regions.Union.add,record,h.level] using run
  | some i =>
    obtain ⟨r,get,ex⟩ := indexed aligned i n
    rcases known i rfl n r ex with ⟨rfl,no⟩|⟨m,a,rfl,_,read⟩
    · refine ⟨v,?_,ok,by simp [names,Hidden,no]⟩
      simpa only [admission.regions.Union.add,record,h.level,get,bind_ok,
        core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using run
    exact ⟨u,by simp [admission.regions.Union.add,h.level,get,core.option.Option.is_some],
      h,by simp [Hidden,read]⟩

end RustM4.HostRules.Regions
