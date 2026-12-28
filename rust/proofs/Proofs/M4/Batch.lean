import Proofs.M4.ChargeSearch

namespace RustM4.Support

open Aeneas.Std katlang_kernel

variable {d : Domain} {p : Policy} {env : scope.Scopes} {sys : signature.System}
variable {g : graph.Graph} {s : Reading} {t : Frontier} {m : budget.Meter} {xs : SearchSpace}

structure Batch (p : Policy) (d : Domain) (t : Frontier) (xs : SearchSpace) : Prop where
  prior : t.before = p.prior
  stack : Stack t.stack xs
  shape : Support.shape d.links.val.length xs
  separate : Separate xs
  narrow : ∀ v, Contains xs v → p.scope v

theorem batch_start {a : Assignment} (p : Policy)
    (narrow : ∀ v, Extends a.values.val v → p.scope v) (len : a.values.val.length = d.links.val.length) :
    ∃ t, signature.search.Frontier.new a p.prior = .ok t ∧ Batch p d t [a] := by
  obtain ⟨s,start,empty⟩ := Stack.fresh Assignment
  obtain ⟨v,push,stack⟩ := empty.push a (by have := RustM2.room;simp;omega)
  exact ⟨⟨p.prior,v⟩,by simp [signature.search.Frontier.new,start,push],
    rfl,stack,start_shape len,by simp [Separate],by simpa [Contains] using narrow⟩

def Finished (p : Policy) (d : Domain) (xs : SearchSpace) (next : Option Assignment)
    (g : graph.Graph) (s : Reading) (m : budget.Meter) (t : Frontier) : Prop :=
  (m.failure ≠ none → next = none) ∧
  (m.failure = none → p.ready g s ∧
    ∃ ys, Batch p d t ys ∧ Scan d.links.val.length p.goal xs ys next ∧
      ∀ a, next = some a → p.computed a s)

theorem failed {next : Option Assignment} {g s t} (stop : m.failure ≠ none) (empty : next = none) :
    Finished p d xs next g s m t := ⟨fun _ => empty,fun h => False.elim (stop h)⟩

theorem skip {ys : SearchSpace} {next : Option Assignment}
    (progress : AdvancesOnce d.links.val.length p.goal xs ys none)
    (endAt : Finished p d ys next g s m t) : Finished p d xs next g s m t := by
  refine ⟨endAt.1,fun ok => ?_⟩
  obtain ⟨ready,zs,batch,scan,chosen⟩ := endAt.2 ok
  exact ⟨ready,zs,batch,Scan.again progress scan,chosen⟩

theorem found {a : Assignment} {ys : SearchSpace}
    (progress : AdvancesOnce d.links.val.length p.goal xs ys (some a)) (batch : Batch p d t ys)
    (ready : p.ready g s) (ok : m.failure = none)
    (settled : Complete a.values.val → p.computed a s) :
    Finished p d xs (some a) g s m t := by
  refine ⟨fun h => False.elim (h ok),fun _ => ⟨ready,ys,batch,.found progress,?_⟩⟩
  intro b hit
  cases Option.some.inj hit
  exact settled (progress.emitted _ rfl).2.1

end RustM4.Support
