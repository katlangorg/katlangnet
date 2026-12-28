import Proofs.M4.ParameterWalk

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

variable {s : scope.Scopes} {g : graph.Graph} {word : graph.Name}
variable {site : graph.Instance} {i : Slot} {q : Port}
variable {f : Flow} {xs : List Job} {paths : Site} {height : graph.Instance → Nat}

def Effect (f : Flow) (paths : Site) (i : Slot) (word : graph.Name) (steps : Nat)
    (owner : Option graph.Instance) (out : Flow) : Prop :=
  if available f < steps then out.clock.failure = some (.Reads f.clock.max_reads)
  else
    match owner with
    | none => out.clock.failure = none ∧ (∃ ys, Collecting out paths ys) ∧ out.sets = f.sets
    | some who => Augment f paths i ⟨word,who⟩ out

theorem parameter (valid : Collecting f paths xs) (clear : f.clock.failure = none)
    (ready : f.sets.val[i.val]? = some q) (index : Aligned s.captures)
    (space : s.levels.val.length ≤ g.bodies.val.length) (rank : Ownership.Ranked s height)
    (bound : site.val < s.levels.val.length) (word : graph.Name) :
    ∃ steps who out, Captured s g word (some site) steps who ∧ steps ≤ height site + 1 ∧
      exposure.collect.Flow.parameter f g s site i word = .ok out ∧
      Effect f paths i word steps who out := by
  obtain ⟨steps,who,path,length⟩ := captured index space rank bound word
  have reached := parameter_path path index clear i
  unfold afterReads at reached
  unfold exposure.collect.Flow.parameter
  split at reached
  · rename_i short
    obtain ⟨k,_,run⟩ := reached
    refine ⟨steps,who,_,path,length,run,?_⟩
    simp [Effect,short,denied,debit]
  rename_i enough
  obtain ⟨k,_,run⟩ := reached
  have ok := valid.debit k
  cases who with
  | none =>
    exact ⟨steps,none,debit f k,path,length,run,
      by rw [Effect,ite_eq_right enough];exact ⟨clear,⟨xs,ok⟩,rfl⟩⟩
  | some j =>
    obtain ⟨out,add,result⟩ := originate ok clear ready ⟨word,j⟩
    exact ⟨steps,some j,out,path,length,run.trans add,
      by rw [Effect,ite_eq_right enough];exact result⟩

end RustM4.Access
