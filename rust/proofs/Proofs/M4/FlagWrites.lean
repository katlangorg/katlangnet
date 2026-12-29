import Proofs.M4.Quiet
import Proofs.M4.Edits
import Proofs.M4.Priority
import Proofs.M4.Builder
import Relations.M4.SourceImage

/-! A loading path that cannot fetch may still flag bodies. Record
exactly the flag writes, in the order of the newly published clauses.
Seeing another directive in an already flagged body writes nothing. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel

abbrev WaitingBody := modules.source.PendingBody

inductive Flags : graph.Graph → List WaitingBody → graph.Graph → Prop where
  | none {g} : Flags g [] g
  | next {g h v} {p : WaitingBody} {ps} :
    Marked g h p.body none → Flags h ps v → Flags g (p :: ps) v

variable {g h v : graph.Graph} {xs ys : List WaitingBody}

theorem Flags.join (first : Flags g xs h) (later : Flags h ys v) :
    Flags g (xs ++ ys) v := by
  induction first with
  | none => exact later
  | next edit _ ih => exact .next edit (ih later)

theorem Flags.history {rs m start units events}
    (steps : Flags g xs h) (prior : History rs m start g units events)
    (visible : ∀ p ∈ xs, p ∈ m.deferred.val) :
    History rs m start h units events := by
  induction steps with
  | none => exact prior
  | next edit _ ih =>
    exact ih (.pending prior (visible _ (List.mem_cons_self ..)) edit)
      (fun p mem => visible _ (List.mem_cons_of_mem _ mem))

theorem Flags.fields (steps : Flags g xs h) :
    h.names = g.names ∧ h.members = g.members ∧ h.patterns = g.patterns ∧
    h.bodies.val.length = g.bodies.val.length ∧
    ∀ i : graph.Instance, (∀ p ∈ xs, p.body ≠ i) →
      h.bodies.val[i.val]? = g.bodies.val[i.val]? := by
  induction steps with
  | none => exact ⟨rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  | @next g h v p ps edit _ ih =>
    obtain ⟨_,_,_,rfl,write⟩ := edit
    obtain ⟨names,members,pats,len,other⟩ := ih
    refine ⟨names,members,pats,?_,?_⟩
    · simpa only [write,List.length_set] using len
    intro i skip
    have ne : p.body.val ≠ i.val := fun eq =>
      skip _ (List.mem_cons_self ..) (UScalar.eq_of_val_eq eq)
    rw [other i (fun q mem => skip _ (List.mem_cons_of_mem _ mem))]
    simp [write,ne]

theorem flag_write {l k clause load c} (call :
    modules.acquire.Loader.defer l g clause load c = .ok (k,h)) :
    ∃ ps, k.state.deferred.val = l.state.deferred.val ++ ps ∧ Flags g ps h ∧
      ∀ p ∈ ps, p.body = clause.body := by
  rw [modules.acquire.Loader.defer] at call
  obtain ⟨a,read,call⟩ := returned call
  have found := (Admit.body_iff ..).mp read
  split at call
  · cases Result.ok_injective call
    exact ⟨[],(List.append_nil _).symm,.none,by simp⟩
  rw [Lowering.edit found,bind_ok,uncurry_apply_pair] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨[_],Host.pushedAny push,.next ⟨a,_,found,rfl,?_⟩ .none,by simp⟩
  simp [RustM3.write_val]

end RustM4.SourceImage
