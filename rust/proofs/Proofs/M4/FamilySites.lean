import Relations.M4.DeferredFamily
import Proofs.M4.DeferredSites

namespace RustM4.Loading

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {root : graph.Instance} {a : graph.Algorithm} {keyName : graph.Name}

private def Region (g : graph.Graph) (root : graph.Instance) : Place → Prop
  | .body i => i = root ∨ Family g i
  | .term n => Constant g n

private theorem top {i : graph.Instance} {x} (shape : Families g root a)
    (here : Region g root (.body i)) (atI : g.bodies.val[i.val]? = some x) :
    ClosedOpens g x ∧ (x.kind ≠ .Family → x = a) := by
  rcases here with rfl|⟨b,read,kind,closed⟩
  · cases Option.some.inj (atI.symm.trans shape.root)
    exact ⟨shape.opens,fun _ => rfl⟩
  cases Option.some.inj (read.symm.trans atI)
  exact ⟨closed,fun ne => (ne kind).elim⟩

private theorem region (shape : Families g root a) {p} (reach : Outside g root p) :
    Region g root p := by
  induction reach with
  | first => exact Or.inl rfl
  | opened _ read rows mem ih =>
    obtain ⟨v,get,empty⟩ := (top shape ih read).1
    cases Option.some.inj (rows.symm.trans get)
    simp [empty] at mem
  | output _ read kind rows mem ih =>
    cases (top shape ih read).2 kind
    obtain ⟨v,get,each⟩ := shape.rows
    cases Option.some.inj (rows.symm.trans get)
    exact each _ mem
  | property _ read kind mem stored ih =>
    cases (top shape ih read).2 kind
    obtain ⟨p,get,family⟩ := shape.declarations _ mem
    cases Option.some.inj (stored.symm.trans get)
    exact Or.inr family
  | block _ read kind ih =>
    obtain ⟨e,get,term⟩ := ih
    cases Option.some.inj (read.symm.trans get)
    rcases term with ⟨_,eq⟩|⟨_,eq⟩ <;> rw [eq] at kind <;> contradiction
  | inside _ read children mem _ ih =>
    obtain ⟨e,get,term⟩ := ih
    cases Option.some.inj (read.symm.trans get)
    rcases term with ⟨_,eq⟩|⟨_,eq⟩ <;> simp [eq,Ownership.children] at children <;>
      cases children <;> cases mem

theorem Families.only (shape : Families g root a) (key : graph.Name) :
    OnlyInClauses g root key := by
  constructor
  · intro n e reach read
    obtain ⟨x,get,term⟩ := region shape reach
    cases Option.some.inj (read.symm.trans get)
    rcases term with ⟨_,eq⟩|⟨_,eq⟩ <;> exact ⟨[],by rw [eq];rfl⟩
  intro n e f args callee reach read call
  obtain ⟨x,get,term⟩ := region shape reach
  cases Option.some.inj (read.symm.trans get)
  rcases term with ⟨_,eq⟩|⟨_,eq⟩ <;> rw [eq] at call <;> contradiction

/-- Moving a call to the root's output makes the criterion fail regardless
of which loads remain underneath the family. -/
theorem eager_output {v} {n f : graph.Node} {e args callee}
    (body : g.bodies.val[root.val]? = some a) (ordinary : a.kind ≠ .Family)
    (rows : g.rows.val[a.output.val]? = some v) (mem : n ∈ v.val)
    (read : g.nodes.val[n.val]? = some e) (call : e.term = .Call f args)
    (word : g.nodes.val[f.val]? = some callee) (same : callee.term = .Read keyName) :
    ¬ OnlyInClauses g root keyName := fun rule =>
  rule.absent _ _ _ _ _ (.output .first body ordinary rows mem) read call word same

end RustM4.Loading
