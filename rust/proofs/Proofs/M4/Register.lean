import Proofs.M4.Install
import Proofs.M4.Edits
import Proofs.M4.Forwarding

namespace RustM4.Patterns

open katlang_kernel

theorem rebase {g h : graph.Graph} {xs ys} (eq : h.patterns = g.patterns)
    (tree : Expansion g xs ys) : Expansion h xs ys := by
  induction tree with
  | empty => exact .empty
  | @node p ps members below rest has _ _ inside after =>
    refine .node ?_ inside after
    cases hit : child p <;> simpa [Contents,hit,eq] using has

end RustM4.Patterns

namespace RustM4.Forwarding

open Aeneas.Std katlang_kernel Ownership RustM2

variable {s : signature.Selection} {id : graph.Instance} {sig : signature.Signature}
variable {g : graph.Graph} {r : rewrite.Rewrites} {a : graph.Algorithm}
variable {plan : signature.seal.Plan}

private theorem choose (read : s.system.signatures.val[id.val]? = some sig)
    (g : graph.Graph) (r : rewrite.Rewrites) (m : budget.Meter) :
    rewrite.Rewrites.install r g s id m =
      (match chosen sig s.plans.val with
      | none => .ok (r,g,m)
      | some p => do
        let (body,back) ← graph.Graph.edit g id
        let h := back {body with parameters := p.parameters}
        if p.own != p.parameters then
          let c ← walk.PatternWalk.start p.parameters
          let (u,z) ← rewrite.Rewrites.install_loop h r id m c
          Result.ok (u,h,z)
        else Result.ok (r,h,m)) := by
  have access : signature.System.signature s.system id = .ok sig := by
    simp [signature.System.signature,fetch,read]
  rw [rewrite.Rewrites.install,signature.System.key,access,bind_ok]
  cases sig with
  | Known t =>
    cases t with
    | Equation k =>
      simp [fetch,chosen]
      cases s.plans.val[k.val]? <;> rfl
    | External _ => simp [chosen]
  | _ => simp [chosen]

theorem unchosen (read : s.system.signatures.val[id.val]? = some sig)
    (miss : chosen sig s.plans.val = none) (g : graph.Graph) (r : rewrite.Rewrites) (m : budget.Meter) :
    rewrite.Rewrites.install r g s id m = .ok (r,g,m) := by rw [choose read,miss]

theorem unchanged (read : s.system.signatures.val[id.val]? = some sig)
    (pick : chosen sig s.plans.val = some plan)
    (address : g.bodies.val[id.val]? = some a)
    (own : plan.own = plan.parameters) (r : rewrite.Rewrites) (m : budget.Meter) :
    rewrite.Rewrites.install r g s id m =
      .ok (r,Lowering.put g id {a with parameters := plan.parameters},m) := by
  rw [choose read,pick]
  simp [Lowering.edit address,own]

theorem register (read : s.system.signatures.val[id.val]? = some sig)
    (pick : chosen sig s.plans.val = some plan)
    (address : g.bodies.val[id.val]? = some a)
    (added : plan.own ≠ plan.parameters)
    {v : Vec graph.Pattern} {ps : List graph.Pattern}
    (stored : g.patterns.val[plan.parameters.val]? = some v)
    (tree : Patterns.Expansion g v.val ps)
    (index : Aligned r.lifted)
    (room : r.lifted.entries.val.length + ps.length ≤ Usize.max) (m : budget.Meter) :
    ∃ u h z, rewrite.Rewrites.install r g s id m = .ok (u,h,z) ∧ Installation id ps r m u z ∧
      h.bodies.val[id.val]? = some {a with parameters := plan.parameters} ∧
      (∀ j : graph.Instance, j ≠ id → h.bodies.val[j.val]? = g.bodies.val[j.val]?) ∧
      h.patterns = g.patterns := by
  let h := Lowering.put g id {a with parameters := plan.parameters}
  have eq : h.patterns = g.patterns := rfl
  have heads : Patterns.Expansion h v.val ps := Patterns.rebase eq tree
  obtain ⟨c,start,visit⟩ := Patterns.start (g := h) stored heads
  obtain ⟨u,z,walk,ok⟩ := install_all visit index room id m
  refine ⟨u,h,z,?_,ok,Lowering.put_self address _,fun j ne => Lowering.put_other g ne _,eq⟩
  rw [choose read,pick]
  simp [Lowering.edit address,bne_iff_ne,added,start,walk,h]

theorem installed_source {u : rewrite.Rewrites} {ps : List graph.Pattern} {env : scope.Scopes}
    {n : graph.Name} {word : KatLang.Ident} {rs : List Row} {prior : Supply}
    (extended : Extends id ps r u) (index : Aligned u.lifted)
    (old : Exact r.lifted id n prior) (valid : Searchable env)
    (chain : Chain env n word .Lexical (some id) rs) :
    rewrite.Rewrites.binding u env id n = .ok (byName rs word (installed id id n prior ps)) :=
  source valid index chain (extended.2 id n prior old)

end RustM4.Forwarding
