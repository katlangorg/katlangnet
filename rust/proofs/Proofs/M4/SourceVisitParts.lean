import Proofs.M4.SourceVisitLookup

/-! Enter an expression, an output bundle or a pattern part. The
child jobs use the physical arcs, including any pending bodies.
Expression visits clear the label. Bundles retain it. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children Part)

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    {s : admission.order.Order} {keep : graph.Instance → Bool} {R : Regions.Store}
    (scan : admission.order.declarations g (.Expr i) = .ok s) (marks : Listing s keep)
    (reg : Regions.Storage g (selected g r) (.Expr i) R s.after.val)
    {state : Validation} {rest : List Job} {k : Usize} {path : Path} {title : Option graph.Name}

include facts bounds layout start depth active nodes edges scan marks reg

theorem visit_part {q : Part} {label : Option graph.Member}
    (here : Regions.OpenAt (selected g r) (.Expr i) q)
    (needs : ∀ a, Regions.Free R q a ↔ Regions.External g (selected g r) a q)
    (plain : ∀ j, q ≠ .Body j) (live : Live g keep R state) (stack : Stack state.todo rest)
    (owners : KeptPath keep path) (code : Coded state.chains.slots.val k path)
    (tag : Tagged g label title) (room : rest.length < Usize.max) :
    ∃ z, admission.validation.Validation.enter state g s ⟨q,k,label,0#usize⟩ = .ok z ∧
      Entered g (selected g r) (.Expr i) keep R state ⟨q,path,title⟩ rest z := by
  obtain ⟨arcs,kids,_⟩ := active.direct q here.1
  have level : ∀ j, q ≠ .Level j := by
    rintro j rfl
    cases kids with
    | level get _ _ _ => simp [facts.parents] at get
  obtain ⟨b,c,m,run,twice,once⟩ := visit_lookup facts bounds layout start depth active nodes
    edges scan marks reg (title := title) (path := path) here.2 needs live stack owners code
    (fun _ h => h) (fun _ h => h)
  cases b
  · refine ⟨_,?_,twice rfl⟩
    cases q with
    | Body j => exact False.elim (plain j rfl)
    | Level j => exact False.elim (level j rfl)
    | _ =>
      rw [admission.validation.Validation.enter]
      simp only [uncurry_apply_pair,bind_ok,run,Bool.false_eq_true,↓reduceIte]
  obtain ⟨ready,saved,j,placed,noted⟩ := once rfl
  cases q with
  | Body a => exact False.elim (plain a rfl)
  | Level a => exact False.elim (level a rfl)
  | Expr e =>
    obtain ⟨u,push,tasks⟩ := Stack.push stack (.More ⟨.Expr e,k,none,0#usize⟩ : Job) room
    refine ⟨{state with visited := c,clock := m,todo := u},?_,
      .opened (r := j) (.other (by simp)) (.expr kids) (.children rfl rfl code .none kids rfl tasks)
        (ready.todo u) ⟨[],by simp⟩ noted.kept noted.back placed saved⟩
    rw [admission.validation.Validation.enter]
    simp only [uncurry_apply_pair,bind_ok,run,↓reduceIte,push]
  | Rows e o =>
    obtain ⟨u,push,tasks⟩ := Stack.push stack (.More ⟨.Rows e o,k,label,0#usize⟩ : Job) room
    refine ⟨{state with visited := c,clock := m,todo := u},?_,
      .opened (r := j) (.other (by simp)) (.rows kids) (.children rfl rfl code tag kids rfl tasks)
        (ready.todo u) ⟨[],by simp⟩ noted.kept noted.back placed saved⟩
    rw [admission.validation.Validation.enter]
    simp only [uncurry_apply_pair,bind_ok,run,↓reduceIte,push]
  | Head _ =>
    refine ⟨{state with visited := c,clock := m},?_,
      .opened (r := j) (.other (by simp)) .head (.nothing stack)
        ready ⟨[],by simp⟩ noted.kept noted.back placed saved⟩
    rw [admission.validation.Validation.enter]
    simp only [uncurry_apply_pair,bind_ok,run,↓reduceIte]
  | Patterns _ =>
    refine ⟨{state with visited := c,clock := m},?_,
      .opened (r := j) (.other (by simp)) .patterns (.nothing stack)
        ready ⟨[],by simp⟩ noted.kept noted.back placed saved⟩
    rw [admission.validation.Validation.enter]
    simp only [uncurry_apply_pair,bind_ok,run,↓reduceIte]

end RustM4.SourceAdmission
