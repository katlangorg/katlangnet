import Proofs.M4.SourceVisitParts

/-! Enter an available algorithm. Recover availability from its
selected path. The validator resets the path for a module before
probing the memo. Only a fresh visit runs the head and alias checks. -/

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


/-- Local contract still needed for the head and alias operations
on a selected body, before the validator visits any children. -/
def AlgorithmChecks (g : graph.Graph) (i : graph.Node) (r : Network)
    (s : admission.order.Order) (keep : graph.Instance → Bool) (R : Regions.Store) : Prop :=
  ∀ {j path title k label state},
    Regions.OpenAt (selected g r) (.Expr i) (.Body j) →
    Seen g keep (.Expr i) ⟨.Body j,path,title⟩ → KeptPath keep path →
    Tagged g label title → Live g keep R state →
    Coded state.chains.slots.val k (outside g j path) →
    ∃ out c h t, admission.validation.Validation.algorithm state g s j ⟨.Body j,k,label,0#usize⟩ =
        .ok (out,{state with chains := c,heads := h,clock := t}) ∧
      Contexts c ∧ (∃ more, c.slots.val = state.chains.slots.val ++ more) ∧
      c.slots.val.length ≤ t.storage.val ∧ Account g t ∧
      (t.failure = none → Breaks g keep j path title out ∧
        Live g keep R {state with chains := c,heads := h,clock := t})

include facts bounds layout start depth active nodes edges scan marks reg

theorem visit_body {j : graph.Instance} {label : Option graph.Member}
    (here : Regions.OpenAt (selected g r) (.Expr i) (.Body j))
    (needs : ∀ a, Regions.Free R (.Body j) a ↔ Regions.External g (selected g r) a (.Body j))
    (checks : AlgorithmChecks g i r s keep R) (seen : Seen g keep (.Expr i) ⟨.Body j,path,title⟩)
    (live : Live g keep R state) (stack : Stack state.todo rest)
    (owners : KeptPath keep path) (code : Coded state.chains.slots.val k path)
    (tag : Tagged g label title) (room : rest.length < Usize.max) :
    ∃ z, admission.validation.Validation.enter state g s ⟨.Body j,k,label,0#usize⟩ = .ok z ∧
      Entered g (selected g r) (.Expr i) keep R state ⟨.Body j,path,title⟩ rest z := by
  obtain ⟨_,read,_⟩ := active.direct _ here.1
  obtain ⟨mem,onPath⟩ := source_part facts bounds layout start depth active nodes edges scan (.Body j)
  have present := onPath (mem.mpr here.2)
  cases read with
  | @body _ a ms stored props size =>
    have kids : Children g true (.Body j) (Structural.bodyEdges a ms true) := .body stored props size
    obtain ⟨names,named⟩ := names_total (known_members props)
    have direct : a.pending = false := by simpa [available,stored] using present
    have get : graph.Graph.body g j = .ok a := (Admit.body_iff ..).mpr stored
    obtain ⟨b,choose,reset⟩ : ∃ b, (if core.option.Option.is_some a.module then Result.ok 0#usize
        else .ok k) = .ok b ∧ Coded state.chains.slots.val b (outside g j path) := by
      have eq : rooted g j = a.module.isSome := by simp [rooted,body,stored]
      cases shape : a.module with
      | none =>
        refine ⟨k,by simp [core.option.Option.is_some],?_⟩
        simpa [outside,eq,shape] using code
      | some _ =>
        refine ⟨0#usize,by simp [core.option.Option.is_some],?_⟩
        simpa [outside,eq,shape] using Coded.nil
    obtain ⟨fresh,c,m,run,twice,once⟩ := visit_lookup facts bounds layout start depth active nodes
      edges scan marks reg (title := title) (path := path) here.2 needs live stack owners.reset reset
      (fun _ h => h.outside) (fun _ h => h.outside)
    cases fresh
    · refine ⟨_,?_,twice rfl⟩
      rw [admission.validation.Validation.enter]
      simp only [get,uncurry_apply_pair,bind_ok,choose,run,Bool.false_eq_true,↓reduceIte]
    obtain ⟨ready,saved,key,placed,noted⟩ := once rfl
    obtain ⟨out,ch,h,t,go,fine,more,cap,paid,sound⟩ := checks here seen owners tag ready reset
    cases out with
    | some bad =>
      refine ⟨{state with visited := c,clock := t,chains := ch,heads := h,error := some bad},?_,?_⟩
      · rw [admission.validation.Validation.enter]
        simp only [get,uncurry_apply_pair,bind_ok,choose,run,↓reduceIte,direct,Bool.false_eq_true,go]
        simp [core.option.Option.is_some]
      by_cases ok : t.failure = none
      · exact .refused paid ok rfl (.body stored direct (sound ok).1)
      exact .limit paid ok
    | none =>
      obtain ⟨k',ch',u,_,add,fine',grow,adv,cap',encoded,_,complete⟩ :=
        extend fine marks stored (reset.grow more) cap
      obtain ⟨todo,push,tasks⟩ := Stack.push stack (.More ⟨.Body j,k',label,0#usize⟩ : Job) room
      refine ⟨{state with visited := c,clock := u,chains := ch',heads := h,error := none,todo := todo},?_,?_⟩
      · rw [admission.validation.Validation.enter]
        simp only [get,uncurry_apply_pair,bind_ok,choose,run,↓reduceIte,direct,Bool.false_eq_true,go]
        simp [core.option.Option.is_some,add,push]
      by_cases ok : u.failure = none
      · obtain ⟨breaks,good⟩ := sound (adv.clean ok)
        rw [complete ok,inside_outside] at encoded
        obtain ⟨a,slots⟩ := more
        obtain ⟨b,slots'⟩ := grow.slots
        have all : ch'.slots.val = state.chains.slots.val ++ (a ++ b) := by
          rw [slots',slots]
          simp
        exact .opened (r := key) (.body stored direct breaks) (.body stored direct kids named)
          (.children rfl rfl encoded tag kids ⟨_,stored,named⟩ tasks)
          (((good.extend fine' grow adv cap' ok).clear).todo todo)
          ⟨_,all⟩ noted.kept noted.back (placed.grow ⟨_,all⟩)
          (saved.grow ⟨_,all⟩ (fun _ _ h => h))
      exact .limit (adv.charge paid) ok

end RustM4.SourceAdmission
