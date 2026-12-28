import Proofs.M4.AssignedFamily
import Proofs.M4.AssignedGroup

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

theorem bodyVisit {i : graph.Instance} {a : graph.Algorithm} {es}
    (read : g.bodies.val[i.val]? = some a)
    (edges : List.Forall₂ (memberEdge g) a.properties.val es)
    (ok : Sound g acc s) (bounds : Room g acc) (room : Limit s (2+n))
    (ready : Scheduled g s (bodyEdges a es true))
    (refer : ∀ j, bare (.Body j) ∈ bodyEdges a es true → ∃ b, g.bodies.val[j.val]? = some b) :
    Completed g acc s (.Body i) n := by
  obtain ⟨k,build,words⟩ := memberKey read edges bounds s
  obtain ⟨t,put,all,space,keep,known⟩ := remember ok
    (smaller room (m := 1+(1+n)) (by omega)) words
  have found := (Admit.body_iff g i a).mpr read
  by_cases kind : a.kind = .Family
  · have contained : ∀ e ∈ arms a.arms.val, e ∈ bodyEdges a es true := by
      intro e he
      simp only [bodyEdges,ite_true,contents,payload,kind]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ he))
    obtain ⟨q,create,description⟩ := familyKey read all.catalog
      (fun e he => keep.part (ready e (contained e he)))
      (fun j hj => refer j (contained _ hj)) bounds
    obtain ⟨u,add,sound,capacity,extend,last⟩ := remember all space description
    refine ⟨u,?_,sound,capacity,keep.thenStep extend,extend.keep known,fun _ _ _ => last⟩
    simp [admission.written.Shapes.visit,build,put,found,kind,create,add]
  refine ⟨t,?_,all,smaller space (by omega),keep,known,?_⟩
  · cases h : a.kind <;> simp [h] at kind <;>
      simp [admission.written.Shapes.visit,build,put,found,h]
  intro b get yes
  rw [read] at get
  cases get
  exact False.elim (kind yes)

theorem visitPart {d : ParentGraph.Network} {p : Part} (table : Admit.Walk.Table g d)
    (here : p ∈ d.nodes) (ok : Sound g acc s) (bounds : Room g acc)
    (room : Limit s (2+n)) (ready : Scheduled g s (d.children p)) :
    Completed g acc s p n := by
  have children := table.read p here
  have closed := table.closed p here
  generalize d.children p = es at children ready closed
  cases children with
  | body read edges _ =>
    exact bodyVisit read edges ok bounds room ready
      (fun i hi => bodyAddress table (closed (bare (.Body i)) hi))
  | level _ _ _ _ =>
    exact ⟨s,rfl,ok,smaller room (by omega),Includes.same s,True.intro⟩
  | expr read edges =>
    apply nodeVisit read ok bounds room edges ready
    intro b hb
    exact bodyAddress table (closed (bare (.Body b)) (by simp [hb,termEdges]))
  | rows read => exact rowVisit _ ok room read ready
  | patterns read => exact groupVisit ok room bounds read ready
  | @head p =>
    exact ⟨s,rfl,ok,smaller room (by omega),Includes.same s,
      ready (bare (.Patterns p)) (by simp)⟩

end RustM4.Written.Keys
