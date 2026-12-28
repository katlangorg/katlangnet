import Proofs.M4.RegionRecord

/-! Exactness for every visited part of the survey, including empty
lists, shared subgraphs and host-parent resets. -/

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel Structural ParentGraph
open Admit.Walk (Table Surveyed)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order}
    {r : Store} {xs : List Part} {m : Meter} {n : graph.Name}

theorem Recorded.exactly (record : Recorded g d root r xs m) (clear : m.failure = none)
    (visited : p ∈ xs) : Free r p n ↔ External g d n p := by
  refine ⟨record.sound clear _ visited _,?_⟩
  intro need
  induction need with
  | direct rel visible own =>
    exact (record.covers clear _ visited rel n (.inl own)).resolve_right visible
  | childHead rel visible edge _ ih =>
    have child := ih (record.closed _ visited _ edge)
    exact (record.covers clear _ visited rel n (.inr ⟨_,edge,child⟩)).resolve_right visible

theorem external_heads (table : Table g d) (sv : Surveyed g d root s)
    (all : s.after.val ⊆ d.nodes) (one : s.after.val.Nodup)
    {w : Meter} (built : admission.regions.Regions.new g s m = .ok (r,w)) (clear : w.failure = none)
    (reachable : Reached d root p) :
    ∃ names, admission.regions.Regions.names r p = .ok names ∧
      ∀ n, n ∈ names.val ↔ External g d n p := by
  obtain ⟨_,_,call,_,record⟩ := build table sv all one m
  cases Result.ok_injective (call.symm.trans built)
  have visited := (sv.reached p).mpr reachable
  obtain ⟨_,_,atP,_⟩ := record.storage.source _ visited
  obtain ⟨names,pick,eq⟩ := atP.names record.storage.ok
  refine ⟨names,pick,?_⟩
  intro n
  rw [eq]
  exact (atP.free record.storage.ok).symm.trans (record.exactly clear visited)

variable {reads other : graph.Name → Prop} {path tail alt : Path}

theorem Cut.only (h : Cut g reads path tail) (e : Cut g reads path alt) : tail = alt := by
  induction h generalizing alt with
  | empty => cases e; rfl
  | keep hit yes =>
    cases e with
    | keep => rfl
    | drop miss _ => exact (yes (miss _ hit)).elim
  | drop miss _ ih =>
    cases e with
    | keep hit yes => exact (yes (miss _ hit)).elim
    | drop _ after => exact ih after

theorem Cut.keeps (h : Cut g reads path tail) (hit : reads n) :
    lexical g n path = lexical g n tail := by
  induction h with
  | empty | keep => rfl
  | drop miss _ ih => simpa [lexical,miss _ hit] using ih

theorem Cut.change (h : Cut g reads path tail) (eq : ∀ n, reads n ↔ other n) :
    Cut g other path tail := by
  have same := funext fun n => propext (eq n)
  exact same ▸ h

theorem Cut.no_reads (g : graph.Graph) (path : Path) (noneAt : ∀ n, ¬reads n) :
    Cut g reads path [] := by
  induction path with
  | nil => exact .empty
  | cons _ _ ih => exact .drop (fun n h => (noneAt n h).elim) ih

end RustM4.HostRules.Regions
