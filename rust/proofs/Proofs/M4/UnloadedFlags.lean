import Proofs.M4.UnloadedGraph

/-! A module request can fail, be skipped, or return an unusable
source. With no imported root the loader can still extend names
and set branch flags. Neither operation changes an operand. -/

namespace RustM4.Configured.Unloaded

open Aeneas.Std katlang_kernel SourceImage ParserRoom Absent Ownership

variable {g h v : graph.Graph} {l : Loaded}

def NoUnit (s : modules.source.Modules) :=
  ∀ unit source, Recorded s unit source → source.root = none

structure Flags (g h : graph.Graph) : Prop where
  other : h = {g with names := h.names, bodies := h.bodies}
  names : Words.Embeds g.names h.names
  count : h.bodies.val.length = g.bodies.val.length
  cost : total propertyCount h.bodies.val = total propertyCount g.bodies.val
  bodies : ∀ a ∈ h.bodies.val, ∃ b ∈ g.bodies.val, ∃ flag, a = {b with pending := flag}

theorem Flags.history {state : modules.source.Modules} {units events resources}
    (path : History resources state g h units events)
    (unused : NoUnit state) : units = [] ∧ Flags g h := by
  induction path with
  | base => exact ⟨rfl,rfl,.refl _,rfl,rfl,fun x mem => ⟨x,mem,x.pending,rfl⟩⟩
  | words _ step ih =>
    refine ⟨ih.1,?_,ih.2.names.trans step,ih.2.count,ih.2.cost,ih.2.bodies⟩
    rw [ih.2.other]
  | pending _ _ change ih =>
    obtain ⟨a,bs,get,rfl,set⟩ := change
    refine ⟨ih.1,?_,ih.2.names,?_,?_,?_⟩
    · rw [ih.2.other]
    · change bs.val.length = _
      rw [set,List.length_set,ih.2.count]
    · change total propertyCount bs.val = _
      rw [set]
      have delta := change_total propertyCount get {a with pending := true}
      apply Eq.trans _ ih.2.cost
      exact Nat.add_right_cancel delta
    intro x hit
    change x ∈ bs.val at hit
    rw [set] at hit
    rcases List.mem_or_eq_of_mem_set hit with old|rfl
    · exact ih.2.bodies _ old
    obtain ⟨b,mem,flag,rfl⟩ := ih.2.bodies a (List.mem_of_getElem? get)
    exact ⟨b,mem,true,rfl⟩
  | source _ _ src _ root _ _ _ _ => simp [unused _ _ src] at root
  | splice _ mem _ _ ih => simp [ih.1] at mem

theorem Flags.recover {u i j} (keep : Flags g h)
    (one : graph.Graph.slot g .Inferred = .ok (i,v))
    (two : graph.Graph.slot h .Inferred = .ok (j,u)) : Flags v u := by
  have same := keep.other
  rw [same] at two
  simp only [graph.Graph.slot,graph.Graph.fresh,lift,bind_ok] at one two
  obtain ⟨a,add,last⟩ := returned one
  obtain ⟨b,push,final⟩ := returned two
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective last)
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective final)
  refine ⟨rfl,keep.names,?_,?_,?_⟩
  · change b.val.length = a.val.length
    simp only [Host.pushedAny push,Host.pushedAny add,List.length_append,keep.count]
  · change total propertyCount b.val = total propertyCount a.val
    rw [Host.pushedAny push,Host.pushedAny add]
    simpa [total,propertyCount] using keep.cost
  intro x mem
  change x ∈ b.val at mem
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
  change ∃ y ∈ a.val, ∃ flag, x = {y with pending := flag}
  rw [Host.pushedAny add]
  rcases mem with old|rfl
  · obtain ⟨y,hit,flag,eq⟩ := keep.bodies _ old
    exact ⟨y,List.mem_append.mpr (.inl hit),flag,eq⟩
  exact ⟨_,List.mem_append.mpr (.inr (List.mem_singleton_self _)),false,rfl⟩

theorem no_unit {t cap profile ops inputs d} (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs) (image : Acquired t d profile ops inputs l)
    (idle : NoUnit l.modules) (policy : budget.Policy) :
    ∃ plain, katlang_kernel.acquire t d profile ops policy none = .ok plain ∧
      Flags plain.program l.program := by
  obtain ⟨plain,_,_,_,_,actual,path,slot,store⟩ := compare_inputs read fit image policy
  exact ⟨plain,actual,(Flags.history path idle).2.recover slot store⟩

end RustM4.Configured.Unloaded
