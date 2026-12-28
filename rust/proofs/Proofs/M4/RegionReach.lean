import Proofs.M4.RegionEdges

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order}
    {l : Option graph.Instance} {u : Group} {n : graph.Name} {m : Meter}
    {r : Store} {xs : List Part} {ns : List graph.Name}

variable {keep : graph.Instance → Bool} {i : graph.Instance} {q : Part}

/-- A module or a host parent starts its own path. -/
def Incoming (g : graph.Graph) (r : Store) (p : Part) (n : graph.Name) :=
  Relevant g p ∧ Free r p n

theorem Recorded.protects (sv : Surveyed g d root s)
    (marks : ∀ i, keep i = true ↔ Entry s.active i 0#usize ())
    (record : Recorded g d root r s.after.val m) (ok : m.failure = none)
    (here : OpenAt d root (.Body i)) (need : Input g d r (.Body i) n) :
    Protected g keep (Incoming g r) i n := by
  by_cases reset : rooted g i = true
  · exact .inl reset
  have there := (sv.reached _).mpr here.2
  rcases record.covers ok _ there reset n need with h | ⟨j,eq,decl⟩
  · exact .inr (.inr ⟨reset,h⟩)
  change some i = some j at eq
  cases eq
  have used : Used g d root n := by
    rcases need with a|⟨e,mem,free⟩
    · exact ⟨_,here.1,here.2,a⟩
    · exact record.storage.used (record.closed _ there _ mem) free
  exact .inr (.inl ⟨(marks _).mpr ((sv.listed _).mpr
    (used.listed ⟨_,here.2,rfl⟩ decl)),decl⟩)

theorem reach (table : Table g d) (sv : Surveyed g d root s)
    (marks : ∀ i, keep i = true ↔ Entry s.active i 0#usize ())
    (record : Recorded g d root r s.after.val m) (ok : m.failure = none) :
    Reach g keep (OpenAt d root) (Incoming g r) := by
  have step {i : graph.Instance} {q : Part} {n : graph.Name}
      (here : OpenAt d root (.Body i)) (edge : q ∈ destinations d (.Body i))
      (need : Free r q n) : Protected g keep (Incoming g r) i n := by
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp edge
    exact record.protects sv marks ok here (.inr ⟨e,mem,need⟩)
  constructor
  · intro f cs c here below mem
    exact here.next table (List.mem_map.mpr (below_edge table here.1 below c mem))
  · intro i t n here tar lead need
    exact record.protects sv marks ok here (.inl ⟨i,t,rfl,tar,lead,need⟩)
  · intro i n j here decl
    have edge := member_edge table here decl
    exact ⟨here.next table edge,fun _ need => step here edge need.2⟩
  · intro i t h ns e j here tar path get shape
    have edge := target_edge table here tar
    obtain ⟨head,pass⟩ := spine_path table sv record ok path (here.next table edge)
    have block := term_edge (a := bare (.Body j)) table head get (by simp [termEdges,shape])
    exact ⟨head.next table block,fun n need =>
      step here edge (pass n (record.up sv ok head trivial rfl block need.2))⟩
  · intro i p title cs c n here below mem need
    exact step here (List.mem_map.mpr (below_edge table here.1 below c mem)) need.2
  · intro f cs c n here below mem body level' need
    have live : Relevant g f.part ∧ level f.part = none := by
      generalize f.part = a at body level' ⊢
      cases a <;> simp [Relevant,level]
      · exact body _ rfl
      · exact level' _ rfl
    exact ⟨live.1,record.up sv ok here live.1 live.2
      (List.mem_map.mpr (below_edge table here.1 below c mem)) need.2⟩

end RustM4.HostRules.Regions
