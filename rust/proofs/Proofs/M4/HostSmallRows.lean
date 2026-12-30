import Proofs.M4.HostSmallArcs

/-! Empty row lists cost no link units. Count only the two row
references stored in a body and the one possible row reference
in an expression. A host level reuses the rows of its view. -/

namespace RustM4.HostRules.Small

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph
open Admit.Walk (Table Finishes Surveyed)
open Host.Storage (addresses covered)

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {d : Network} {root p q : Part} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {i j : graph.Instance} {a : graph.Algorithm}
    {e : host.Entry} {xs : List Part} {path : Path} {f : Frame}

def rowSlot (t : graph.Term) : Part :=
  match t with
  | .Capture r | .Call _ r => .Rows r false
  | .List r | .Select _ r => .Rows r true
  | .Dot _ _ _ (some r) _ => .Rows r false
  | _ => .Rows 0#usize false

def rows (g : graph.Graph) : List Part :=
  g.bodies.val.map (fun b => .Rows b.opens false) ++
  g.bodies.val.map (fun b => .Rows b.output false) ++
  g.nodes.val.map (fun x => rowSlot x.term)

def slots (g : graph.Graph) : List Part :=
  (addresses g.bodies).map preflight.Part.Body ++ (addresses g.levels).map preflight.Part.Level ++
  (addresses g.nodes).map preflight.Part.Expr ++
  (addresses g.patterns).map preflight.Part.Head ++ (addresses g.patterns).map preflight.Part.Patterns ++
  rows g

theorem slot_length (small : Short g) : (slots g).length ≤ 24 := by
  have cap := (units small).1
  simp only [slots,rows,List.length_append,List.length_map,addresses,List.length_ofFn]
  omega

variable {r : graph.Rows} {b : Bool}

private theorem from_term {t atoms} (mem : preflight.Part.Rows r b ∈
    (termEdges t atoms).map (·.part)) : rowSlot t = .Rows r b := by
  cases t
  case Dot _ _ _ args _ =>
    cases args <;> simp [termEdges,rowEdge,bare] at mem
    obtain ⟨rfl,rfl⟩ := mem
    rfl
  all_goals simp [termEdges,rowEdge,bare] at mem
  all_goals obtain ⟨rfl,rfl⟩ := mem; rfl

private theorem no_member {ids ms} (props : List.Forall₂ (memberEdge g) ids ms)
    (edge : Arc) (mem : edge ∈ ms) : edge.part ≠ .Rows r b := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := (partner props).2 _ mem
  simp

private theorem from_body {edge : Arc} (mem : edge ∈ payload a)
    (eq : edge.part = .Rows r b) : preflight.Part.Rows r b = .Rows a.output false := by
  cases h : a.kind <;> simp [payload,h,arms] at mem
  all_goals first
    | obtain ⟨_,_,rfl|rfl⟩ := mem <;> cases eq
    | rcases mem with rfl|rfl <;> first | exact eq.symm | cases eq

theorem row (kids : Children g true p (d.children p)) (step : preflight.Part.Rows r b ∈ destinations d p) :
    preflight.Part.Rows r b ∈ rows g := by
  obtain ⟨edge,mem,eq⟩ := List.mem_map.mp step
  generalize d.children p = arcs at kids mem
  have nope (a : graph.Algorithm) : edge ∉ Structural.parents a := by
    intro hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hit
    cases eq
  cases kids with
  | body get props _ =>
    simp only [bodyEdges,↓reduceIte,List.mem_append] at mem
    rcases List.mem_cons.mp (mem.resolve_right (nope _)) with rfl|rest
    · rw [←eq]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? get)))
    rcases List.mem_append.mp rest with prop|data
    · exact (no_member props edge prop eq).elim
    rw [from_body data eq]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? get)))
  | level _ get props _ =>
    simp only [levelEdges,↓reduceIte,List.mem_append] at mem
    rcases List.mem_cons.mp (mem.resolve_right (nope _)) with rfl|prop
    · rw [←eq]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? get)))
    exact (no_member props edge prop eq).elim
  | expr get _ =>
    rw [← from_term (List.mem_map.mpr ⟨_,mem,eq⟩)]
    exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? get))
  | rows | patterns =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    cases eq
  | head =>
    cases List.mem_singleton.mp mem
    cases eq

end RustM4.HostRules.Small
