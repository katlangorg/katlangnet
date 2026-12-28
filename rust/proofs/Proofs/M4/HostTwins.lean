import Proofs.M4.HostRecords
import Proofs.M4.HeadTotal
import Proofs.M4.TreePlaces
import Relations.M4.HostImage

/-! A submission in the domain of the canonical model has a canonical
program. The parts are read in the order in which they finish, so the parts
below a part have their trees before the part itself is read. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open KatLang (Algorithm Expr PropDef CondBranch ScopeCtx Ident)
open CoreTree (Item)
open Structural ParentGraph Admit.Walk

variable {g : graph.Graph} {acc : List host.Access} {word : graph.Name → String}
  {d : Network} {root : preflight.Part}

/-- This part has a tree. -/
def Grows (g : graph.Graph) (acc : List host.Access) (word : graph.Name → String)
    (p : preflight.Part) : Prop := ∃ x, Twin g acc word p x

theorem Grows.expr {n : graph.Node} (h : Grows g acc word (.Expr n)) :
    ∃ e, View g acc word (.node n) (.expr e) := by
  obtain ⟨_,_|_⟩ := h
  exact ⟨_,‹_›⟩

theorem Grows.rows {r : graph.Rows} {b : Bool} (h : Grows g acc word (.Rows r b)) :
    ∃ es, View g acc word (.bundle r) (.rows es) := by
  obtain ⟨_,h⟩ := h
  cases h
  exact ⟨_,‹_›⟩

theorem Grows.body {i : graph.Instance} (h : Grows g acc word (.Body i)) :
    ∃ a, View g acc word (.body i) (.body a) := by
  obtain ⟨_,h⟩ := h
  cases h
  exact ⟨_,‹_›⟩

theorem Grows.level {q : graph.Parent} (h : Grows g acc word (.Level q)) :
    ∃ s, View g acc word (.parent (some q)) (.parent (some s)) := by
  obtain ⟨_,h⟩ := h
  cases h
  exact ⟨_,‹_›⟩

theorem rows_grow {xs : List graph.Node} (below : ∀ n ∈ xs, Grows g acc word (.Expr n)) :
    ∃ es, View g acc word (.rows xs) (.rows es) := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons n xs ih =>
    obtain ⟨e,first⟩ := (below n List.mem_cons_self).expr
    obtain ⟨es,rest⟩ := ih fun m mem => below m (List.mem_cons_of_mem _ mem)
    exact ⟨e::es,.cons first rest⟩

theorem links_grow {xs : List graph.Link} (steps : ∀ x ∈ xs, Host.Shape.Step x)
    (below : ∀ x ∈ xs, Grows g acc word (.Expr x.operand)) :
    ∃ ls, View g acc word (.links xs) (.links ls) := by
  induction xs with
  | nil => exact ⟨[],.links_nil⟩
  | cons x xs ih =>
    obtain ⟨op,step⟩ := steps x List.mem_cons_self
    obtain ⟨e,first⟩ := (below x List.mem_cons_self).expr
    obtain ⟨ls,rest⟩ := ih (fun y mem => steps y (List.mem_cons_of_mem _ mem))
      fun y mem => below y (List.mem_cons_of_mem _ mem)
    exact ⟨⟨op,e⟩::ls,.links_cons step first rest⟩

/-- Every name of the table is worded. -/
def Lettered (g : graph.Graph) (word : graph.Name → String) : Prop :=
  ∀ n : graph.Name, n.val < g.names.words.val.length → Worded g word n

/-- One expression, once its operands have trees. -/
theorem term_grows {n : graph.Node} {v : graph.Expression} {atoms : List Ownership.Address}
    {count : Nat} (get : g.nodes.val[n.val]? = some v) (form : Host.Shape.Term v.term)
    (bound : Host.Bounds.Term g count v.term) (letters : Lettered g word)
    (steps : ∀ c ∈ g.links.val, ∀ x ∈ c.val, Host.Shape.Step x)
    (whole : ∀ x, v.term = .Number x → ∃ i, Heads.Integer x i)
    (kids : Ownership.children g v.term = some atoms)
    (below : ∀ e ∈ termEdges v.term atoms, Grows g acc word e.part) :
    Grows g acc word (.Expr n) := by
  obtain ⟨term,site,extent⟩ := v
  suffices h : ∃ e, View g acc word (.term term) (.expr e) from
    ⟨.expr h.choose,.expr (.node get h.choose_spec)⟩
  dsimp only at form bound whole kids below
  cases term with
  | Number x => exact ⟨_,.number (whole x rfl).choose_spec⟩
  | Text n b =>
    cases form
    exact ⟨_,.text (letters n bound)⟩
  | Boolean b => exact ⟨_,.bool⟩
  | Empty => exact ⟨_,.empty⟩
  | Read n => exact ⟨_,.read (letters n bound)⟩
  | Parameter n => exact ⟨_,.parameter (letters n bound)⟩
  | Hole => cases form
  | Grace => cases form
  | Block i =>
    obtain ⟨a,view⟩ := (below (bare (.Body i)) (by simp [termEdges])).body
    exact ⟨_,.block view⟩
  | Capture r =>
    obtain ⟨es,view⟩ := (below (bare (.Rows r false)) (by simp [termEdges])).rows
    exact ⟨_,.capture view⟩
  | List r =>
    obtain ⟨es,view⟩ := (below (bare (.Rows r true)) (by simp [termEdges])).rows
    exact ⟨_,.list view⟩
  | Call i r =>
    obtain ⟨f,one⟩ := (below (rowEdge i) (by simp [termEdges])).expr
    obtain ⟨es,two⟩ := (below (bare (.Rows r false)) (by simp [termEdges])).rows
    exact ⟨_,.call one two⟩
  | Select i r =>
    obtain ⟨f,one⟩ := (below (rowEdge i) (by simp [termEdges])).expr
    obtain ⟨es,two⟩ := (below (bare (.Rows r true)) (by simp [termEdges])).rows
    exact ⟨_,.project one two⟩
  | Dot i m s args k =>
    obtain ⟨_,named,_⟩ := bound
    obtain ⟨f,one⟩ := (below (rowEdge i) (by simp [termEdges])).expr
    obtain ⟨e,two⟩ := (below (rowEdge k) (by simp [termEdges])).expr
    cases args with
    | none => exact ⟨_,.dot (letters m named) one two .absent⟩
    | some r =>
      obtain ⟨es,three⟩ := (below (bare (.Rows r false)) (by simp [termEdges])).rows
      exact ⟨_,.dot (letters m named) one two (.present three)⟩
  | Spread i s =>
    cases kids
    obtain ⟨f,one⟩ := (below (rowEdge i) (by simp [termEdges,Ownership.tagged])).expr
    exact ⟨_,.spread one⟩
  | Unary k i =>
    cases kids
    obtain ⟨op,known⟩ := form
    obtain ⟨f,one⟩ := (below (rowEdge i) (by simp [termEdges,Ownership.tagged])).expr
    exact ⟨_,.unary known one⟩
  | Binary k i j =>
    cases kids
    obtain ⟨op,known⟩ := form
    obtain ⟨f,one⟩ := (below (rowEdge i) (by simp [termEdges,Ownership.tagged])).expr
    obtain ⟨e,two⟩ := (below (rowEdge j) (by simp [termEdges,Ownership.tagged])).expr
    exact ⟨_,.binary known one two⟩
  | Comparison i c =>
    obtain ⟨ls,row,rfl⟩ := Option.map_eq_some_iff.mp kids
    obtain ⟨f,one⟩ := (below (rowEdge i) (by simp [termEdges,Ownership.tagged])).expr
    obtain ⟨ks,two⟩ := links_grow (steps ls (List.mem_of_getElem? row)) fun x mem =>
      below (rowEdge x.operand) (by
        simp only [termEdges,List.map_cons,List.map_map,List.mem_cons]
        exact .inr (List.mem_map.mpr ⟨x,mem,rfl⟩))
    exact ⟨_,.comparison one (.chain row two)⟩

/-! Pattern groups. -/

/-- The names of one pattern, with no waiting binder. -/
structure Ready (g : graph.Graph) (word : graph.Name → String) (p : graph.Pattern) : Prop where
  bind : ∀ b, p.kind = .Bind b → b.hole = false ∧ Worded g word b.name
  text : ∀ n, p.kind = .Text n → Worded g word n

theorem parameters_grow {o : Bool} {ps : List graph.Pattern} {xs : List HeadRules.Item}
    (u : HeadRules.Unfold g o ps xs) : (∀ x ∈ xs, HeadRules.literal x.pattern = false) →
      (∀ x ∈ xs, Ready g word x.pattern) → ∃ ys, Parameters g word ps ys := by
  induction u with
  | nil => exact fun _ _ => ⟨[],.nil⟩
  | @cons o p ps inner below rest read _ _ ih₁ ih₂ =>
    intro plain ready
    obtain ⟨ys,tail⟩ := ih₂
      (fun x mem => plain x (List.mem_cons_of_mem _ (List.mem_append_right _ mem)))
      fun x mem => ready x (List.mem_cons_of_mem _ (List.mem_append_right _ mem))
    obtain ⟨zs,down⟩ := ih₁
      (fun x mem => plain x (List.mem_cons_of_mem _ (List.mem_append_left _ mem)))
      fun x mem => ready x (List.mem_cons_of_mem _ (List.mem_append_left _ mem))
    have here := plain _ List.mem_cons_self
    have own := ready _ List.mem_cons_self
    dsimp only at here own
    cases kind : p.kind with
    | Bind b =>
      obtain ⟨hole,named⟩ := own.bind b kind
      exact ⟨_,.capture kind hole named tail⟩
    | Sequence j =>
      rw [Patterns.child,kind] at read
      obtain ⟨v,get,rfl⟩ := read
      exact ⟨_,.sequence kind get down tail⟩
    | List j =>
      rw [Patterns.child,kind] at read
      obtain ⟨v,get,rfl⟩ := read
      exact ⟨_,.list kind get down tail⟩
    | Unpack j =>
      rw [Patterns.child,kind] at read
      obtain ⟨v,get,rfl⟩ := read
      exact ⟨_,.unpacking kind get down tail⟩
    | Number | Text | Boolean => simp [HeadRules.literal,kind] at here

theorem arguments_grow {o : Bool} {ps : List graph.Pattern} {xs : List HeadRules.Item}
    (u : HeadRules.Unfold g o ps xs) : (∀ x ∈ xs, Clausal x.pattern) →
      (∀ x ∈ xs, Ready g word x.pattern) → ∃ ys, Arguments g word ps ys := by
  induction u with
  | nil => exact fun _ _ => ⟨[],.nil⟩
  | @cons o p ps inner below rest read _ _ ih₁ ih₂ =>
    intro clausal ready
    obtain ⟨ys,tail⟩ := ih₂
      (fun x mem => clausal x (List.mem_cons_of_mem _ (List.mem_append_right _ mem)))
      fun x mem => ready x (List.mem_cons_of_mem _ (List.mem_append_right _ mem))
    obtain ⟨zs,down⟩ := ih₁
      (fun x mem => clausal x (List.mem_cons_of_mem _ (List.mem_append_left _ mem)))
      fun x mem => ready x (List.mem_cons_of_mem _ (List.mem_append_left _ mem))
    have here := clausal _ List.mem_cons_self
    have own := ready _ List.mem_cons_self
    dsimp only at here own
    cases kind : p.kind with
    | Bind b =>
      obtain ⟨hole,named⟩ := own.bind b kind
      rw [Clausal,kind] at here
      cases mode : b.mode with
      | Meta => exact (here mode).elim
      | Normal => exact ⟨_,.bind (c := false) kind hole mode named tail⟩
      | Collecting => exact ⟨_,.bind (c := true) kind hole mode named tail⟩
    | Sequence j =>
      rw [Patterns.child,kind] at read
      obtain ⟨v,get,rfl⟩ := read
      exact ⟨_,.sequence kind get down tail⟩
    | List j =>
      rw [Patterns.child,kind] at read
      obtain ⟨v,get,rfl⟩ := read
      exact ⟨_,.list kind get down tail⟩
    | Unpack j => rw [Clausal,kind] at here; exact here.elim
    | Number n =>
      rw [Clausal,kind] at here
      exact ⟨_,.integer kind here.choose_spec tail⟩
    | Text n => exact ⟨_,.string kind (own.text n kind) tail⟩
    | Boolean b => exact ⟨_,.bool kind tail⟩

theorem names_grow {ps : List graph.Pattern} (simple : ∀ p ∈ ps, Host.Shape.Simple p)
    (ready : ∀ p ∈ ps, Ready g word p) : ∃ xs, Named g word ps xs := by
  induction ps with
  | nil => exact ⟨[],.nil⟩
  | cons p ps ih =>
    obtain ⟨xs,rest⟩ := ih (fun q mem => simple q (List.mem_cons_of_mem _ mem))
      fun q mem => ready q (List.mem_cons_of_mem _ mem)
    obtain ⟨b,kind,hole,mode⟩ := simple p List.mem_cons_self
    exact ⟨_,.cons kind hole mode ((ready p List.mem_cons_self).bind b kind).2 rest⟩

end RustM4.HostTree
