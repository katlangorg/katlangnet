import Proofs.M4.CorePlaces
import Proofs.M4.TreeUnique

/-! Every place of the canonical tree stands for one part of the
submission. The patterns of a head have no place below them. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open KatLang (Algorithm Expr PropDef CondBranch ScopeCtx Ident)
open HostRules (Path)
open CoreTree (Item Job plain places)
open Structural ParentGraph Admit.Walk

variable {g : graph.Graph} {acc : List host.Access} {word : graph.Name → String}
  {l : Admit.Labels} {d : Network} {root p q : preflight.Part}

theorem below_parts (p : Path) (names : List graph.Name) (t : Option graph.Name) (arcs : List Arc) :
    (HostRules.below p names t arcs).map (·.part) = arcs.map (·.part) := by
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map,HostRules.below,List.getElem?_mapIdx,List.getElem?_map]
  cases arcs[k]? <;> rfl

/-- The chain of a supplied parent has a context, whatever the stored
paths leave out. -/
theorem level_linked (s : ScopeCtx) : ∀ {q}, View g acc word (.parent (some q)) (.parent (some s)) →
    Linked g acc word (fun _ => false) (fun _ => True) [] s.staticChain := by
  induction size : sizeOf s using Nat.strongRecOn generalizing s with
  | ind k ih =>
    subst size
    intro q view
    cases view with
    | @level _ v a ps xs os ds s get _ _ whole _ _ _ _ _ props up =>
      have shown : Shown g acc word v.view (.mk none [] os ds [] none) :=
        ⟨a,whole.stored,whole.live,whole.«local»,props⟩
      have bare : HostRules.inside g (fun _ => false) v.view [] = [] := by
        simp [HostRules.inside,HostRules.outside]
      rw [chain_shape,←bare]
      cases s with
      | none => exact Linked.enter (S := fun _ => True) linked_nil shown trivial
      | some s =>
        generalize a.parent = o at up
        cases o with
        | none => cases up
        | some q' =>
          refine Linked.enter (S := fun _ => True) (ih _ ?_ s rfl up) shown trivial
          simp only [ScopeCtx.mk.sizeOf_spec,Option.some.sizeOf_spec]
          omega

/-- The patterns of a head. No name is declared in them, and nothing below
them is an algorithm. -/
def Silent : preflight.Part → Prop
  | .Head _ | .Patterns _ => True
  | _ => False

theorem rows_each {xs : List graph.Node} {es : List Expr} (view : View g acc word (.rows xs) (.rows es)) :
    List.Forall₂ (fun n e => View g acc word (.node n) (.expr e)) xs es := by
  induction xs generalizing es with
  | nil => cases view; exact .nil
  | cons x xs ih =>
    cases view with
    | cons row rows => exact .cons row (ih rows)

/-- The parts below a part and the items below its canonical form are the
same, one by one. -/
theorem twin_below (table : Table g d) (here : p ∈ d.nodes) {x : Item} (twin : Twin g acc word p x)
    (loud : ¬Silent p) :
    List.Forall₂ (Twin g acc word) (destinations d p) (CoreTree.parts x) := by
  let l : Admit.Labels := ⟨word,fun _ => "",fun _ => ""⟩
  have drop {fs : List HostRules.Frame} {js : List Job}
      (h : List.Forall₂ (Pair g acc l (fun _ => false) fun _ => True) fs js) :
      List.Forall₂ (Twin g acc word) (fs.map (·.part)) (js.map (·.item)) :=
    List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (h.imp fun _ _ h => h.twin))
  have kids := table.read _ here
  rw [destinations]
  generalize d.children p = cs at kids
  cases twin with
  | expr view =>
    rw [CoreTree.parts,CoreTree.below,List.map_map]
    exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (terms_pair view kids))
  | rows view =>
    cases kids with
    | rows get =>
      cases view with
      | bundle get' rows =>
        rw [get] at get'
        cases get'
        rw [CoreTree.parts,CoreTree.below,List.map_map,List.map_map]
        exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
          ((rows_each rows).imp fun _ _ h => .expr h))
  | @body i a view =>
    cases kids with
    | @body _ x ms get props size =>
      obtain ⟨names,named⟩ := HostRules.names_total (a := x) (g := g) (HostRules.known_members props)
      have := drop (body_pair (l := l) (keep := fun _ => false) (S := fun _ => True) view get
        (.body get props size) named (p := []) (c := []) (t := none) (k := plain)
        ⟨[i],rfl,.cons (shown_body view) .nil,by simp⟩ rfl)
      rwa [below_parts] at this
  | @level q s view =>
    cases kids with
    | @level _ v x ms get stored' props size =>
      obtain ⟨names,named⟩ := HostRules.names_total (a := x) (g := g) (HostRules.known_members props)
      have := drop (level_pair (l := l) (keep := fun _ => false) (S := fun _ => True) view get stored'
        (.level get stored' props size) named (p := []) (c := []) (k := plain) (level_linked s view))
      rwa [below_parts] at this
  | head | patterns => exact (loud trivial).elim

theorem silent_below (table : Table g d) (here : p ∈ d.nodes) (quiet : Silent p) :
    ∀ q ∈ destinations d p, Silent q := by
  have kids := table.read _ here
  rw [destinations]
  generalize d.children p = cs at kids
  intro q mem
  obtain ⟨e,there,rfl⟩ := List.mem_map.mp mem
  cases kids with
  | patterns =>
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp there
    trivial
  | head =>
    cases List.mem_singleton.mp there
    trivial
  | body | level | expr | rows => cases quiet

theorem forall_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {y : β} (mem : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases mem
  | cons first _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,List.mem_cons_self,first⟩
    · obtain ⟨x,there,r⟩ := ih mem
      exact ⟨x,List.mem_cons_of_mem _ there,r⟩

/-- Every place stands for a part that the submission reaches. -/
theorem places_twin (table : Table g d) {x : Item} :
    ∀ {p}, p ∈ d.nodes → Twin g acc word p x →
      ∀ y ∈ places x, ∃ q, Reached d p q ∧ q ∈ d.nodes ∧ Twin g acc word q y := by
  induction x using CoreTree.grow with
  | step x ih =>
    intro p here twin y mem
    rw [CoreTree.places_eq] at mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨p,.here,here,twin⟩
    · obtain ⟨z,below',mem⟩ := List.mem_flatMap.mp mem
      by_cases quiet : Silent p
      · cases twin with
        | head | patterns => cases below'
        | expr | rows | body | level => cases quiet
      · obtain ⟨q,edge,twin'⟩ := forall_right (twin_below table here twin quiet) below'
        have there : q ∈ d.nodes := by
          obtain ⟨e,mem,rfl⟩ := List.mem_map.mp edge
          exact table.closed _ here e mem
        obtain ⟨r,reach,inside',twin''⟩ := ih z below' there twin' y mem
        refine ⟨r,?_,inside',twin''⟩
        clear twin'' inside' mem
        induction reach with
        | here => exact .next .here edge
        | next _ edge ih => exact .next ih edge

theorem twin_one {x y : Item} (h : Twin g acc word p x) (h' : Twin g acc word p y) : x = y := by
  cases h with
  | expr v => cases h' with | expr w => cases view_one v w; rfl
  | rows v => cases h' with | rows w => cases view_one v w; rfl
  | body v => cases h' with | body w => cases view_one v w; rfl
  | level v => cases h' with | level w => cases view_one v w; rfl
  | head => cases h'; rfl
  | patterns => cases h'; rfl

end RustM4.HostTree
