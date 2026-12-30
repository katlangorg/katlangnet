import Proofs.M4.HeadFamily
import Relations.M4.DeclarationOrder

/-! Every head of a submission unfolds. A group is finished before the
heads that open it, so the unfolding ends. The head rules of an algorithm
therefore always give an answer. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural HeadRules ParentGraph
open Admit.Walk (Table Finishes)

/-- Room for the names and groups of all heads, and a stored output row
for every algorithm. -/
structure Stocked (g : graph.Graph) (w : Nat) : Prop where
  fits : Fits g w
  rows : ∀ a ∈ g.bodies.val, a.output.val < g.rows.val.length
  names : ∀ ps ∈ g.patterns.val, ∀ q ∈ ps.val, ∀ b, capture q = some b → b.name.val < w

variable {g : graph.Graph} {d : Network} {w : Nat} {xs : List Part} {i : graph.Instance}
  {q : graph.Patterns} {h : Heads} {rows : Assoc.Rows Found} {n : Option graph.Name}
  {keep : graph.Instance → Bool} {p : Path}

theorem finished_below (fin : Finishes d xs) : ∀ p ∈ xs, ∀ e ∈ d.children p, e.part ∈ xs := by
  induction fin with
  | start => simp
  | next _ under ih =>
    intro q mem e edge
    rcases List.mem_append.mp mem with old|last
    · exact List.mem_append_left _ (ih q old e edge)
    · cases List.mem_singleton.mp last
      exact List.mem_append_left _ (under e edge)

theorem forest {v : List graph.Pattern}
    (inner : ∀ p ∈ v, ∃ ps, Patterns.Contents g (Patterns.child p) ps ∧
      ∃ items, Unfold g false ps items ∧ ∀ x ∈ items, ∃ ps ∈ g.patterns.val, x.pattern ∈ ps.val)
    (stored : ∀ p ∈ v, ∃ ps ∈ g.patterns.val, p ∈ ps.val) (o : Bool) :
    ∃ items, Unfold g o v items ∧ ∀ x ∈ items, ∃ ps ∈ g.patterns.val, x.pattern ∈ ps.val := by
  induction v with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons p v ih =>
    obtain ⟨ps,read,below,unfold,within⟩ := inner p List.mem_cons_self
    obtain ⟨rest,tail,all⟩ := ih (fun q m => inner q (List.mem_cons_of_mem _ m))
      (fun q m => stored q (List.mem_cons_of_mem _ m))
    refine ⟨_,.cons read unfold tail,?_⟩
    intro x mem
    simp only [List.mem_cons,List.mem_append] at mem
    rcases mem with rfl|mem|mem
    · exact stored p List.mem_cons_self
    · exact within x mem
    · exact all x mem

theorem groups_of_children (readers : ∀ p ∈ d.nodes, Children g true p (d.children p))
    (fin : Finishes d xs) (inside : xs ⊆ d.nodes) :
    ∀ q, preflight.Part.Patterns q ∈ xs → ∃ v, g.patterns.val[q.val]? = some v ∧ ∀ o, ∃ items,
      Unfold g o v.val items ∧ ∀ x ∈ items, ∃ ps ∈ g.patterns.val, x.pattern ∈ ps.val := by
  induction fin with
  | start => simp
  | @next xs p _ under ih =>
    intro q mem
    rcases List.mem_append.mp mem with old|last
    · exact ih (fun _ h => inside (List.mem_append_left _ h)) q old
    · have eq := List.mem_singleton.mp last
      subst eq
      have read := readers _ (inside mem)
      generalize d.children (.Patterns q) = cs at read under
      cases read with
      | @patterns _ v get =>
        refine ⟨v,get,forest ?_ ?_⟩
        · intro p there
          cases down : Patterns.child p with
          | none => exact ⟨[],rfl,[],.nil,by simp⟩
          | some c =>
            have edge : subgroup p = bare (.Patterns c) := by
              unfold Patterns.child at down
              cases kind : p.kind <;> simp_all [subgroup]
            have below := under (subgroup p) (List.mem_map.mpr ⟨p,there,rfl⟩)
            rw [edge] at below
            obtain ⟨v',get',all⟩ := ih (fun _ h => inside (List.mem_append_left _ h)) c below
            obtain ⟨items,unfold,within⟩ := all false
            exact ⟨v'.val,⟨v',get',rfl⟩,items,unfold,within⟩
        · intro p there
          exact ⟨v,List.mem_of_getElem? get,there⟩

theorem headed_of_children (readers : ∀ p ∈ d.nodes, Children g true p (d.children p))
    (stock : Stocked g w) (fin : Finishes d xs)
    (inside : xs ⊆ d.nodes) (mem : preflight.Part.Patterns q ∈ xs) : Headed g w q := by
  obtain ⟨v,get,all⟩ := groups_of_children (d := d) readers fin inside q mem
  obtain ⟨items,unfold,within⟩ := all true
  refine ⟨v,items,get,unfold,?_⟩
  intro b hit
  obtain ⟨x,there,eq⟩ := List.mem_filterMap.mp hit
  obtain ⟨ps,row,here⟩ := within x there
  exact stock.names ps row _ here b eq

theorem counted_of_children (readers : ∀ p ∈ d.nodes, Children g true p (d.children p))
    (stock : Stocked g w) (mem : preflight.Part.Body i ∈ d.nodes) :
    ∃ k, Rows g i k := by
  have read := readers _ mem
  generalize d.children (.Body i) = cs at read
  cases read with
  | @body _ a ms stored _ _ =>
    by_cases tar : target g i = none
    · have lt := stock.rows a (List.mem_of_getElem? stored)
      exact ⟨Slice.len (alloc.vec.Vec.deref g.rows.val[a.output.val]),
        .written stored tar (List.getElem?_eq_getElem lt) (by simp)⟩
    · exact ⟨1#usize,.«alias» tar rfl⟩

theorem clauses_of_children (readers : ∀ p ∈ d.nodes, Children g true p (d.children p))
    (stock : Stocked g w) (fin : Finishes d xs)
    (inside : xs ⊆ d.nodes) {arms : List graph.Arm}
    (parts : ∀ b ∈ arms, preflight.Part.Patterns b.patterns ∈ xs ∧ preflight.Part.Body b.body ∈ xs) :
    ∃ cs, List.Forall₂ (Read g) arms cs := by
  induction arms with
  | nil => exact ⟨[],.nil⟩
  | cons b arms ih =>
    obtain ⟨cs,all⟩ := ih fun x m => parts x (List.mem_cons_of_mem _ m)
    obtain ⟨head,under⟩ := parts b List.mem_cons_self
    obtain ⟨v,get,unfold⟩ := groups_of_children (d := d) readers fin inside _ head
    obtain ⟨items,forest,_⟩ := unfold true
    obtain ⟨k,out⟩ := counted_of_children (d := d) readers stock (inside under)
    exact ⟨⟨v.val,items,Slice.len (alloc.vec.Vec.deref v),k⟩::cs,
      .cons ⟨⟨v,get,rfl⟩,forest,by simp,out⟩ all⟩

/-- The head rules of one algorithm of the submission. An alias has none. -/
theorem heads_check_of_children (readers : ∀ p ∈ d.nodes, Children g true p (d.children p))
    (stock : Stocked g w) (fin : Finishes d xs)
    (inside : xs ⊆ d.nodes) (mem : preflight.Part.Body i ∈ xs) (k : Kept g h rows) :
    ∃ v h' rows', admission.invariants.Heads.check h g i n = .ok (v,h') ∧ Kept g h' rows' ∧
      (target g i = none → Breaks g keep i p n v) ∧ (target g i ≠ none → v = none) := by
  have under := finished_below fin _ mem
  have read := readers _ (inside mem)
  generalize d.children (.Body i) = cs at read under
  cases read with
  | @body _ a ms stored props _ =>
    have get : graph.Graph.body g i = .ok a := (Admit.body_iff ..).mpr stored
    have row : g.rows.val[a.output.val]? = some _ :=
      List.getElem?_eq_getElem (stock.rows a (List.mem_of_getElem? stored))
    have single {b : Bool} (kind : signed a.kind = some b) :
        ∃ v h' rows', admission.invariants.Heads.check h g i n = .ok (v,h') ∧ Kept g h' rows' ∧
          (target g i = none → Breaks g keep i p n v) ∧ (target g i ≠ none → v = none) := by
      have edge : bare (.Patterns a.parameters) ∈ bodyEdges a ms true := by
        cases shape : a.kind <;> simp [signed,shape] at kind <;>
          simp [bodyEdges,contents,payload,shape]
      obtain ⟨v,h',rows',run,kept,breaks⟩ :=
        single_head stock.fits k stored kind (headed_of_children (d := d) readers stock fin inside (under _ edge)) row
      refine ⟨v,h',rows',run,kept,fun _ => breaks,fun has => (has ?_).elim⟩
      cases shape : a.kind <;> simp [signed,shape] at kind <;> simp [target,body,stored,shape]
    cases kind : a.kind with
    | Inferred => exact single (by rw [kind]; rfl)
    | Written => exact single (by rw [kind]; rfl)
    | Branch => exact single (by rw [kind]; rfl)
    | Family =>
      have parts : ∀ b ∈ a.arms.val, preflight.Part.Patterns b.patterns ∈ xs ∧ preflight.Part.Body b.body ∈ xs := by
        intro b there
        have arc (e : Arc) (one : e = bare (.Head b.patterns) ∨ e = bare (.Body b.body)) :
            e ∈ bodyEdges a ms true := by
          have : e ∈ arms a.arms.val :=
            List.mem_flatMap.mpr ⟨b,there,by rcases one with rfl|rfl <;> simp⟩
          simp [bodyEdges,contents,payload,kind,this]
        have head : preflight.Part.Head b.patterns ∈ xs := under _ (arc _ (.inl rfl))
        have read := readers _ (inside head)
        have down := finished_below fin _ head
        generalize d.children (.Head b.patterns) = es at read down
        cases read
        exact ⟨down (bare (.Patterns b.patterns)) (by simp),under _ (arc _ (.inr rfl))⟩
      obtain ⟨cs,all⟩ := clauses_of_children (d := d) readers stock fin inside parts
      obtain ⟨v,h',rows',run,kept,breaks⟩ := family stock.fits k stored kind
        (fun b there => headed_of_children (d := d) readers stock fin inside (parts b there).1) all
      exact ⟨v,h',rows',run,kept,fun _ => breaks,
        fun has => (has (by simp [target,body,stored,kind])).elim⟩
    | Alias t r f =>
      refine ⟨none,h,rows,?_,k,fun no => ?_,fun _ => rfl⟩
      · rw [admission.invariants.Heads.check,get,bind_ok]
        simp only [kind]
      · simp [target,body,stored,kind] at no
    | Native c =>
      refine ⟨none,h,rows,?_,k,fun _ => .native stored kind,fun _ => rfl⟩
      rw [admission.invariants.Heads.check,get,bind_ok]
      simp only [kind]

/- Preserve the host interface. Host callers supply a full admission table. -/
theorem groups (table : Table g d) (fin : Finishes d xs) (inside : xs ⊆ d.nodes) :
    ∀ q, preflight.Part.Patterns q ∈ xs → ∃ v, g.patterns.val[q.val]? = some v ∧ ∀ o, ∃ items,
      Unfold g o v.val items ∧ ∀ x ∈ items, ∃ ps ∈ g.patterns.val, x.pattern ∈ ps.val :=
  groups_of_children (d := d) table.read fin inside

theorem headed (table : Table g d) (stock : Stocked g w) (fin : Finishes d xs)
    (inside : xs ⊆ d.nodes) (mem : preflight.Part.Patterns q ∈ xs) : Headed g w q :=
  headed_of_children (d := d) table.read stock fin inside mem

theorem counted (table : Table g d) (stock : Stocked g w) (mem : preflight.Part.Body i ∈ d.nodes) :
    ∃ k, Rows g i k :=
  counted_of_children (d := d) table.read stock mem

theorem clauses (table : Table g d) (stock : Stocked g w) (fin : Finishes d xs)
    (inside : xs ⊆ d.nodes) {arms : List graph.Arm}
    (parts : ∀ b ∈ arms, preflight.Part.Patterns b.patterns ∈ xs ∧ preflight.Part.Body b.body ∈ xs) :
    ∃ cs, List.Forall₂ (Read g) arms cs :=
  clauses_of_children (d := d) table.read stock fin inside parts

theorem heads_check (table : Table g d) (stock : Stocked g w) (fin : Finishes d xs)
    (inside : xs ⊆ d.nodes) (mem : preflight.Part.Body i ∈ xs) (k : Kept g h rows) :
    ∃ v h' rows', admission.invariants.Heads.check h g i n = .ok (v,h') ∧ Kept g h' rows' ∧
      (target g i = none → Breaks g keep i p n v) ∧ (target g i ≠ none → v = none) :=
  heads_check_of_children (d := d) table.read stock fin inside mem k

end RustM4.HostRules
