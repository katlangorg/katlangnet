import Proofs.M4.SourceSheetProgramsEntry

/-! Fragment graphs are shallow. Each step costs at most twelve units of
the structural budget, in both of its profiles. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {q : Profile} {d : Diagram}

/-- A part whose subtree has at most `k` levels below it. -/
inductive Low (g : graph.Graph) : Part → Nat → Prop where
  | leaf {n : graph.Node} {e k} : g.nodes.val[n.val]? = some e →
      (∀ xs, Ownership.children g e.term = some xs → termEdges e.term xs = []) → Low g (.Expr n) k
  | call {n : graph.Node} {e f r k} : g.nodes.val[n.val]? = some e → e.term = .Call f r →
      Low g (.Expr f) k → Low g (.Rows r false) k → Low g (.Expr n) (k+1)
  | spread {n : graph.Node} {e c s k} : g.nodes.val[n.val]? = some e → e.term = .Spread c s →
      Low g (.Expr c) k → Low g (.Expr n) (k+1)
  | block {n : graph.Node} {e i k} : g.nodes.val[n.val]? = some e → e.term = .Block i →
      Low g (.Body i) k → Low g (.Expr n) (k+1)
  | rows {r : graph.Rows} {v b k} : g.rows.val[r.val]? = some v →
      (∀ x ∈ v.val, Low g (.Expr x) k) → Low g (.Rows r b) (k+1)
  | patterns {i : graph.Patterns} {v k} : g.patterns.val[i.val]? = some v →
      (∀ x ∈ v.val, Low g (subgroup x).part k) → Low g (.Patterns i) (k+1)
  | body {i : graph.Instance} {a : graph.Algorithm} {k} : g.bodies.val[i.val]? = some a →
      (payload a = [bare (.Rows a.output false),bare (.Patterns a.parameters)]) →
      (∀ m ∈ a.properties.val, ∀ p, g.members.val[m.val]? = some p → Low g (.Body p.body) k) →
      Low g (.Rows a.opens false) k → Low g (.Rows a.output false) k →
      Low g (.Patterns a.parameters) k → Low g (.Body i) (k+1)

private theorem light (layout : Layout g q d) {p} (inside : p ∈ d.nodes) : d.weight p ≤ 4 := by
  obtain ⟨_,c⟩ := layout.charges p inside none
  generalize d.weight p = w at c
  cases c with
  | body | level | rows => omega
  | @expr _ e _ =>
    generalize e.term = x
    cases x <;> cases q <;> simp only [frames] <;> try omega
    all_goals rename_i a _; cases a <;> simp
  | @head _ v _ =>
    unfold branch
    split
    · split <;> omega
    · omega
  | patterns => omega

private theorem short (layout : Layout g q d) {p} (inside : p ∈ d.nodes) {e} (hit : e ∈ d.edges p) :
    d.extra p e.part ≤ 8 := by
  rw [layout.bridges p inside e hit]
  unfold bridge
  repeat' split
  all_goals omega

private theorem owned {ms : List graph.Member} {es k} (rel : List.Forall₂ (memberEdge g) ms es)
    (each : ∀ m ∈ ms, ∀ p, g.members.val[m.val]? = some p → Low g (.Body p.body) k) :
    ∀ e ∈ es, Low g e.part k := by
  induction rel with
  | nil => simp
  | cons head _ ih =>
    intro e hit
    rcases List.mem_cons.mp hit with rfl|later
    · obtain ⟨p,_,read,_,rfl⟩ := head
      exact each _ (List.mem_cons_self ..) _ read
    · exact ih (fun m h => each m (List.mem_cons_of_mem _ h)) e later

/-- Every edge of a shallow part leads one level down. -/
private theorem next (layout : Layout g q d) (flat : g.levels.val = []) {p k} (low : Low g p k)
    (inside : p ∈ d.nodes) : ∀ e ∈ d.edges p, ∃ j, j < k ∧ Low g e.part j := by
  have arcs := layout.arcs p inside
  have closed := layout.closed p inside
  generalize d.edges p = es at arcs closed
  unfold Inspected at arcs
  cases low with
  | leaf read none_ =>
    cases arcs with
    | expr again parts =>
      cases Option.some.inj (read.symm.trans again)
      rw [none_ _ parts]
      simp
  | call read term callee row =>
    cases arcs with
    | expr again parts =>
      cases Option.some.inj (read.symm.trans again)
      intro e hit
      simp only [term,termEdges,List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with rfl|rfl
      · exact ⟨_,Nat.lt_succ_self _,callee⟩
      · exact ⟨_,Nat.lt_succ_self _,row⟩
  | spread read term child =>
    cases arcs with
    | expr again parts =>
      cases Option.some.inj (read.symm.trans again)
      intro e hit
      rw [term] at parts hit
      cases Option.some.inj parts
      simp only [termEdges,List.map_cons,List.map_nil,List.mem_singleton] at hit
      subst hit
      exact ⟨_,Nat.lt_succ_self _,child⟩
  | block read term child =>
    cases arcs with
    | expr again parts =>
      cases Option.some.inj (read.symm.trans again)
      intro e hit
      simp only [term,termEdges,List.mem_singleton] at hit
      subst hit
      exact ⟨_,Nat.lt_succ_self _,child⟩
  | rows read each =>
    cases arcs with
    | rows again =>
      cases Option.some.inj (read.symm.trans again)
      intro e hit
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      exact ⟨_,Nat.lt_succ_self _,each x mem⟩
  | patterns read each =>
    cases arcs with
    | patterns again =>
      cases Option.some.inj (read.symm.trans again)
      intro e hit
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      exact ⟨_,Nat.lt_succ_self _,each x mem⟩
  | body read form each opens output params =>
    cases arcs with
    | @body _ a members again rel _ =>
      cases Option.some.inj (read.symm.trans again)
      intro e hit
      simp only [bodyEdges,Bool.false_eq_true,↓reduceIte,contents,form,List.mem_append,
        List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with up|rfl|inner|rfl|rfl
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp up
        have there := closed (bare (.Level i)) (by
          simp only [bodyEdges,Bool.false_eq_true,↓reduceIte,List.mem_append]
          exact .inl up)
        have bad : Children g false (.Level i) (d.edges (.Level i)) := layout.arcs _ there
        generalize d.edges (.Level i) = zs at bad
        cases bad with
        | level get => rw [flat] at get; simp at get
      · exact ⟨_,Nat.lt_succ_self _,opens⟩
      · exact ⟨_,Nat.lt_succ_self _,owned rel each e inner⟩
      · exact ⟨_,Nat.lt_succ_self _,output⟩
      · exact ⟨_,Nat.lt_succ_self _,params⟩

theorem Low.fits (layout : Layout g q d) (flat : g.levels.val = []) :
    ∀ k p h, Low g p k → p ∈ d.nodes → 14*k + 12 ≤ h → Below d p h := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p h low inside room
    have weight := light layout inside
    refine .node (by omega) ?_ ?_
    · intro e hit
      have := short layout inside hit
      omega
    · intro e hit
      have := short layout inside hit
      obtain ⟨j,less,lower⟩ := next layout flat low inside e hit
      exact ih j less _ _ lower (layout.closed p inside e hit) (by omega)

end RustM4.Sheet.SourceSheetPrograms
