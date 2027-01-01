import Proofs.M4.SourceSheetProgramsOpening
import Proofs.M4.SourceSheetProgramsRules
import Proofs.M4.ActiveNetwork
import Proofs.M4.HostStorage

/-! The parts that lead from an entry, as a closed list with a bound on
its edges. Shared parts may be listed more than once, so every bound
below is an upper bound on the visits of the admission pass. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {c : Part → List Arc} {Q : graph.Instance → Prop}

structure Patch (g : graph.Graph) (c : Part → List Arc) (Q : graph.Instance → Prop) (p : Part)
    (k n : Nat) (L : List Part) : Prop where
  here : p ∈ L
  low : ∀ q ∈ L, Low g q k
  shut : ∀ q ∈ L, ∀ e ∈ c q, e.part ∈ L
  cost : (L.map fun q => 1 + (c q).length).sum ≤ n
  own : ∀ j, preflight.Part.Body j ∈ L → Q j

/-- The entry has a closed list of at most this price. -/
def Has (g : graph.Graph) (c : Part → List Arc) (Q : graph.Instance → Prop) (p : Part) (k n : Nat) :
    Prop := ∃ L, Patch g c Q p k n L

theorem Has.low {p k n} (x : Has g c Q p k n) : Low g p k := by
  obtain ⟨_,x⟩ := x
  exact x.low _ x.here

theorem Has.mono {p k n j m} (x : Has g c Q p k n) (le : k ≤ j) (more : n ≤ m) :
    Has g c Q p j m := by
  obtain ⟨L,x⟩ := x
  exact ⟨L,x.here,fun q hit => (x.low q hit).mono le,x.shut,x.cost.trans more,x.own⟩

private theorem gather {es : List Arc} {ns k}
    (x : List.Forall₂ (fun e n => Has g c Q e.part k n) es ns) :
    ∃ M : List Part, (∀ e ∈ es, e.part ∈ M) ∧ (∀ q ∈ M, Low g q k) ∧
      (∀ q ∈ M, ∀ e ∈ c q, e.part ∈ M) ∧ (M.map fun q => 1 + (c q).length).sum ≤ ns.sum ∧
      ∀ j, preflight.Part.Body j ∈ M → Q j := by
  induction x with
  | nil => exact ⟨[],by simp⟩
  | cons head _ ih =>
    obtain ⟨L,p⟩ := head
    obtain ⟨M,here,low,shut,cost,own⟩ := ih
    refine ⟨L ++ M,?_,?_,?_,?_,?_⟩
    · intro e hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact List.mem_append_left _ p.here
      exact List.mem_append_right _ (here e later)
    · intro q hit
      rcases List.mem_append.mp hit with one|two
      · exact p.low q one
      exact low q two
    · intro q hit e edge
      rcases List.mem_append.mp hit with one|two
      · exact List.mem_append_left _ (p.shut q one e edge)
      exact List.mem_append_right _ (shut q two e edge)
    · rw [List.map_append,List.sum_append,List.sum_cons]
      have := p.cost
      omega
    · intro j hit
      rcases List.mem_append.mp hit with one|two
      · exact p.own j one
      exact own j two

/-- Add an entry above closed lists for its children. -/
theorem Has.above {p : Part} {ns k} (low : Low g p (k+1)) (own : ∀ j, p = .Body j → Q j)
    (x : List.Forall₂ (fun e n => Has g c Q e.part k n) (c p) ns) :
    Has g c Q p (k+1) (1 + (c p).length + ns.sum) := by
  obtain ⟨M,here,lower,shut,cost,mine⟩ := gather x
  refine ⟨p::M,List.mem_cons_self ..,?_,?_,?_,?_⟩
  · intro q hit
    rcases List.mem_cons.mp hit with rfl|later
    · exact low
    exact (lower q later).mono (Nat.le_succ k)
  · intro q hit e edge
    rcases List.mem_cons.mp hit with rfl|later
    · exact List.mem_cons_of_mem _ (here e edge)
    exact List.mem_cons_of_mem _ (shut q later e edge)
  · rw [List.map_cons,List.sum_cons]
    omega
  · intro j hit
    rcases List.mem_cons.mp hit with eq|later
    · exact own j eq.symm
    exact mine j later

/-- Edge lists that describe the whole graph, parents last. -/
structure Wired (g : graph.Graph) (c : Part → List Arc) : Prop where
  flat : g.levels.val = []
  read : ∀ p, Host.Storage.InRange g p → Children g true p (c p)
  inside : ∀ p, Host.Storage.InRange g p → ∀ e ∈ c p, Host.Storage.InRange g e.part

theorem Low.inside {p k} (x : Low g p k) : Host.Storage.InRange g p := by
  cases x with
  | leaf read _ | call read _ _ _ | spread read _ _ | block read _ _ | rows read _
  | patterns read _ | body read _ _ _ _ _ => exact (List.getElem?_eq_some_iff.mp read).1

private theorem term_edges (w : Wired g c) {n : graph.Node} {e}
    (read : g.nodes.val[n.val]? = some e) :
    ∃ xs, Ownership.children g e.term = some xs ∧ c (.Expr n) = termEdges e.term xs := by
  have all := w.read (.Expr n) (List.getElem?_eq_some_iff.mp read).1
  generalize c (.Expr n) = es at all ⊢
  cases all with
  | expr again parts =>
    cases Option.some.inj (read.symm.trans again)
    exact ⟨_,parts,rfl⟩

theorem Wired.leaf (w : Wired g c) {n : graph.Node} {e k} (read : g.nodes.val[n.val]? = some e)
    (none_ : ∀ xs, Ownership.children g e.term = some xs → termEdges e.term xs = []) :
    Has g c Q (.Expr n) k 1 := by
  obtain ⟨xs,parts,eq⟩ := term_edges w read
  rw [none_ xs parts] at eq
  refine ⟨[.Expr n],by simp,?_,?_,by simp [eq],by simp⟩
  · intro q hit
    cases List.mem_singleton.mp hit
    exact .leaf read none_
  · intro q hit e edge
    cases List.mem_singleton.mp hit
    rw [eq] at edge
    cases edge

theorem Wired.call (w : Wired g c) {n : graph.Node} {e f r k a b}
    (read : g.nodes.val[n.val]? = some e) (form : e.term = .Call f r)
    (one : Has g c Q (.Expr f) k a) (two : Has g c Q (.Rows r false) k b) :
    Has g c Q (.Expr n) (k+1) (3+a+b) := by
  obtain ⟨xs,_,eq⟩ := term_edges w read
  simp only [form,termEdges] at eq
  have all := Has.above (Q := Q) (c := c) (p := .Expr n) (ns := [a,b])
    (.call read form one.low two.low) (by simp)
    (by rw [eq]; exact .cons one (.cons two .nil))
  refine all.mono le_rfl ?_
  rw [eq]
  simp
  omega

theorem Wired.spread (w : Wired g c) {n : graph.Node} {e f s k a}
    (read : g.nodes.val[n.val]? = some e) (form : e.term = .Spread f s)
    (one : Has g c Q (.Expr f) k a) : Has g c Q (.Expr n) (k+1) (2+a) := by
  obtain ⟨xs,parts,eq⟩ := term_edges w read
  rw [form] at parts eq
  cases Option.some.inj parts
  have all := Has.above (Q := Q) (c := c) (p := .Expr n) (ns := [a])
    (.spread read form one.low) (by simp)
    (by rw [eq]; exact .cons one .nil)
  refine all.mono le_rfl ?_
  rw [eq]
  simp [termEdges]

theorem Wired.block (w : Wired g c) {n : graph.Node} {e i k a}
    (read : g.nodes.val[n.val]? = some e) (form : e.term = .Block i)
    (one : Has g c Q (.Body i) k a) : Has g c Q (.Expr n) (k+1) (2+a) := by
  obtain ⟨xs,_,eq⟩ := term_edges w read
  simp only [form,termEdges] at eq
  have all := Has.above (Q := Q) (c := c) (p := .Expr n) (ns := [a])
    (.block read form one.low) (by simp)
    (by rw [eq]; exact .cons one .nil)
  refine all.mono le_rfl ?_
  rw [eq]
  simp

private theorem uniform {α} (f : α → Arc) (xs : List α) (a : Nat)
    {R : Arc → Nat → Prop} (each : ∀ x ∈ xs, R (f x) a) :
    List.Forall₂ R (xs.map f) (List.replicate xs.length a) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    exact .cons (each x (List.mem_cons_self ..)) (ih fun y h => each y (List.mem_cons_of_mem _ h))

theorem Wired.rows (w : Wired g c) {r : graph.Rows} {b v k a}
    (read : g.rows.val[r.val]? = some v) (each : ∀ x ∈ v.val, Has g c Q (.Expr x) k a) :
    Has g c Q (.Rows r b) (k+1) (1 + (a+1)*v.val.length) := by
  have eq : c (.Rows r b) = v.val.map rowEdge := by
    have all := w.read (.Rows r b) (List.getElem?_eq_some_iff.mp read).1
    generalize c (.Rows r b) = es at all ⊢
    cases all with
    | rows again => cases Option.some.inj (read.symm.trans again); rfl
  have all := Has.above (Q := Q) (c := c) (p := .Rows r b) (ns := List.replicate v.val.length a)
    (.rows read fun x hit => (each x hit).low) (by simp)
    (by rw [eq]; exact uniform _ _ _ each)
  refine all.mono le_rfl (Nat.le_of_eq ?_)
  rw [eq,List.length_map,List.sum_replicate_nat,Nat.add_mul,Nat.mul_comm a]
  omega

theorem Wired.patterns (w : Wired g c) {i : graph.Patterns} {v k a}
    (read : g.patterns.val[i.val]? = some v)
    (each : ∀ x ∈ v.val, Has g c Q (subgroup x).part k a) :
    Has g c Q (.Patterns i) (k+1) (1 + (a+1)*v.val.length) := by
  have eq : c (.Patterns i) = v.val.map subgroup := by
    have all := w.read (.Patterns i) (List.getElem?_eq_some_iff.mp read).1
    generalize c (.Patterns i) = es at all ⊢
    cases all with
    | patterns again => cases Option.some.inj (read.symm.trans again); rfl
  have all := Has.above (Q := Q) (c := c) (p := .Patterns i) (ns := List.replicate v.val.length a)
    (.patterns read fun x hit => (each x hit).low) (by simp)
    (by rw [eq]; exact uniform _ _ _ each)
  refine all.mono le_rfl (Nat.le_of_eq ?_)
  rw [eq,List.length_map,List.sum_replicate_nat,Nat.add_mul,Nat.mul_comm a]
  omega

/-- An ordinary algorithm with at most one property. -/
theorem Wired.body (w : Wired g c) {i : graph.Instance} {a k x y z m}
    (read : g.bodies.val[i.val]? = some a) (mine : Q i)
    (form : payload a = [bare (.Rows a.output false),bare (.Patterns a.parameters)])
    (few : a.properties.val.length ≤ 1)
    (each : ∀ q ∈ a.properties.val, ∀ p, g.members.val[q.val]? = some p →
      Has g c Q (.Body p.body) k m)
    (one : Has g c Q (.Rows a.opens false) k x) (two : Has g c Q (.Rows a.output false) k y)
    (three : Has g c Q (.Patterns a.parameters) k z) :
    Has g c Q (.Body i) (k+1) (5+m+x+y+z) := by
  have low : Low g (.Body i) (k+1) := .body read form (fun q hit p at_ => (each q hit p at_).low)
    one.low two.low three.low
  have all := w.read (.Body i) (List.getElem?_eq_some_iff.mp read).1
  have inside := w.inside (.Body i) (List.getElem?_eq_some_iff.mp read).1
  have eq : ∃ ms, List.Forall₂ (memberEdge g) a.properties.val ms ∧
      c (.Body i) = bare (.Rows a.opens false) :: (ms ++
        [bare (.Rows a.output false),bare (.Patterns a.parameters)]) := by
    generalize c (.Body i) = es at all inside ⊢
    cases all with
    | @body _ b ms again rel _ =>
      cases Option.some.inj (read.symm.trans again)
      refine ⟨ms,rel,?_⟩
      have top : parents a = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr fun e hit => ?_
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hit
        have bad := inside (bare (.Level j)) (by
          simp only [bodyEdges,↓reduceIte,List.mem_append]
          exact .inr hit)
        change j.val < g.levels.val.length at bad
        rw [w.flat] at bad
        simp at bad
      simp only [bodyEdges,↓reduceIte,top,List.append_nil,contents,form]
  obtain ⟨ms,rel,eq⟩ := eq
  have size := rel.length_eq
  have members : List.Forall₂ (fun e n => Has g c Q e.part k n) ms (List.replicate ms.length m) := by
    clear eq size few low
    generalize a.properties.val = ps at rel each
    induction rel with
    | nil => exact .nil
    | cons head _ ih =>
      obtain ⟨p,_,at_,_,rfl⟩ := head
      exact .cons (each _ (List.mem_cons_self ..) _ at_)
        (ih fun q hit => each q (List.mem_cons_of_mem _ hit))
  have whole := Has.above (Q := Q) (c := c) (p := .Body i)
    (ns := x :: (List.replicate ms.length m ++ [y,z])) low (fun j eq => by cases eq; exact mine)
    (by rw [eq]; exact .cons one (List.rel_append members (.cons two (.cons three .nil))))
  refine whole.mono le_rfl ?_
  have short : ms.length ≤ 1 := by omega
  have total : ms.length * m ≤ m := by
    calc ms.length * m ≤ 1 * m := Nat.mul_le_mul_right _ short
      _ = m := Nat.one_mul m
  rw [eq]
  simp only [List.length_cons,List.length_append,List.length_nil,List.sum_cons,List.sum_append,
    List.sum_replicate_nat,List.sum_nil]
  omega

end RustM4.Sheet.SourceSheetPrograms
