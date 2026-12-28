import Proofs.M4.EagerScope

/-! Any one-row read or literal with a finite written signature, under
arbitrary native declarations. Bounds are derived before running the
scope builder. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

structure Leaf (g : graph.Graph) (p : prelude.Prelude) (i : graph.Instance) (a : graph.Algorithm)
    (n : graph.Node) (x : graph.Expression) : Prop where
  read : g.bodies.val[i.val]? = some a
  base : i ≠ p.owner
  module : i ≠ p.math
  kind : a.kind = .Inferred
  names : ∃ ps, NamesAt g a.parameters ps ∧ ps.length < Usize.max
  members : a.properties.val = []
  targets : containsRows g a.opens []
  output : containsRows g a.output [n]
  stored : g.nodes.val[n.val]? = some x
  step : continues g p n ⟨i,none,.Output 0#usize,i,false,false⟩ x.term =
    some (.Children n ⟨i,none,.Output 0#usize,i,false,false⟩ 0#usize)
  leaf : children g x.term = some []

variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
variable {base math a : graph.Algorithm} {i : graph.Instance}
variable {n : graph.Node} {x : graph.Expression}

theorem containsRows.unique {r : graph.Rows} {xs ys} (one : containsRows g r xs)
    (two : containsRows g r ys) : xs = ys := by
  obtain ⟨v,h,rfl⟩ := one
  obtain ⟨w,e,rfl⟩ := two
  rw [h] at e
  cases e
  rfl

theorem Leaf.row (input : Leaf g p i a n x) {rows} (fact : Written g i rows) :
    rows = [⟨n,i,.Output 0#usize⟩] := by
  obtain ⟨b,nodes,j,part,last,h,values,woven,endAt,rfl⟩ := fact
  rw [input.read] at h
  cases h
  rw [values.unique input.output,input.members] at woven
  rw [values.unique input.output] at endAt
  cases woven
  simp at endAt
  have empty {j rows} (h : Consecutive i j [] rows) : rows = [] := by cases h; rfl
  have single {j : Nat} (zero : j = 0) (h : Consecutive i j [n] last) :
      last = [⟨n,i,.Output 0#usize⟩] := by
    cases h with
    | @next k _ _ tail rest =>
      rw [empty rest]
      have eq : k = 0#usize := UScalar.eq_of_val_eq (by simpa using zero)
      rw [eq]
  exact single rfl endAt

def sourceEdge (i : graph.Instance) : scope.Occurrence :=
  ⟨i,none,.Output 0#usize,i,false,false⟩

theorem Leaf.ready (input : Leaf g p i a n x) (data : Outer g p base math)
    (initial : Initial s g p base math) :
    ∃ l outer, Fresh g s ⟨i,p.owner,.Root,a.parameters⟩ a l outer [] ∧
      hasParent s p.owner ∧ l.ingress = none := by
  obtain ⟨l,u,v,clear,_,free,_,kids,shape⟩ := initial.levels
  obtain ⟨ps,binders,size⟩ := input.names
  have bound := (List.getElem?_eq_some_iff.mp input.read).choose
  have preludeAt := (List.getElem?_eq_some_iff.mp data.bindings.1).choose
  have signature : a.parameters.val < g.patterns.val.length := by
    obtain ⟨_,read,_⟩ := binders
    exact (List.getElem?_eq_some_iff.mp read).choose
  have distinct : p.math.val ≠ p.owner.val :=
    fun e => data.separate (UScalar.eq_of_val_eq e.symm)
  have different : p.math.val ≠ i.val := fun e => input.module (UScalar.eq_of_val_eq e.symm)
  have separate : p.owner.val ≠ i.val := fun e => input.base (UScalar.eq_of_val_eq e.symm)
  let origin := {l with parent := none, ingress := some scope.Ingress.Prelude,
                        signature := 0#usize, written := u}
  have before : s.levels.val[p.owner.val]? = some origin := by
    simp [shape,distinct,preludeAt,origin]
  have wide := RustM2.room
  refine ⟨l,origin,?_,⟨origin,before,by simp [origin]⟩,free⟩
  refine ⟨by simp [shape,different,separate,bound],free,clear,before,input.base,input.read,?_,
    by simpa [initial.flags] using signature,?_,?_,?_,?_,⟨ps,binders,size,?_⟩,?_,?_⟩
  · simp [input.members]
  · simp [initial.order]; omega
  · simp [initial.regions]; omega
  · simp [initial.unused]; omega
  · simp [origin,kids]; omega
  · simpa [initial.noInput] using size.le
  · refine ⟨[n],[],input.output,by rw [input.members]; exact .nil,?_⟩
    simp
    omega
  · simp only [input.kind]
    exact ⟨[],input.targets,fun rows fact => by simp [input.row fact,input.members]; omega⟩

end RustM4.Ownership
