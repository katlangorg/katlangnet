import Proofs.M4.DottedHead
import Proofs.M4.MarkBounds

/-! The table of alias heads grows by at most one titleAt for each recorded
declaration: the titleAt that starts the target path, if there is one. -/

namespace RustM4.Admit.Walk

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

variable {g : graph.Graph} {d : Network} {o : Order} {n : Nat}

def includeHead (s : Order) (g : graph.Graph) (id : graph.Instance) : Result Order := do
  let head ← admission.order.alias_head g id
  match head with
  | none => .ok s
  | some titleAt =>
    let (_,i) ← scope.Index.insert s.heads titleAt 0#usize ()
    .ok {s with heads := i}

theorem leading_name {target : graph.Node} {id : graph.Instance} {a : graph.Algorithm} {ref flag}
    (body : g.bodies.val[id.val]? = some a) (shape : a.kind = .Alias target ref flag)
    (table : Table g d) (here : preflight.Part.Expr target ∈ d.nodes) :
    ∃ o, admission.order.alias_head g id = .ok o ∧
      ∀ m, o = some m ↔ HostRules.Leads g target m := by
  obtain ⟨h,ns,e,path,read⟩ := alias_path table here
  have leads (a : graph.Name) : HostRules.Leads g target a ↔ e.term = .Read a := by
    constructor
    · rintro ⟨h',_,e',path',read',shape⟩
      have same := (head_loop path).symm.trans (head_loop path')
      cases Result.ok_injective same
      rw [read] at read'
      cases read'
      exact shape
    · exact fun shape => ⟨h,ns,e,path,read,shape⟩
  simp only [admission.order.alias_head,(body_iff g id a).mpr body,bind_ok,shape,
    head_loop path,(expr_iff ..).mpr read]
  cases form : e.term <;> refine ⟨_,rfl,?_⟩ <;> simp [leads,form]

theorem head_insertion {target : graph.Node} {id : graph.Instance} {a : graph.Algorithm} {ref flag}
    (body : g.bodies.val[id.val]? = some a) (shape : a.kind = .Alias target ref flag)
    (table : Table g d)
    (here : preflight.Part.Expr target ∈ d.nodes) (heads : Bounded o.heads n) (room : n < Usize.max) :
    ∃ i, includeHead o g id = .ok {o with heads := i} ∧
      Bounded i (n + 1) ∧
      ∀ a, Entry i a 0#usize () ↔ Entry o.heads a 0#usize () ∨ HostRules.Leads g target a := by
  obtain ⟨o',get,leads⟩ := leading_name body shape table here
  rw [includeHead,get,bind_ok]
  cases o' with
  | none =>
    refine ⟨o.heads,rfl,heads.weaken (by omega),fun a => ?_⟩
    rw [←leads]
    simp
  | some title =>
    obtain ⟨_,i,add,size,_,write⟩ := heads.next title 0#usize room
    refine ⟨i,by simp [add],size,fun a => ?_⟩
    rw [write,←leads,Option.some.injEq]
    constructor
    · rintro (old|⟨rfl,_⟩)
      · exact .inl old
      · exact .inr rfl
    · rintro (old|eq)
      · exact .inl old
      · cases eq
        exact .inr ⟨rfl,rfl⟩

end RustM4.Admit.Walk
