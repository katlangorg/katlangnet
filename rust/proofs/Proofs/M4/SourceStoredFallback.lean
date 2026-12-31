import Proofs.M4.SourceFallbackShape

/-! A member can wait below other frames while its arguments are
parsed. Retain the form of its stored fallback across an arbitrary
extension of the expression table. The eventual dot can therefore
use the original address. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel parser

def Fallback (a : raw.Tree) (k : raw.Node) : Prop :=
  ∃ e, a.nodes.val[k.val]? = some e ∧
    ((∃ field, e.form = .Resolve field) ∨
     ∃ j flags x field, e.form = .Grace j flags ∧
       a.nodes.val[j.val]? = some x ∧ x.form = .Resolve field)

def Fallbacks (a : raw.Tree) : Prop :=
  ∀ e ∈ a.nodes.val, ∀ n k args f, e.form = .Dot n k args f → Fallback a f

variable {a b : raw.Tree} {p q : Parser} {k : raw.Node}

theorem Fallback.named {dot field}
    (call : grammar.Parser.dot_name p dot = .ok (some (field,k),q)) :
    Fallback q.tree k := by
  obtain ⟨e,get,body⟩ := source_fallback_shape call
  refine ⟨e,get,?_⟩
  rcases body with bare | ⟨j,flags,x,wrap,read,value⟩
  · exact .inl ⟨_,bare⟩
  exact .inr ⟨j,flags,x,_,wrap,read,value⟩

theorem Fallback.later (old : Fallback a k) (more : a.nodes.val <+: b.nodes.val) :
    Fallback b k := by
  obtain ⟨tail,eq⟩ := more
  have keep : ∀ (i : Nat) e, a.nodes.val[i]? = some e → b.nodes.val[i]? = some e := by
    intro i e get
    rwa [←eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose]
  obtain ⟨e,read,body⟩ := old
  refine ⟨e,keep _ _ read,?_⟩
  rcases body with bare | ⟨j,flags,x,field,wrap,get,value⟩
  · exact .inl bare
  exact .inr ⟨j,flags,x,field,wrap,keep _ _ get,value⟩

theorem Fallbacks.emitted {form span depth n} (old : Fallbacks a)
    (fresh : ∀ r field args f, form = .Dot r field args f → Fallback a f)
    (call : raw.Tree.emit a form span depth = .ok (n,b)) : Fallbacks b := by
  rw [raw.Tree.emit,raw.Tree.push_expr] at call
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  have grown := Host.pushedAny push
  intro e mem r field args f eq
  apply Fallback.later (a := a) _ ⟨_,grown.symm⟩
  simp only [grown,List.mem_append,List.mem_singleton] at mem
  rcases mem with before | rfl
  · exact old _ before _ _ _ _ eq
  exact fresh _ _ _ _ eq

theorem Fallbacks.member {n field dot args opening} (old : Fallbacks p.tree)
    (named : Fallback p.tree k)
    (call : expression.Parser.complete_call p (.Member n field k dot) args opening = .ok q) :
    Fallbacks q.tree := by
  rw [expression.Parser.complete_call.eq_def] at call
  obtain ⟨_,_,call⟩ := returned call
  rw [expression.Parser.chained] at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact old
  obtain ⟨_,_,call⟩ := returned call
  rw [expression.Parser.yield_node] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  cases Result.ok_injective call
  exact old.emitted (fun _ _ _ _ eq => by cases eq; exact named) make

end RustM4.Clauses
