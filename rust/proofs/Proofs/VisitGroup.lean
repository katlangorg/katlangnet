import Proofs.VisitHead
import Proofs.Fragment.Collectors

/-! A lone written ordinary clause has one output and a flat signature. The full structural walk preserves the diagnostic log on every M2 tree. -/

namespace RustM3.Survey

open Aeneas.Std katlang_kernel parser parser.measure RustM2 Fragment

variable {m : parser.Parser} {w : Work} {xs ys : List (Path × Part)} {r p : Path} {a : Part}
  {t : raw.Tree} {n : raw.Node} {u : source.Span} {b : raw.Bundle}

open parser.declarations.groups

variable {id : raw.Group} {app : syntax.Application}

def second : Path := ⟨2#usize,none⟩

theorem single (c : Committed m.tree id app) (space : xs.length+2 ≤ Usize.max)
    (tail : Visits m xs) : Visits m ((first,.Group id)::xs) := by
  obtain ⟨g,b,get,kind,_,_,one,_,_,_,_,params,n,scope,term⟩ := c
  have huge := RustM2.room
  have path : measure.descend m.tree first (.Group id) = .ok second := by
    have two : core.num.Usize.saturating_add 1#usize 1#usize = 2#usize := by
      rw [eqval,add_val _ _ (by simp;omega)];simp
    simp [measure.descend,Path.plus,first,second,lift,two]
  have next := parameters (r := second) params (by simp [second]) tail
  have branch := atom (r := second) term (by simp [second]) (by simp;omega) next
  apply visit path (by simp [second]) _ branch
  intro w h
  have group : Tree.clauses m.tree id = .ok g := by simp [Tree.clauses,readAt,get]
  have item : Tree.branch m.tree id 0#usize = .ok b := by simp [Tree.branch,group,readAt,one]
  obtain ⟨k,arity,_,_⟩ := formals params
  have read := scope
  obtain ⟨s,getS,_,_,_,out⟩ := read
  obtain ⟨count,size,eq⟩ := out.size
  have nz : count ≠ 0#usize := by simp [eq]
  obtain ⟨v,pushOne,ready⟩ := push h second (.Parameters b.parameters) (by omega)
  obtain ⟨q,bodyRun,finished⟩ := body scope Local.none ready (by simp;omega)
  refine ⟨q,?_,finished⟩
  simp [Work.children,Work.group,group,kind,item,arity,Arena.scope getS,size,nz,pushOne,bodyRun]

def Width (w : Parsed) : Prop :=
  match w.worksheet with
  | .Literal _ => True
  | .Application a => a.arguments.val.length ≤ 4096

theorem preflight {root : raw.Body} {doc : Parsed}
    (h : ParsedRoot m.tree root doc) (small : Width doc) :
    ∃ height, measure.Parser.preflight m root = .ok (some height,m) := by
  have huge := RustM2.room
  cases h with
  | @literal n v s scope item =>
    apply traverse scope Local.none
    apply leaf item _ (by simp [first]) (finished m)
    cases v
    · exact .truth _
    exact .empty
  | @call id n a issue scope committed site =>
    change a.arguments.val.length ≤ 4096 at small
    apply traverse scope Local.one
    apply single committed (by simp;omega)
    exact supplied site (by simp [first]) (by simp;omega) (finished m)

end RustM3.Survey
