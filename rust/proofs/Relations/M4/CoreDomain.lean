import Relations.M4.CoreView

/-! Input side of the structural comparison. This predicate needs
only a raw observation, never a graph or a projected branch. In addition
to the head exclusions, pre-resolution loads, Grace, assignments and
recovery expressions have no direct representation in this core view. -/

namespace RustM4.CoreView

open Aeneas.Std katlang_kernel RustM3

inductive Domain (t : Slice U16) (d : raw.Document) : Storage.Data → Prop where
  | node {f site} : Domain t d (.form f) → Domain t d (.term (.mk f site))
  | number {i} : Heads.integral d i → Domain t d (.form (.num i))
  | string {s} : Heads.exactString t s → Domain t d (.form (.string s false))
  | bool {b} : Domain t d (.form (.boolean b))
  | empty : Domain t d (.form .empty)
  | read {s} : Heads.exactString t s → Domain t d (.form (.resolve s))
  | block {a} : Domain t d (.scope a) → Domain t d (.form (.block a))
  | capture {xs} : Domain t d (.rows xs) → Domain t d (.form (.capture xs))
  | list {xs} : Domain t d (.rows xs) → Domain t d (.form (.list xs))
  | call {f xs} : Domain t d (.term f) → Domain t d (.rows xs) → Domain t d (.form (.call f xs))
  | dot {f s args alt} : Domain t d (.term f) → Heads.exactString t s →
    Domain t d (.optional args) → Domain t d (.term alt) → Domain t d (.form (.dot f s args alt))
  | project {e xs} : Domain t d (.term e) → Domain t d (.rows xs) → Domain t d (.form (.project e xs))
  | spread {e s} : Domain t d (.term e) → Domain t d (.form (.spread e s))
  | unary {k u e} : Unary k u → Domain t d (.term e) → Domain t d (.form (.unary k e))
  | binary {k u a b} : Binary k u → Domain t d (.term a) → Domain t d (.term b) →
    Domain t d (.form (.binary k a b))
  | comparison {e xs} : Domain t d (.term e) → Domain t d (.links xs) →
    Domain t d (.form (.comparison e xs))
  | absent : Domain t d (.optional none)
  | present {es} : Domain t d (.rows es) → Domain t d (.optional (some es))
  | nil : Domain t d (.rows [])
  | cons {x xs} : Domain t d (.term x) → Domain t d (.rows xs) → Domain t d (.rows (x::xs))
  | links_nil : Domain t d (.links [])
  | links_cons {k op e ls} : Compare k op → Domain t d (.term e) → Domain t d (.links ls) →
    Domain t d (.links ((k,e)::ls))
  | body {os ds es w} : Domain t d (.rows os) → Domain t d (.declarations ds) →
    Domain t d (.rows es) → Domain t d (.scope (.mk os ds es w))
  | members_nil : Domain t d (.declarations [])
  | members_cons {p ps} : Domain t d (.declaration p) → Domain t d (.declarations ps) →
    Domain t d (.declarations (p::ps))
  | property {s a pub mark} : Heads.exactString t s → Domain t d (.scope a) →
    Domain t d (.declaration (.single s a pub mark))
  | family {tag h a as'} : Heads.exactString t h.nameSpan →
    Domain t d (.branches (.mk h a::as')) →
    Domain t d (.declaration (.clauses tag (.mk h a) as'))
  | arm {h : Syntax.Head} {s} : h.recovered = false → Heads.complete t d h.parameters →
    Domain t d (.scope s) → Domain t d (.arm (.mk h s))
  | arms_nil : Domain t d (.branches [])
  | arms_cons {a xs} : Domain t d (.arm a) → Domain t d (.branches xs) →
    Domain t d (.branches (a::xs))

end RustM4.CoreView
