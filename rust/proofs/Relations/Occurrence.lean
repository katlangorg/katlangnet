import Relations.SyntaxLanguage

/-! Any declaration in a parsed tree, including nested recovered and
braced scopes. Reachability uses written child edges, never an arena ID
supplied independently of the result. -/

namespace RustM3.Clauses

open Syntax

inductive Element where
  | scope (b : Scope)
  | declaration (d : Declaration)
  | arm (a : Arm)
  | term (e : Expression)
  | form (f : Form)

/-- One rooted path, including the receiver, optional arguments and
preserved fallback of a dot edge. -/
inductive Within (root : Scope) : Element → Prop where
  | rootHere : Within root (.scope root)
  | opening {os ds es w e} : Within root (.scope (.mk os ds es w)) →
      e ∈ os → Within root (.term e)
  | row {os ds es w e} : Within root (.scope (.mk os ds es w)) →
      e ∈ es → Within root (.term e)
  | member {os ds es w d} : Within root (.scope (.mk os ds es w)) →
      d ∈ ds → Within root (.declaration d)
  | property {id b pub marker} :
      Within root (.declaration (.single id b pub marker)) → Within root (.scope b)
  | assignment {i j ps b} :
      Within root (.declaration (.assignment i j ps b)) → Within root (.scope b)
  | branch {g a as' b} : Within root (.declaration (.clauses g a as')) →
      b ∈ a :: as' → Within root (.arm b)
  | body {h b} : Within root (.arm (.mk h b)) → Within root (.scope b)
  | inspect {e loc} : Within root (.term (.mk e loc)) → Within root (.form e)
  | block {b} : Within root (.form (.block b)) → Within root (.scope b)
  | grace {x i j} : Within root (.form (.grace x i j)) → Within root (.term x)
  | capture {xs x} : Within root (.form (.capture xs)) → x ∈ xs → Within root (.term x)
  | list {xs x} : Within root (.form (.list xs)) → x ∈ xs → Within root (.term x)
  | call {f xs x} : Within root (.form (.call f xs)) → x ∈ f :: xs → Within root (.term x)
  | dot {r id xs f x} : Within root (.form (.dot r id xs f)) →
      x ∈ r :: f :: xs.getD [] → Within root (.term x)
  | project {e xs x} : Within root (.form (.project e xs)) → x ∈ e :: xs → Within root (.term x)
  | spread {e m} : Within root (.form (.spread e m)) → Within root (.term e)
  | unary {op e} : Within root (.form (.unary op e)) → Within root (.term e)
  | left {op a b} : Within root (.form (.binary op a b)) → Within root (.term a)
  | right {op a b} : Within root (.form (.binary op a b)) → Within root (.term b)
  | first {e ls} : Within root (.form (.comparison e ls)) → Within root (.term e)
  | link {e ls pair} : Within root (.form (.comparison e ls)) → pair ∈ ls → Within root (.term pair.2)

end RustM3.Clauses
