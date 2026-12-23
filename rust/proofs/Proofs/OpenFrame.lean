import Proofs.Boot
import Proofs.Atoms

/-! Entering a delimited body consumes the opening token exactly once.
It allocates separate output/open bundles, a fresh scope and a local
name table. The body reduction precedes the closing action. -/

namespace RustM3.Machine

open Aeneas.Std katlang_kernel lexer parser reader declarations expression grammar
  Layout Recovery RustM2 recovery

variable {m : Parser} {text : Text} {xs : List Action} {p : Page}

structure Space (m : Parser) : Prop where
  bundles : m.tree.bundles.val.length + 2 ≤ Usize.max
  scope : m.tree.bodies.val.length < Usize.max
  table : m.declarations.tables.val.length < Usize.max

def items (m : Parser) (room : Space m) : raw.Tree :=
  {m.tree with
    bundles := Arena.snoc m.tree.bundles (alloc.vec.Vec.new raw.Node) (by have := room.bundles;omega)}

def container (m : Parser) (room : Space m) (block : Bool) : raw.Tree :=
  Arena.addBody (items m room) (Arena.fresh m.tree.bundles) block room.scope
    (by have := room.bundles;simp [items,Arena.list];omega)

def localScope (m : Parser) (place : Place) : ScopeState :=
  frame (Arena.fresh m.tree.bodies) (Arena.fresh m.declarations.tables) place

def within (m : Parser) (what : Delimited) (place : Place) (xs : List Action) :=
  Action.Body (.Scope (localScope m place)) ::
    .Expr (.Body what (Arena.fresh m.tree.bodies) m.input.at) :: xs

def inside (m : Parser) (r : Reader) (block : Bool) (room : Space m) :=
  {m with input := r,tree := container m room block,declarations := extend m.declarations room.table}

theorem allocate (m : Parser) (room : Space m) (block : Bool) :
    raw.Tree.bundle m.tree = .ok (Arena.fresh m.tree.bundles,items m room) ∧
    raw.Tree.body (items m room) (Arena.fresh m.tree.bundles) block =
      .ok (Arena.fresh m.tree.bodies,container m room block) := by
  have two := room.bundles
  exact ⟨Arena.bundle _ (by omega),Arena.body (items m room) _ _ room.scope
    (by simp [items,Arena.list];omega)⟩

theorem interior (h : Pending m.stack xs) (what : Delimited) (w : Usize)
    (weight : expression.delimiter what = .ok (.Paren,w))
    (room : Space m) (space : xs.length+2 ≤ Usize.max)
    {t : Token} {r r' : Reader} (pull : Reader.advance m.input = .ok (t,r))
    (start : Reader.begin r .Paren w = .ok (true,r')) :
    ∃ s, Pending s (within m what .Parentheses xs) ∧
      Parser.delimited m what = .ok {inside m r' false room with stack := s} := by
  let body := Arena.fresh m.tree.bodies
  obtain ⟨s₁,get,i⟩ := push h (.Expr (.Body what body m.input.at)) (by omega)
  let q := {m with input := r',tree := container m room false,stack := s₁}
  obtain ⟨s₂,build,ok⟩ := scope (m := q) i body .Parentheses room.table (by simp;omega)
  obtain ⟨items,make⟩ := allocate m room false
  refine ⟨s₂,ok,?_⟩
  dsimp only [q,body] at build get
  simp [Parser.delimited,pull,weight,start,items,make,Parser.expression,get,
    Parser.start_parentheses,build,inside]

theorem group (h : Aligned p m.input.tape) (live : m.input.stopped = false)
    (quiet : Reader.declares m.input = .ok false)
    (op : (p.word m.input.at.val).kind = .LParen)
    (room : Space m) (space : xs.length+2 ≤ Usize.max)
    {r : Reader} (start : Reader.begin (consumed m.input (p.word m.input.at.val))
      .Paren 2#usize = .ok (true,r)) :
    Steps text m (.Expr .Primary :: xs) (inside m r false room)
      (within m .Group .Parentheses xs) := by
  apply Steps.single live
  intro s tail
  let q := {m with stack := s}
  have good := untouched (m := q) h (by simp [q,op,starts]) quiet
  obtain ⟨s',ok,get⟩ := interior (m := q) tail .Group 2#usize rfl
    ⟨room.bundles,room.scope,room.table⟩ space
    (move _ _ (current h)) start
  dsimp only [q] at good get
  refine ⟨s',ok,?_⟩
  simp [dispatch,Parser.parse_expression,Parser.primary,need h,good,current h,op]
  exact get

end RustM3.Machine
