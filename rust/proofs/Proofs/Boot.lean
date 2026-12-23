import Proofs.Steps
import Proofs.Scanner

/-! The production entry. Every in-budget request allocates its root,
including an empty source or a source with lexical faults. The lexical
limit path is covered by RustM3.source_limit. -/

namespace RustM3.Machine

open Aeneas.Std katlang_kernel lexer parser reader declarations RustM2

def table : Table := ⟨⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩,
  alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

def frame (b : raw.Body) (i : Usize) (place : Place) : ScopeState :=
  ⟨b,i,place,false,false⟩

def extend (d : Declarations) (space : d.tables.val.length < Usize.max) : Declarations :=
  {d with tables := Arena.snoc d.tables table space}

theorem scope {m : Parser} {xs : List Action} (h : Pending m.stack xs)
    (b : raw.Body) (p : Place) (room : m.declarations.tables.val.length < Usize.max)
    (space : xs.length < Usize.max) :
    ∃ r, Parser.scope m b p = .ok {m with stack := r, declarations := extend m.declarations room} ∧
      Pending r (.Body (.Scope (frame b (Arena.fresh m.declarations.tables) p)) :: xs) := by
  obtain ⟨r,get,ok⟩ := push h (.Body (.Scope (frame b (Arena.fresh m.declarations.tables) p))) space
  refine ⟨r,?_,ok⟩
  simp only [Parser.scope,catalog.Catalog.new,bind_ok]
  simp [Parser.body,Arena.append _ _ room,get,extend,table,frame,Arena.fresh] at get ⊢

def blank : raw.Tree := ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,
  alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

private theorem capacity : 2 ≤ Usize.max := by have := RustM2.room;omega

def output : raw.Tree :=
  {blank with
    bundles := Arena.snoc blank.bundles (alloc.vec.Vec.new _) (by have := capacity;simp [blank];omega)}

def rootTree : raw.Tree :=
  Arena.addBody output 0#usize false (by have := capacity;simp [output,blank];omega)
    (by have := capacity;simp [output,Arena.list,blank];omega)

def noneDeclared : Declarations :=
  ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,0#usize,0#usize⟩

def setup (input : Reader) (numbers : Vec decimal.Magnitude) : Parser :=
  ⟨input,rootTree,numbers,noneDeclared,⟨alloc.vec.Vec.new _,0#usize⟩,none⟩

def root (input : Reader) (numbers : Vec decimal.Magnitude) (s : Stack) : Parser :=
  {setup input numbers with
    stack := s
    declarations := extend noneDeclared (by have := capacity;simp [noneDeclared];omega)}

def start : Action := .Body (.Scope (frame 0#usize 0#usize .Root))

theorem rootStart (input : Reader) (numbers : Vec decimal.Magnitude) :
    ∃ s, Parser.start_root (setup input numbers) 0#usize = .ok (root input numbers s) ∧
      Pending s [start] := by
  have two := capacity
  have no : Pending (setup input numbers).stack [] := idle
  obtain ⟨s,get,ready⟩ := scope no 0#usize .Root
    (by simp [setup,noneDeclared];omega) (by simp;omega)
  have zero : Arena.fresh (setup input numbers).declarations.tables = 0#usize := by
    simp [setup,noneDeclared,eqval,Arena.index]
  rw [zero] at ready
  exact ⟨s,get,ready⟩

theorem allocation :
    raw.Tree.new = .ok blank ∧ raw.Tree.bundle blank = .ok (0#usize,output) ∧
      raw.Tree.body output 0#usize false = .ok (0#usize,rootTree) ∧
      Declarations.new = .ok noneDeclared := by
  have two := capacity
  have first : Arena.fresh blank.bundles = 0#usize := by simp [eqval,Arena.index,blank]
  have next : Arena.fresh output.bodies = 0#usize := by simp [eqval,Arena.index,output,blank]
  refine ⟨rfl,?_,?_,rfl⟩
  · rw [Arena.bundle blank (by simp [blank];omega),first];rfl
  rw [Arena.body output 0#usize false (by simp [output,blank];omega)
    (by simp [output,blank,Arena.list];omega),next];rfl

theorem bootstrap {text : Text} {cap : Usize} {result : lexer.Tokens}
    (lex : lexer.tokenize text cap = .ok result) {ds}
    (ok : Lex.Spells text.val 0 1 1 0 result.items.val (result.numbers.val.map Lex.value) ds)
    (profile : Profile) :
    ∃ (t : layout.Tape) (p : Layout.Page) (o : recovery.Owed) (s : Stack),
      parser.parse text cap profile =
        Parser.complete (root (Recovery.initial t result.diagnostics profile o) result.numbers s) text 0#usize ∧
      t.tokens = result.items ∧ p.words.length ≤ text.val.length ∧
      p.eof.span.start.val = text.val.length ∧ p.eof.span.end.val = text.val.length ∧
      (∃ h : Layout.Aligned p t, Layout.Indexed h 0) ∧ Recovery.Matches o [] ∧ Pending s [start] := by
  obtain ⟨p',_,full,_,_,_,_,_⟩ := ok.endpoints
  have ne : alloc.vec.Vec.is_empty result.items = .ok false := by simp [alloc.vec.Vec.is_empty,full]
  obtain ⟨t,p,tape,same,len,a,b,layout⟩ := Layout.prepared _ ok
  obtain ⟨o,begin,empty⟩ := Recovery.start t result.diagnostics profile
  obtain ⟨s,init,frames⟩ := rootStart (Recovery.initial t result.diagnostics profile o) result.numbers
  refine ⟨t,p,o,s,?_,same,len,a,b,layout,empty,frames⟩
  obtain ⟨make,out,body,decl⟩ := allocation
  simp only [setup] at init
  simp [parser.parse,lex,make,ne,tape,begin,out,body,decl,init]

end RustM3.Machine
