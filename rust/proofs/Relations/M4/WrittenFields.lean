import Relations.M4.Classes
import Relations.M4.DeclarationOrder

/-! The observable fields of a written declaration. A label denotes one
already interned child's structural class. Numbers occupy a separate,
full-width stream. Sites, parent activations and container addresses
do not contribute fields. The parent of a nested block does. -/

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel Structural

abbrev Labels := Usize → Usize → Usize
abbrev Tape := List Usize × List graph.Number

def fields (k : catalog.Key) : Tape := (k.symbols.val,k.coefficients.val)

def operator (k : lexer.Kind) : Usize :=
  Usize.ofNat k.ctorIdx (by cases k <;> decide)

def parentage (g : graph.Graph) (id : graph.Instance) :=
  (g.bodies.val[id.val]?).toList.flatMap blockCode

def step (l : Labels) (x : graph.Link) := [operator x.op,l 0#usize x.operand]

def term (g : graph.Graph) (l : Labels) : graph.Term → Tape
  | .Number x => ([0#usize],[x])
  | .Text m _ => ([1#usize,m],[])
  | .Boolean b => ([if b then 2#usize else 3#usize],[])
  | .Empty => ([4#usize],[])
  | .Read n => ([5#usize,n],[])
  | .Parameter n => ([6#usize,n],[])
  | .Hole => ([7#usize],[])
  | .Grace n i j => ([8#usize,l 0#usize n,i,j],[])
  | .Block i => (9#usize :: parentage g i,[])
  | .Capture r => ([10#usize,l 1#usize r],[])
  | .List r => ([11#usize,l 1#usize r],[])
  | .Call n r => ([12#usize,l 0#usize n,l 1#usize r],[])
  | .Dot n m _ args r =>
    ([13#usize,l 0#usize n,m,l 0#usize r] ++ args.toList.map (l 1#usize),[])
  | .Select n r => ([14#usize,l 0#usize n,l 1#usize r],[])
  | .Spread n _ => ([15#usize,l 0#usize n],[])
  | .Unary op n => ([16#usize,operator op,l 0#usize n],[])
  | .Binary op n m => ([17#usize,operator op,l 0#usize n,l 0#usize m],[])
  | .Comparison n k =>
    ([18#usize,l 0#usize n] ++
      (g.links.val[k.val]?).toList.flatMap fun links => links.val.flatMap (step l),[])

def slot (l : Labels) (p : graph.Pattern) : Tape :=
  match p.kind with
  | .Bind b =>
    let tag := match b.mode with
      | .Normal => 0#usize
      | .Collecting => 1#usize
      | .Meta => 2#usize
    ([tag,b.name],[])
  | .Sequence ps => ([3#usize,l 2#usize ps],[])
  | .List ps => ([4#usize,l 2#usize ps],[])
  | .Unpack ps => ([5#usize,l 2#usize ps],[])
  | .Number x => ([6#usize],[x])
  | .Text m => ([7#usize,m],[])
  | .Boolean b => ([if b then 8#usize else 9#usize],[])

def patternFields (l : Labels) (ps : List graph.Pattern) : Tape :=
  (ps.flatMap (fun x => (slot l x).1),ps.flatMap (fun x => (slot l x).2))

def arm (g : graph.Graph) (l : Labels) (a : graph.Arm) : List Usize :=
  l 2#usize a.patterns :: parentage g a.body

def detail (r : host.Requirement) :=
  r.name :: wire r.depth

def metadata : Option host.Access → List Usize
  | none | some .Exported => [0#usize]
  | some .Conditional => [1#usize]
  | some (.Captured names owners) =>
    [2#usize,alloc.vec.Vec.len names] ++ names.val ++
      match owners with
      | none => [0#usize]
      | some ds =>
        if ds.val.isEmpty && names.val.isEmpty then [0#usize] else
          [1#usize,alloc.vec.Vec.len ds] ++ ds.val.flatMap detail

def declaration (g : graph.Graph) (access : Slice host.Access) (m : graph.Member) :=
  (g.members.val[m.val]?).toList.flatMap fun p =>
    [p.name,if p.public then 1#usize else 0#usize] ++ metadata (access.val[m.val]?) ++
      parentage g p.body

end RustM4.Written.Keys
