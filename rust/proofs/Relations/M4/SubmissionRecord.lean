import Relations.M4.Submission

/-! The handles and contents of the construction history. The builder
has no role in the definition of the expected result of any request. -/

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel

def builtinId : host.Builtin → graph.Identity
  | .If => 0#usize
  | .While => 1#usize
  | .Repeat => 2#usize
  | .Atoms => 3#usize
  | .Range => 4#usize
  | .Filter => 5#usize
  | .Map => 6#usize
  | .Order => 7#usize
  | .OrderDesc => 8#usize
  | .Count => 9#usize
  | .Contains => 10#usize
  | .First => 11#usize
  | .Last => 12#usize
  | .Distinct => 13#usize
  | .Take => 14#usize
  | .Skip => 15#usize
  | .Min => 16#usize
  | .Max => 17#usize
  | .Sum => 18#usize
  | .Avg => 19#usize
  | .Reduce => 20#usize
  | .Tick => 21#usize

def contract : host.Builtin → graph.Contract
  | .While | .Repeat => .Loop
  | .Filter | .Map | .Reduce => .Callback
  | _ => .Values

def native (b : host.Builtin) : graph.Algorithm :=
  ⟨builtinId b,builtinId b,none,false,none,.Native (contract b),false,0#usize,0#usize,
    alloc.vec.Vec.new _,0#usize,alloc.vec.Vec.new _,none⟩

def clause (b : host.Branch) : graph.Arm := ⟨b.head,b.body,none,none,none,false⟩

def payload (x : host.Algorithm) (ids : alloc.vec.Vec graph.Member)
    (arms : alloc.vec.Vec graph.Arm) : graph.Algorithm :=
  let (k,p,r) := match x.body with
    | .User ps explicit rows => (if explicit then graph.Definition.Written else .Inferred,ps,rows)
    | .Conditional _ => (.Family,0#usize,0#usize)
    | .Alias target ref => (.Alias target ref false,0#usize,0#usize)
  ⟨x.identity,x.identity,none,false,x.scope.parent,k,false,p,x.scope.opens,ids,r,arms,none⟩

def branches : host.Body → List graph.Arm
  | .Conditional arms => arms.val.map clause
  | _ => []

def invalid (s : host.Submission) (a : host.Algorithm) : Bool :=
  match a.body with
  | .Conditional _ => if a.scope.declarations.val.isEmpty then s.invalid else true
  | _ => s.invalid

structure Algorithm (s t : host.Submission) (id : Usize) (x : host.Algorithm) : Prop where
  outer : t = {s with arena := t.arena,access := t.access,invalid := invalid s x}
  frame : t.arena = {s.arena with next_identity := t.arena.next_identity, bodies := t.arena.bodies,members := t.arena.members}
  fresh : t.arena.next_identity.val = s.arena.next_identity.val + 1
  position : id.val = s.arena.bodies.val.length
  body : ∃ ids arms, t.arena.bodies.val = s.arena.bodies.val ++ [payload x ids arms] ∧
    ids.val.map (·.val) = List.range' s.arena.members.val.length x.scope.declarations.val.length ∧
    arms.val = branches x.body
  declarations : t.arena.members.val = s.arena.members.val ++
    x.scope.declarations.val.map (Registration.property id)
  access : t.access.val = s.access.val ++ x.scope.declarations.val.map (·.access)

def Preserved (s : host.Submission) (q : Request) (id : Usize) (t : host.Submission) : Prop :=
  let g := s.arena
  match q with
  | .word text => t = {s with arena := {g with names := t.arena.names}} ∧
    Words.Embeds g.names t.arena.names ∧ Words.Spells t.arena.names id (.text text.val) ∧
    (∀ i, Words.Spells t.arena.names i (.text text.val) → i = id) ∧
    t.arena.names.words.val.length ≤ g.names.words.val.length + 1
  | .expression e span =>
    t = {s with arena := {g with nodes := t.arena.nodes,links := t.arena.links}} ∧
    id.val = g.nodes.val.length ∧ Links g e t.arena.links ∧
    t.arena.nodes.val = g.nodes.val ++
      [⟨written (alloc.vec.Vec.len g.links) e,location span,location span⟩]
  | .rows xs => t = {s with arena := {g with rows := t.arena.rows}} ∧
    id.val = g.rows.val.length ∧ t.arena.rows.val = g.rows.val ++ [xs]
  | .patterns xs => t = {s with arena := t.arena} ∧ Signature g t.arena id xs.val
  | .level l => Parent s t id l []
  | .named l ns => Parent s t id l ns.val
  | .builtin b =>
    t = {s with arena := {g with bodies := t.arena.bodies,next_identity := t.arena.next_identity}} ∧
    t.arena.next_identity.val = g.next_identity.val + 1 ∧ id.val = g.bodies.val.length ∧
    t.arena.bodies.val = g.bodies.val ++ [native b]
  | .algorithm a => Algorithm s t id a

structure Blank (s : host.Submission) : Prop where
  declarations : s.arena.bodies.val = []
  members : s.arena.members.val = []
  names : s.arena.names.words.val = []
  nodes : s.arena.nodes.val = []
  links : s.arena.links.val = []
  rows : s.arena.rows.val = [alloc.vec.Vec.new _]
  patterns : s.arena.patterns.val = [alloc.vec.Vec.new _]
  identities : s.arena.next_identity.val = 0
  levels : s.arena.levels.val = []
  parents : s.parents.val = []
  access : s.access.val = []
  valid : s.invalid = false

inductive Record : List Request → List Usize → host.Submission → Prop where
  | initial {s} : Blank s → Record [] [] s
  | next {qs ids s q id t} : Record qs ids s → Preserved s q id t →
    Record (qs ++ [q]) (ids ++ [id]) t

end RustM4.Host.Input
