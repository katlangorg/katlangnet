import Proofs.M4.AssignmentTargets

/-! A raw holder is a body allocated for the right side of a
deconstruction. Property bodies, clause bodies and blocks may reuse an
existing address. They cannot use an assignment holder. -/

namespace RustM4.ParserRoom.Shells

open Aeneas.Std katlang_kernel RustM3 parser

def cell : raw.Declaration → List Nat
  | .Assignment _ _ _ b => [b.val]
  | _ => []

def held (s : raw.Scope) := s.declarations.val.flatMap cell

def cells (a : raw.Tree) := a.bodies.val.flatMap held

def Free (a : raw.Tree) (i : Nat) := i < a.bodies.val.length ∧ i ∉ cells a

def Form (a : raw.Tree) (f : raw.Form) := ∀ i, f = .Block i → Free a i.val

def Member (a : raw.Tree) (x : raw.Declaration) :=
  ∀ spelling (i : raw.Body) visible marker, x = .Property spelling i visible marker → Free a i.val

structure Links (a : raw.Tree) : Prop where
  unique : (cells a).Nodup
  inside : ∀ i ∈ cells a, 0 < i ∧ i < a.bodies.val.length
  empty : ∀ i ∈ cells a, ∀ s, a.bodies.val[i]? = some s → held s = []
  props : ∀ s ∈ a.bodies.val, ∀ x ∈ s.declarations.val, Member a x
  blocks : ∀ e ∈ a.nodes.val, Form a e.form
  arms : ∀ g ∈ a.groups.val, ∀ c ∈ g.branches.val, Free a c.body.val

def Ready (a : raw.Tree) := Links a ∧ 0 < a.bodies.val.length

variable {a b c : raw.Tree} {i j : Nat}

theorem Ready.root (ok : Ready a) : Free a 0 :=
  ⟨ok.2,fun mem => Nat.lt_irrefl _ (ok.1.inside _ mem).1⟩

theorem Links.assign {s : raw.Scope} {p q r} {id : raw.Body} (ok : Links a)
    (seen : s ∈ a.bodies.val) (mem : raw.Declaration.Assignment p q r id ∈ s.declarations.val) :
    0 < id.val ∧ id.val < a.bodies.val.length := by
  apply ok.inside
  exact List.mem_flatMap.mpr ⟨s,seen,List.mem_flatMap.mpr ⟨_,mem,List.mem_singleton_self _⟩⟩

theorem Links.writer {s : raw.Scope} {p q r id} (ok : Links a)
    (read : a.bodies.val[i]? = some s) (mem : raw.Declaration.Assignment p q r id ∈ s.declarations.val) :
    Free a i := by
  refine ⟨(List.getElem?_eq_some_iff.mp read).choose,fun stored => ?_⟩
  have item : id.val ∈ held s := List.mem_flatMap.mpr ⟨_,mem,List.mem_singleton_self _⟩
  rw [ok.empty i stored s read] at item
  cases item

def Carries (a b : raw.Tree) := ∀ i, Free a i → Free b i

theorem Carries.form {f} (move : Carries a b) (h : Form a f) : Form b f :=
  fun i eq => move _ (h i eq)

theorem Carries.member {x} (move : Carries a b) (h : Member a x) : Member b x :=
  fun n i v k eq => move _ (h n i v k eq)

structure Advance (a b : raw.Tree) : Prop where
  valid : Ready a → Ready b
  free : Carries a b

theorem Advance.refl (a) : Advance a a := ⟨id,fun _ h => h⟩

theorem Advance.trans (ab : Advance a b) (bc : Advance b c) : Advance a c :=
  ⟨fun h => bc.valid (ab.valid h),fun i h => bc.free i (ab.free i h)⟩

theorem Advance.same (scopes : b.bodies = a.bodies) (nodes : b.nodes = a.nodes)
    (groups : b.groups = a.groups) : Advance a b := by
  have free : Carries a b := by
    intro i h
    simpa only [Free,cells,scopes] using h
  refine ⟨?_,free⟩
  rintro ⟨ok,n⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,by rwa [scopes]⟩
  · simpa only [cells,scopes] using ok.unique
  · simpa only [cells,scopes] using ok.inside
  · simpa only [cells,scopes] using ok.empty
  · rw [scopes];exact fun s m x k => free.member (ok.props s m x k)
  · rw [nodes];exact fun e h => free.form (ok.blocks e h)
  · rw [groups];exact fun g h c m => free _ (ok.arms g h c m)

theorem Advance.rebind {i j x} (call : raw.Tree.rebind a i j x = .ok b) :
    Advance a b := by
  rw [raw.Tree.rebind] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨u,_⟩,_,call⟩ := returned call
  cases u
  · simp at call
  cases Result.ok_injective call
  exact .same rfl rfl rfl

end RustM4.ParserRoom.Shells
