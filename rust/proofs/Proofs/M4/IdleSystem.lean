import Proofs.M4.IdleSettlement

/-! Enter signature selection with a real, empty first equation
unit. The size of the graph is independent of the absence of work.
Body heads and node positions must still cover the whole graph. -/

namespace RustM4.Configured.Idle

open Aeneas.Std katlang_kernel RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f v : «structure».Facts}
  {l : «structure».solve.Layers} {m : budget.Meter}

variable {a b : signature.Selection}

def singleton {α : Type} (x : α) : Vec α :=
  .from [x] (by have := RustM2.room; simp; omega)

theorem one {α : Type} (x : α) : alloc.vec.Vec.push (alloc.vec.Vec.new _) x = .ok (singleton x) := by
  obtain ⟨v,push,eq⟩ := RustM2.push (alloc.vec.Vec.new _) x (by have := RustM2.room; simp; omega)
  have same : v = singleton x := by apply alloc.vec.Vec.ext; exact eq
  rwa [same] at push

structure Seed (a : signature.Selection) : Prop where
  units : a.system.units = alloc.vec.Vec.new _
  equations : a.system.equations = alloc.vec.Vec.new _
  earlier : a.system.earlier = 0#usize
  order : a.system.order = alloc.vec.Vec.new _
  plans : a.plans = alloc.vec.Vec.new _
  answers : a.answers = alloc.vec.Vec.new _
  ranges : a.ranges = alloc.vec.Vec.new _
  refusals : a.refusals = alloc.vec.Vec.new _
  interrupted : a.interrupted = none

theorem seed (start : signature.Selection.empty = .ok a)
    (openAt : signature.Selection.reopen a g = .ok b) : Seed b := by
  simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,
    catalog.Catalog.new,bind_ok] at start
  cases Result.ok_injective start
  rw [signature.Selection.reopen,signature.System.reopen] at openAt
  obtain ⟨_,work,openAt⟩ := returned openAt
  obtain ⟨_,_,openAt⟩ := returned openAt
  cases Result.ok_injective openAt
  obtain ⟨⟨_,_⟩,_,work⟩ := returned work
  obtain ⟨⟨_,_⟩,_,work⟩ := returned work
  cases Result.ok_injective work
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ordering (empty : s.order.val = []) :
    signature.equations.ordering s = .ok (alloc.vec.Vec.new _) := by
  obtain ⟨q,fresh,blank⟩ := Stack.fresh signature.equations.Step
  simp [signature.equations.ordering,fresh,fetch,empty]
  rw [signature.equations.ordering_loop,Stack.nil blank]
  simp

def firstUnit (sys : signature.System) :=
  {sys with units := singleton (alloc.vec.Vec.new signature.Key)}

theorem equations (empty : s.order.val = []) (regions : s.regions.val = [])
    (ok : Clear m) (g : graph.Graph) (f : «structure».Facts) (ready : Seed a) :
    signature.equations.System.analyze a.system g s f m = .ok (firstUnit a.system,g,m) := by
  have stop : Rest ⟨alloc.vec.Vec.deref s.regions,0⟩ [] := by simp [Rest,regions]
  have blank : Rest ⟨alloc.vec.Vec.deref (alloc.vec.Vec.new graph.Instance),0⟩ [] := by simp [Rest]
  simp only [signature.equations.System.analyze,no_fresh empty,ok.poll,bind_ok,
    uncurry_apply_pair,ite_true,ok.allocate,signature.equations.System.declare,
    ready.units,one,core.slice.Slice.iter,ordering empty]
  rw [signature.equations.System.declare_loop0,exhausted stop]
  simp only [bind_ok,uncurry_apply_pair]
  rw [signature.equations.System.declare_loop1,exhausted blank]
  simp [firstUnit,←ready.order]

theorem prepare (ready : Seed a) :
    let b := {a with system := firstUnit a.system}
    signature.Selection.prepare b = .ok b := by
  dsimp only
  rw [signature.Selection.prepare,signature.Selection.prepare_loop0]
  simp [firstUnit,ready.equations]
  rw [signature.Selection.prepare_loop1]
  simp [ready.earlier]

end RustM4.Configured.Idle
