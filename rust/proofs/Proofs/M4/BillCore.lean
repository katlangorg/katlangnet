import Proofs.M4.ScopeRowSpace
import Proofs.M4.MemberSource
import Proofs.M4.ForestLookup
import Proofs.M4.BundleBodies
import Proofs.M4.BundleReached

/-! A body can be the destination of a member and also of an arm.
Keep these counts separate. An open or output uses its own row
address, except for the empty sentinel at zero. -/

namespace RustM4.Configured.Absent.Bill

open Aeneas.Std katlang_kernel Ownership RowStorage

def pair (a : graph.Algorithm) : List Nat := [a.opens.val,a.output.val]

def destinations (g : graph.Graph) := g.members.val.map fun p => p.body.val

def stock (n i : Nat) : Int := if i < n then 1 else 0

def members (g : graph.Graph) (i : Nat) : Int :=
  stock g.bodies.val.length i - (destinations g).count i

def arms (g : graph.Graph) (i : Nat) : Int :=
  stock g.bodies.val.length i - (g.bodies.val.flatMap branches).count i

def rows (g : graph.Graph) (i : Nat) : Int :=
  stock g.rows.val.length i - (g.bodies.val.flatMap pair).count i

def Blank (g : graph.Graph) := (g.rows.val[0]?).map (·.val.length) = some 0

abbrev Fee := Nat → Int

def free : Fee := fun _ => 0
def cost (xs : List Nat) : Fee := fun i => xs.count i
def use (k : Nat) := cost [k]
def earn (k : Nat) : Fee := fun i => -use k i

structure Step (g h : graph.Graph) (m a r : Fee) : Prop where
  blank : Blank g → Blank h
  targets : ∀ i, members g i ≤ members h i + m i
  branches : ∀ i, arms g i ≤ arms h i + a i
  bundles : ∀ i, 0 < i → rows g i ≤ rows h i + r i

abbrev Moves (g h : graph.Graph) := Step g h free free free

variable {g h v : graph.Graph} {m a r n b s : Fee}

theorem Step.trans (one : Step g h m a r) (two : Step h v n b s) :
    Step g v (fun i => m i + n i) (fun i => a i + b i) (fun i => r i + s i) := by
  refine ⟨two.blank ∘ one.blank,?_,?_,?_⟩
  · intro i
    have := one.targets i
    have := two.targets i
    omega
  · intro i
    have := one.branches i
    have := two.branches i
    omega
  intro i pos
  have := one.bundles i pos
  have := two.bundles i pos
  omega

theorem Step.adjust (step : Step g h m a r)
    (bound : ∀ i, m i ≤ n i ∧ a i ≤ b i ∧ r i ≤ s i) : Step g h n b s := by
  refine ⟨step.blank,?_,?_,?_⟩
  · intro i
    have := step.targets i
    have := bound i
    omega
  · intro i
    have := step.branches i
    have := bound i
    omega
  intro i pos
  have := step.bundles i pos
  have := bound i
  omega

theorem Step.before (one : Moves g h) (two : Step h v m a r) : Step g v m a r :=
  (one.trans two).adjust fun _ => by simp [free]

theorem Step.after (one : Step g h m a r) (two : Moves h v) : Step g v m a r :=
  (one.trans two).adjust fun _ => by simp [free]

theorem Step.same (bs : h.bodies = g.bodies) (ps : h.members = g.members)
    (rs : h.rows = g.rows) : Moves g h := by
  constructor <;> simp [Blank,members,arms,rows,destinations,bs,ps,rs,free]

theorem Step.refl (g) : Moves g g := .same rfl rfl rfl

theorem Step.names (g : graph.Graph) (w : graph.Names) : Moves g {g with names := w} :=
  .same rfl rfl rfl

theorem Step.expression {t site id} (call : graph.Graph.expression g t site = .ok (id,h)) :
    Moves g h := by
  unfold graph.Graph.expression at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact .same rfl rfl rfl

theorem Step.signature {xs id} (call : graph.Graph.signature g xs = .ok (id,h)) :
    Moves g h := by
  obtain ⟨_,eq,_⟩ := Host.Shape.signed call
  rw [eq]
  exact .same rfl rfl rfl

theorem increase (n i : Nat) : stock (n+1) i = stock n i + use n i := by
  by_cases eq : n = i
  · subst i; simp [use,cost,stock]
  simp [use,cost,eq,stock]
  split_ifs <;> omega

end RustM4.Configured.Absent.Bill
