import Proofs.M4.SourceBranchVisit
import Proofs.M4.Queue

/-! A queued clause must still denote a stored branch after a module
extends the graph. A conditional assertion about an absent address
would give no information if that address were later allocated. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage modules.acquire

def Stored (g : graph.Graph) (i : graph.Instance) : Prop :=
  ∃ a, g.bodies.val[i.val]? = some a ∧ a.kind = .Branch

def PointsToBranches (g : graph.Graph) (a : graph.Algorithm) : Prop :=
  a.kind = .Family → ∀ arm ∈ a.arms.val, Stored g arm.body

structure Guarded (g : graph.Graph) : Prop where
  waiting : Waiting g
  arms : ∀ a ∈ g.bodies.val, PointsToBranches g a

def Carries (g h : graph.Graph) : Prop :=
  ∀ i, Stored g i → Stored h i

def Queued (g : graph.Graph) (xs : List Step) : Prop :=
  ∀ c x, Step.Visit c x ∈ xs → ∀ w, x.branch = some w → Stored g w.body

variable {g h v : graph.Graph} {xs ys : List Step} {i : graph.Instance}

theorem Stored.branch (found : Stored g i) : Branch g i := by
  obtain ⟨a,get,kind⟩ := found
  intro b hit
  cases Option.some.inj (get.symm.trans hit)
  exact kind

theorem Carries.trans (one : Carries g h) (two : Carries h v) : Carries g v :=
  fun j ok => two j (one j ok)

theorem Queued.later (q : Queued g xs) (move : Carries g h) : Queued h xs :=
  fun c x mem w flag => move _ (q c x mem w flag)

theorem Queued.discover {key start loads c} (ok : Guarded g)
    (scan : modules.discover.sites g key start = .ok loads) (q : Queued g xs) :
    Queued g (Loading.visits c loads.val ++ xs) := by
  intro context x mem w flag
  rcases List.mem_append.mp mem with hit|hit
  · obtain ⟨site,read,eq⟩ := List.mem_map.mp hit
    cases eq
    obtain ⟨a,found,family,arm,seen,body⟩ := source_discovery_family scan x read w flag
    rw [← body]
    exact ok.arms a found family arm seen
  exact q context x hit w flag

theorem Queued.finish {r unit errors} (q : Queued g xs) :
    Queued g (.Complete r unit errors :: xs) := by
  intro c x mem
  exact q c x (List.mem_cons.mp mem |>.resolve_left (by intro eq; cases eq))

theorem Guarded.extend (ok : Guarded g) (old : Lowering.Keeps g.bodies.val h.bodies.val)
    (new : ∀ k a, g.bodies.val.length ≤ k → h.bodies.val[k]? = some a →
      a.pending = false ∧ PointsToBranches h a) : Guarded h ∧ Carries g h := by
  have move : Carries g h := by
    rintro j ⟨a,get,kind⟩
    exact ⟨a,old _ _ get,kind⟩
  refine ⟨⟨?_,?_⟩,move⟩
  · intro j a read flag
    by_cases prior : j.val < g.bodies.val.length
    · have get := List.getElem?_eq_getElem prior
      cases Option.some.inj ((old _ _ get).symm.trans read)
      exact ok.waiting j _ get flag
    have clear := (new _ _ (Nat.le_of_not_gt prior) read).1
    cases flag.symm.trans clear
  intro a mem
  obtain ⟨k,read⟩ := List.mem_iff_getElem?.mp mem
  by_cases prior : k < g.bodies.val.length
  · have get := List.getElem?_eq_getElem prior
    cases Option.some.inj ((old _ _ get).symm.trans read)
    exact fun family arm hit => move _ (ok.arms _ (List.mem_of_getElem? get) family arm hit)
  exact (new _ _ (Nat.le_of_not_gt prior) read).2

theorem Guarded.same (ok : Guarded g) (eq : h.bodies = g.bodies) : Guarded h ∧ Carries g h := by
  apply ok.extend
  · intro k a read
    rwa [eq]
  intro k a high read
  rw [eq,List.getElem?_eq_none high] at read
  cases read

theorem Guarded.splice {node holder id} (ok : Guarded g)
    (change : Replacement g h node holder id) : Guarded h ∧ Carries g h := by
  apply ok.same
  cases holder <;> obtain ⟨_,_,_,rfl,_⟩ := change <;> rfl

end RustM4.SourceAdmission.SourceBranches
