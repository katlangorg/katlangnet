import Proofs.M4.AssignedAll
import Relations.M4.WrittenInventory
import Proofs.M4.DeclarationsRun

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

open ParentGraph Admit.Walk
variable {d : Network} {xs : List Part} {root : Part} {order : admission.order.Order}
  {i : graph.Instance} {a : graph.Algorithm} {tag : Usize}

theorem reachableField (done : ∀ p ∈ xs, AvailablePart g s p)
    (present : Addresses g xs tag i) : Known s tag i := by
  rcases present with ⟨rfl,mem⟩|⟨rfl,b,mem⟩|⟨rfl,mem⟩|⟨rfl,mem⟩|⟨rfl,mem,b,read,kind⟩
  · exact done (.Expr _) mem
  · exact done (.Rows _ b) mem
  · exact done (.Patterns _) mem
  · exact (done (.Body _) mem).1
  · exact (done (.Body _) mem).2 b read kind

theorem labelValue (marked : Marked s l) (haveIt : Known s tag i) :
    Class s tag i (l tag i) := by
  obtain ⟨x,entry⟩ := haveIt
  rw [marked _ _ _ entry]
  exact entry

theorem faithful (ok : Sound g acc s) (done : ∀ p ∈ xs, AvailablePart g s p)
    (marked : Marked s l) : Faithful g acc xs l := by
  intro t i j hi hj
  obtain ⟨k,left,x⟩ := ok.accurate _ _ _ (labelValue marked (reachableField done hi))
  obtain ⟨q,right,y⟩ := ok.accurate _ _ _ (labelValue marked (reachableField done hj))
  rw [←x l marked,←y l marked,equal_classes ok.catalog left right]
  simp [SameKey,fields]

theorem childrenReady (table : Table g d) (here : root ∈ d.nodes)
    (tour : Tour d [] [root] xs) (done : ∀ p ∈ xs, AvailablePart g s p)
    (mem : preflight.Part.Body i ∈ xs) (read : g.bodies.val[i.val]? = some a) :
    Known s 1#usize a.opens ∧ Scheduled g s (payload a) := by
  have within := tour.expand _ mem (by simp)
  have ready : Scheduled g s (d.children (.Body i)) :=
    fun e he => done _ (within (List.mem_map_of_mem he))
  have children := table.read _ (reachableNodes table here tour mem)
  generalize d.children (.Body i) = es at children ready
  cases children with
  | body other _ _ =>
    cases Option.some.inj (other.symm.trans read)
    constructor
    · exact ready (bare (.Rows _ false)) (by simp [bodyEdges,contents])
    intro e he
    exact ready e (by simp [bodyEdges,contents,he])

end RustM4.Written.Keys
