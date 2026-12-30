import Proofs.M4.SourceGraphAccess
import Proofs.M4.SourceNarrowRates

/-! Reserve the combined address space used by structural preflight,
in addition to individual vector capacities. The original source and
each fresh response pay for one parser start. A cache hit needs no
new syntax even when it consumes aggregate credit. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire Configured.Absent

def additions (a : raw.Tree) :=
  a.bodies.val.length + a.nodes.val.length + 2 * a.bundles.val.length +
    2 * a.patterns.val.length + laterSlots a a.bodies.val

def SlotPrice :=
  ∀ t cap profile d, parser.parse t cap profile = .ok d →
    additions d.tree ≤ 380 * t.val.length + 301

def futureSlots (l : Loader) := spare 380 l + 5 * remaining l

structure SlotRoom (g : graph.Graph) (credit : Nat) : Prop where
  cells : Host.Storage.cells g + credit + 2 ≤ Usize.max
  arms : ∃ p, Narrow g p ∧ p + credit + 4 ≤ Usize.max
  links : ∀ xs ∈ g.links.val, xs.val.length < Usize.max

variable {g h : graph.Graph} {l : Loader} {i j : Nat}

theorem SlotRoom.less (before : SlotRoom g i) (le : j ≤ i) : SlotRoom g j := by
  obtain ⟨size,⟨p,fan,room⟩,links⟩ := before
  exact ⟨by omega,⟨p,fan,by omega⟩,links⟩

theorem SlotRoom.space (before : SlotRoom g i) : Host.Storage.Space g [] := by
  obtain ⟨size,⟨p,fan,room⟩,links⟩ := before
  refine ⟨by rw [List.length_nil]; omega,?_,by simp,links⟩
  intro b mem
  change fanout b + 4 ≤ Usize.max
  have := fan b mem
  omega

theorem SlotRoom.mark {id unit} (before : SlotRoom g i) (edit : Marked g h id unit) :
    SlotRoom h i := by
  obtain ⟨a,bs,get,rfl,set⟩ := edit
  obtain ⟨size,⟨p,fan,room⟩,links⟩ := before
  refine ⟨?_,⟨p,?_,room⟩,links⟩
  · simpa only [Host.Storage.cells,set,List.length_set] using size
  intro b hit
  change b ∈ bs.val at hit
  rw [set] at hit
  rcases List.mem_or_eq_of_mem_set hit with old|rfl
  · exact fan b old
  cases unit <;> exact fan a (List.mem_of_getElem? get)

theorem SlotRoom.splice {node holder id} (before : SlotRoom g i)
    (edit : Replacement g h node holder id) : SlotRoom h i := by
  cases holder with
  | none =>
    obtain ⟨e,nodes,_,rfl,set⟩ := edit
    refine ⟨?_,before.arms,before.links⟩
    simpa only [Host.Storage.cells,set,List.length_set] using before.cells
  | some m =>
    obtain ⟨p,members,_,rfl,_⟩ := edit
    exact ⟨before.cells,before.arms,before.links⟩

theorem sent_slots {v : Requests} {url : graph.Name}
    (room : l.state.requests.val.length < l.limits.count.val)
    (log : v.val = l.state.requests.val ++ [url]) :
    futureSlots (sent l v) + 301 = futureSlots l := by
  have spareRoom := sent_cost room log 380
  have rest : remaining (sent l v) + 1 = remaining l := by
    simp only [remaining,sent,log,List.length_append,List.length_singleton]
    omega
  unfold futureSlots
  omega

theorem saved_slots {r room text s v} (saved : Saved l g r room text s v) :
    futureSlots (logged l text v) + 380 * text.val.length = futureSlots l := by
  have room := saved.cost 380
  have eq : remaining (logged l text v) = remaining l := rfl
  unfold futureSlots
  omega

end RustM4.SourceAdmission.SourceBranches
