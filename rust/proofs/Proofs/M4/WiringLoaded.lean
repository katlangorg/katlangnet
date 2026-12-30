import Proofs.M4.WiringSource
import Proofs.M4.WiringOwners
import Proofs.M4.WiringPrelude
import Proofs.M4.AbsentPreflight

/-! Address facts for the actual initial graph, including assignment
wrappers, native entries and the final recovery body. Isolate the
raw clause list bound and the remaining stored contents. -/

namespace RustM4.Configured.Absent.Wiring

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h v : graph.Graph} {i j : graph.Instance} {a : graph.Algorithm}
  {back : graph.Algorithm → graph.Graph} {r : lower.Region}

open ParserRoom SourceImage

variable {d : raw.Document} {p : prelude.Prelude} {l : Loaded}
  {t : Slice U16} {ops : Slice prelude.Operation} {cap : Usize} {profile : reader.Profile}

theorem source_bodies (stage : Initial t d ops g h p v) (read : parser.parse t cap profile = .ok d)
    (heads : Heads d.tree) : (Sound h ∧ Nested h) ∧ LocalBodies h ∧ Ownership.Distributed h := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  cases Result.ok_injective (first.symm.trans stage.first)
  obtain ⟨_,start,index,_⟩ := Lowering.start
  cases Result.ok_injective (start.symm.trans stage.first)
  obtain ⟨a,prior,data,_,_,_,len,_,same,all,unused,_,sizes,run⟩ :=
    initial_keep index budget.tables budget.slots
  rw [(ParserRoom.offsets stage.first).bodies,Nat.zero_add] at len
  have done := stage.appended
  rw [run] at done
  obtain ⟨_,call,done⟩ := returned done
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have tail : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have off := offsets stage.first
  have enough : Placed (baseOf 0#usize g) d.tree a :=
    ⟨(Shells.links read).1,heads,by simp [baseOf,off.bodies,len],
      by simp [baseOf,sizes.patterns]⟩
  have changed := EagerStep.owners tail (by simp [enumerated]) call (List.Subset.refl _) enough
  have localAt : ∀ x ∈ a.bodies.val, LocalBody x ∧ x.properties.val = [] := by
    intro x seen
    obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp seen
    have low := (List.getElem?_eq_some_iff.mp get).choose
    rw [len] at low
    obtain ⟨_,atBody,_,_,_,origin,_,early⟩ := all _ _ (List.getElem?_eq_getElem low)
    change a.bodies.val[g.bodies.val.length + k]? = some _ at atBody
    rw [off.bodies,Nat.zero_add] at atBody
    cases Option.some.inj (atBody.symm.trans get)
    obtain ⟨_,atSlot,_,props,_⟩ := unused _ _ (List.getElem?_eq_getElem low)
    rw [off.bodies,Nat.zero_add] at atSlot
    cases Option.some.inj (atSlot.symm.trans get)
    exact ⟨⟨early,origin⟩,props⟩
  refine ⟨⟨changed.keeps ?_,changed.nested (initial_lists stage.first read prior data sizes)⟩,
    changed.localBodies (fun x mem => (localAt x mem).1),
    changed.counted (blank_count (fun x mem => (localAt x mem).2)
      (by rw [same];exact List.length_eq_zero_iff.mp off.members))⟩
  have blank : 0 < a.patterns.val.length := by simp [sizes.patterns,off.patterns]
  refine ⟨blank,?_,?_⟩
  · intro x seen
    obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp seen
    have low := (List.getElem?_eq_some_iff.mp get).choose
    rw [len] at low
    obtain ⟨_,atSlot,kind,_,arms,params,_⟩ := unused _ _ (List.getElem?_eq_getElem low)
    obtain ⟨_,atBody,_,_,_,_,parent,_⟩ := all _ _ (List.getElem?_eq_getElem low)
    rw [off.bodies,Nat.zero_add] at atSlot
    change a.bodies.val[g.bodies.val.length + k]? = some _ at atBody
    rw [off.bodies,Nat.zero_add] at atBody
    cases Option.some.inj (atSlot.symm.trans get)
    cases Option.some.inj (atBody.symm.trans get)
    refine ⟨parent,?_,?_,?_⟩
    · simp [Direct,kind]
    · simpa [params] using blank
    simp [arms]
  simp [same,List.length_eq_zero_iff.mp off.members]

theorem formed (stage : Initial t d ops g h p v) (read : parser.parse t cap profile = .ok d)
    (heads : Heads d.tree) : Sound h ∧ Nested h :=
  (source_bodies stage read heads).1

theorem lowered (stage : Initial t d ops g h p v) (read : parser.parse t cap profile = .ok d)
    (heads : Heads d.tree) : Sound h :=
  (formed stage read heads).1

theorem eager_graph {policy : budget.Policy}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l)
    (heads : Heads d.tree) : (Sound l.program ∧ Nested l.program) ∧
      LocalBodies l.program ∧ Ownership.Distributed l.program := by
  obtain ⟨_,_,again,start,budget,_⟩ := Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  obtain ⟨_,_,_,stage⟩ := initial start budget (sufficient (allocation_room read) fit)
  obtain ⟨safe,limit⟩ := indexed stage fit read (Extent.indices read)
  obtain ⟨_,_,actual,_,_,_,_,last⟩ := loaded stage safe limit profile policy
  cases Result.ok_injective (actual.symm.trans run)
  have finish := (EagerStep.install stage.install).trans
    (EagerStep.slot last (by intro _ _ _;exact nofun)).1
  obtain ⟨⟨body,lists⟩,fresh,count⟩ := source_bodies stage read heads
  exact ⟨⟨finish.keeps body,finish.nested lists⟩,finish.localBodies fresh,finish.counted count⟩

theorem registered {policy : budget.Policy}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l)
    (heads : Heads d.tree) : Sound l.program ∧ Nested l.program :=
  (eager_graph read fit run heads).1

theorem acquired {policy : budget.Policy}
    (read : parser.parse t cap profile = .ok d) (fit : CallerTables.Fits ops none)
    (run : katlang_kernel.acquire t d profile ops policy none = .ok l)
    (heads : Heads d.tree) : Sound l.program :=
  (registered read fit run heads).1

structure Contents (g : graph.Graph) : Prop where
  names : ∀ e ∈ g.nodes.val, ∀ key, e.term = .Read key → key.val < g.names.words.val.length
  patterns : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern g p

theorem Sound.declarations (links : Sound g) (data : Contents g) : Declarations g where
  parameters a seen := (links.bodies a seen).signature
  parents a seen := (links.bodies a seen).parent
  aliases a seen i ref live hit := ((links.bodies a seen).head i ref live hit).elim
  arms a seen := (links.bodies a seen).arms
  members := links.members
  names := data.names
  patterns := data.patterns

end RustM4.Configured.Absent.Wiring
