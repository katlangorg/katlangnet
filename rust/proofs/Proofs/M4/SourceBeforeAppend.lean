import Proofs.M4.SourceGraphAccess
import Proofs.M4.SourceAppendReads

/-! Information about previously installed documents used to admit
another one. The distinguished empty row survives insertions and
redirects. In particular it cannot point to an older expression
when the loader visits a newly generated helper's opens. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire Configured.Absent

structure Registered (g : graph.Graph) : Prop where
  empty : Ownership.containsRows g 0#usize []
  sound : Wiring.Sound g
  nested : Wiring.Nested g
  members : PropertyOwners.Listed g

namespace Registered

variable {g h : graph.Graph}

theorem initial {price o l n tasks} (first : Departure price o l g n tasks) :
    Registered g := by
  cases first with
  | start _ _ read _ stage _ _ _ _ _ _ _ _ _ _ =>
    obtain ⟨body,lists⟩ := Wiring.formed stage read (ParserRoom.PatternSlots.parsed read).groups
    have build := Wiring.Full.install stage.install
    have source := PropertyOwners.append _ _ _ _ (PropertyOwners.empty _ stage.first) _ stage.appended
    have installed := PropertyOwners.install _ _ source _ stage.install
    have links := build.keeps body
    exact ⟨stage.reserved.rows,⟨links.blank,links.bodies,links.members⟩,
      build.nested lists,installed⟩

theorem safe (prior : Registered g) (access : GraphAccess g) : Safe g := by
  obtain ⟨_,read,_⟩ := prior.empty
  exact ⟨(List.getElem?_eq_some_iff.mp read).choose,
    fun a mem => ⟨access.safe.opens a mem,access.safe.outputs a mem⟩,
    fun e mem => ⟨access.safe.terms e mem,access.safe.callees e mem⟩⟩

theorem reads {unit t cap profile d} (prior : Registered g) (access : GraphAccess g)
    (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h)) :
    Readable h :=
  (source_append_reads read index fit (prior.safe access) call).readable
    (PropertyOwners.append _ _ _ _ prior.members _ call)

theorem mark {id unit} (prior : Registered g) (edit : Marked g h id unit) :
    Registered h := by
  obtain ⟨a,bs,get,rfl,set⟩ := edit
  have length : bs.val.length = g.bodies.val.length := by rw [set,List.length_set]
  refine ⟨prior.empty,⟨prior.sound.blank,?_,?_⟩,prior.nested,prior.members.1,?_⟩
  · intro b hit
    change b ∈ bs.val at hit
    change Wiring.Body bs.val.length g.patterns.val.length b
    rw [length]
    rw [set] at hit
    rcases List.mem_or_eq_of_mem_set hit with old|rfl
    · exact prior.sound.bodies b old
    have ok := prior.sound.bodies a (List.mem_of_getElem? get)
    cases unit <;> exact ⟨ok.parent,ok.head,ok.signature,ok.arms⟩
  · intro m mem
    change m.body.val < bs.val.length
    rw [length]
    exact prior.sound.members m mem
  intro i b hit
  change bs.val[i.val]? = some b at hit
  rw [set] at hit
  by_cases same : id.val = i.val
  · cases UScalar.eq_of_val_eq same
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp get).choose] at hit
    cases Option.some.inj hit
    cases unit <;> exact prior.members.2 id a get
  rw [List.getElem?_set_ne same] at hit
  exact prior.members.2 _ _ hit

theorem splice {node holder id} (prior : Registered g) (inside : id.val < g.bodies.val.length)
    (edit : Replacement g h node holder id) : Registered h := by
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    exact ⟨prior.empty,⟨prior.sound.blank,prior.sound.bodies,prior.sound.members⟩,
      prior.nested,prior.members⟩
  | some m =>
    obtain ⟨p,members,read,rfl,set⟩ := edit
    refine ⟨prior.empty,⟨prior.sound.blank,prior.sound.bodies,?_⟩,prior.nested,
      prior.members.1,?_⟩
    · intro q mem
      change q ∈ members.val at mem
      rw [set] at mem
      rcases List.mem_or_eq_of_mem_set mem with old|rfl
      · exact prior.sound.members q old
      exact inside
    intro i a hit k mem
    obtain ⟨q,get,owner⟩ := prior.members.2 _ _ hit k mem
    by_cases same : m.val = k.val
    · cases UScalar.eq_of_val_eq same
      cases Option.some.inj (get.symm.trans read)
      exact ⟨{p with body := id},by
        change members.val[m.val]? = _
        rw [set,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose],owner⟩
    exact ⟨q,by
      change members.val[k.val]? = _
      rw [set,List.getElem?_set_ne same,get],owner⟩

end Registered
end RustM4.SourceAdmission.SourceBranches
