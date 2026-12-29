import Proofs.M4.ShellRecords

/-! Initial member reservations after checking body addresses. The
first pattern vector is already occupied. A clause's parameter index
still has to leave space for that offset. -/

namespace RustM4.ParserRoom.Shells

open Aeneas.Std katlang_kernel RustM3 parser

open Lowering

variable {a : raw.Tree} {r : lower.Region}

theorem Links.edited (ok : Links a) {i : Nat} (mem : i ∈ touched r a a.bodies.val) :
    ∃ j, i = r.bodies.val + j ∧ Free a j := by
  obtain ⟨s,_,localEdits⟩ := List.mem_flatMap.mp mem
  obtain ⟨x,_,use⟩ := List.mem_flatMap.mp localEdits
  cases x with
  | Clauses id =>
    simp only [writes] at use
    split at use
    · rename_i g hit
      obtain ⟨c,seen,rfl⟩ := List.mem_map.mp use
      exact ⟨_,rfl,ok.arms g (List.mem_of_getElem? hit) c seen⟩
    cases use
  | Property | Assignment => cases use

/-- Conditions still needed for a declaration when lowering into the
empty graph. No extra storage hypothesis is needed for an assignment. -/
def Written (t : Units) (a : raw.Tree) : raw.Declaration → Prop
  | .Property spelling _ _ _ => Words.Within t spelling
  | .Assignment .. => True
  | .Clauses i => ∃ g head cs, a.groups.val[i.val]? = some g ∧
      g.branches.val = head :: cs ∧ Words.Within t head.name ∧
      (g.grouping = .Ordinary → cs = []) ∧
      ∀ c ∈ g.branches.val, c.parameters.val < Usize.max

variable {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
  {g : graph.Graph}

theorem valid (read : parser.parse t cap profile = .ok d) (fresh : graph.Graph.empty = .ok g)
    {s : raw.Scope} (seen : s ∈ d.tree.bodies.val) {x : raw.Declaration}
    (mem : x ∈ s.declarations.val) :
    ValidMember (baseOf 0#usize g) t d.tree d.tree.bodies.val.length x ↔ Written t d.tree x := by
  have ok := (links read).1
  have b := offsets fresh
  have zero : (baseOf 0#usize g).bodies.val = 0 := by
    simp [baseOf,b.bodies]
  have one : (baseOf 0#usize g).patterns.val = 1 := by
    simp [baseOf,b.patterns]
  cases x with
  | Assignment i j p id =>
    rw [Targets.assignment_member read seen mem,zero,Nat.zero_add]
    exact ⟨fun _ => trivial,fun _ => (ok.assign seen mem).2⟩
  | Property spelling id vis mark =>
    constructor
    · intro v
      cases v with
      | single word _ => exact word
    intro word
    apply ValidMember.single word
    rw [zero,Nat.zero_add]
    exact (ok.props s seen _ mem spelling id vis mark rfl).1
  | Clauses id =>
    constructor
    · intro v
      cases v with
      | family hit nonempty word single address =>
        refine ⟨_,_,_,hit,nonempty,word,single,?_⟩
        intro c member
        have room := (address c member).2
        rw [one] at room
        omega
    rintro ⟨family,_,_,hit,nonempty,word,single,rest⟩
    apply ValidMember.family hit nonempty word single
    intro c member
    have room := rest c member
    rw [one,zero,Nat.zero_add]
    exact ⟨(ok.arms family (List.mem_of_getElem? hit) c member).1,by omega⟩

theorem requirements (le : t.val.length ≤ 2097152) (read : parser.parse t cap profile = .ok d)
    (fresh : graph.Graph.empty = .ok g) :
    Budget 0#usize g t d ↔
      1 + allocationCount d ≤ Usize.max ∧
      (∀ s ∈ d.tree.bodies.val, ∀ p ∈ s.declarations.val, Written t d.tree p) ∧
      (touched (baseOf 0#usize g) d.tree d.tree.bodies.val).Nodup := by
  rw [ParserRoom.requirements le read fresh]
  exact ⟨fun h => ⟨h.1,fun s m p x => (valid read fresh m x).mp (h.2.1 s m p x),h.2.2⟩,
    fun h => ⟨h.1,fun s m p x => (valid read fresh m x).mpr (h.2.1 s m p x),h.2.2⟩⟩

end RustM4.ParserRoom.Shells
