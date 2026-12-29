import Proofs.M4.Owners
import Proofs.M4.Bodies
import Proofs.M4.CoreBridge

/-! Totality of the extracted lowering, on an independent structural
input domain. This theorem consumes an actual document and permits a
nonempty importing graph. No addresses, signatures, body views, or
successful calls in the lowering are hypotheses. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

variable {u : graph.Unit} {g h : graph.Graph} {t : Slice U16} {d : raw.Document}

private theorem bounds (fit : Budget u g t d) {i : Nat}
    (mem : i ∈ touched (baseOf u g) d.tree d.tree.bodies.val) :
    g.bodies.val.length ≤ i ∧ i < g.bodies.val.length + d.tree.bodies.val.length := by
  obtain ⟨s,get,atList⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,hit,atGroup⟩ := List.mem_flatMap.mp atList
  have valid := fit.members s get p hit
  cases valid with
  | single | assignment => cases atGroup
  | family lookup _ _ _ room =>
    simp only [writes,lookup] at atGroup
    obtain ⟨c,seen,rfl⟩ := List.mem_map.mp atGroup
    exact ⟨Nat.le_add_right _ _,(room c seen).1⟩

/-- The conservative allocation count already used by the lowering budget. -/
def allocationCount (d : raw.Document) : Nat :=
  d.tree.nodes.val.length + headCount d + d.tree.bundles.val.length +
    d.tree.patterns.val.length + d.tree.bodies.val.length + total d.tree d.tree.bodies.val

private theorem capacity {left : Nat} (room : Space g (allocationCount d + left))
    (sizes : Sizes g h d.tree)
    (names : h.names.words.val.length ≤ g.names.words.val.length + d.tree.nodes.val.length + headCount d)
    (bodies : h.bodies.val.length = g.bodies.val.length + d.tree.bodies.val.length)
    (identities : h.next_identity.val = g.next_identity.val + d.tree.bodies.val.length)
    (same : h.members = g.members) : Space h (total d.tree d.tree.bodies.val + left) := by
  unfold allocationCount at room
  obtain ⟨_,_,_,_,_,_,_⟩ := room
  obtain ⟨_,_,_⟩ := sizes
  have := congrArg (fun v : Vec graph.Property => v.val.length) same
  constructor <;> omega

theorem append_room {left : Nat} (index : Words.Indexed g.names) (count : Counted g)
    (fit : Budget u g t d) (room : Space g (allocationCount d + left)) :
    ∃ h, Existing g h ∧ lower.append u t d g = .ok (baseOf u g,h) ∧ Prepared h left ∧
      CoreView.Linked (baseOf u g) t d h ∧ Bodies (baseOf u g) g.next_identity.val d.tree h := by
  obtain ⟨a,kept,tables,ok,_,size,len,ids,same,all,empty,prior,sizes,run⟩ :=
    initial_keep index fit.tables fit.slots
  have openSlots : ∀ i, g.bodies.val.length ≤ i →
      i < g.bodies.val.length + d.tree.bodies.val.length →
      ∃ b, a.bodies.val[i]? = some b ∧ Empty b := by
    intro i le lt
    have low : i - g.bodies.val.length < d.tree.bodies.val.length := by omega
    obtain ⟨b,seen,free⟩ := empty _ _ (List.getElem?_eq_getElem low)
    rw [Nat.add_sub_of_le le] at seen
    exact ⟨b,seen,free⟩
  have counted : Counted a := by
    intro i x seen
    have lt := (List.getElem?_eq_some_iff.mp seen).choose
    rw [same]
    by_cases earlier : i.val < g.bodies.val.length
    · rw [prior _ earlier] at seen
      exact count _ _ seen
    obtain ⟨b,get,blank⟩ := openSlots i.val (by omega) (by omega)
    cases Option.some.inj (seen.symm.trans get)
    simp [blank.2.1]
  have unused' : Fresh a (touched (baseOf u g) d.tree d.tree.bodies.val) := by
    intro i m
    obtain ⟨lo,hi⟩ := bounds fit m
    obtain ⟨b,seen,free⟩ := openSlots i lo hi
    exact ⟨b,seen,free.1,free.2.2.1⟩
  have blank : Blank a g.bodies.val.length d.tree.bodies.val.length := by
    intro i le lt
    obtain ⟨b,seen,free⟩ := openSlots i.val le lt
    exact ⟨b,seen,free.2.1⟩
  have ready : Prepared a (total d.tree d.tree.bodies.val + left) :=
    ⟨ok,counted,capacity room sizes size len ids same⟩
  have tail : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  obtain ⟨h,done,final,grow,stable,_,registered⟩ :=
    owners_room tail fit.members (by simp [baseOf,enumerated]) len.ge ready blank unused' fit.separate
  have members : CoreView.Members (baseOf u g) t d.tree h := by
    intro i s read j b edge stored
    have pos : j.val = (baseOf u g).bodies.val + (enumerated d.tree.bodies).count.val + i.val := edge
    obtain ⟨x,seen,held⟩ := registered i.val s read j pos
    cases Option.some.inj (stored.symm.trans seen)
    exact held
  have earlier : Existing g h := ⟨kept.rows.trans grow.rows,kept.heads.trans grow.patterns⟩
  refine ⟨h,earlier,by rw [run,done,bind_ok],final,
    ⟨grow.tables tables,⟨_,grow.shells all⟩,members,?_⟩,grow.shells all⟩
  intro i s read j edge outside
  obtain ⟨b,seen,free⟩ := empty _ _ read
  have pos : j.val = (baseOf u g).bodies.val + i.val := edge
  obtain ⟨c,stored,kept⟩ := stable j b (by rw [pos]; exact seen) (by rwa [pos])
  exact ⟨c,stored,kept.kind.trans free.1,kept.parameters.trans free.2.2.2.1,
    by rw [kept.arms]; exact free.2.2.1⟩

theorem append_keep (index : Words.Indexed g.names) (count : Counted g) (fit : Budget u g t d) :
    ∃ h, Existing g h ∧ lower.append u t d g = .ok (baseOf u g,h) ∧ Words.Indexed h.names ∧ Counted h ∧
      CoreView.Linked (baseOf u g) t d h ∧ Bodies (baseOf u g) g.next_identity.val d.tree h := by
  obtain ⟨h,earlier,run,final,linked⟩ := append_room (left := 0) index count fit fit.reserve
  exact ⟨h,earlier,run,final.indexed,final.counted,linked⟩

theorem append (index : Words.Indexed g.names) (count : Counted g) (fit : Budget u g t d) :
    ∃ h, lower.append u t d g = .ok (baseOf u g,h) ∧ Words.Indexed h.names ∧ Counted h ∧
      CoreView.Linked (baseOf u g) t d h ∧ Bodies (baseOf u g) g.next_identity.val d.tree h := by
  obtain ⟨h,_,result⟩ := append_keep index count fit
  exact ⟨h,result⟩

theorem root (doc : raw.Document) {r : lower.Region}
    (fits : ∀ b : raw.Body, doc.root = some b → Room r.bodies b) :
    ∃ id, lower.root r doc = .ok id ∧
      (id = none ↔ doc.root = none) ∧
      ∀ b, doc.root = some b → ∃ j, id = some j ∧ Edge r.bodies b j := by
  cases hroot : doc.root with
  | none => exact ⟨none,by simp [lower.root,hroot],by simp,by simp⟩
  | some b =>
    obtain ⟨j,get,edge⟩ := body_at _ _ (fits _ hroot)
    refine ⟨some j,by simp [lower.root,hroot,get],by simp,?_⟩
    intro a eq
    cases Option.some.inj eq
    exact ⟨j,rfl,edge⟩

end RustM4.Lowering
