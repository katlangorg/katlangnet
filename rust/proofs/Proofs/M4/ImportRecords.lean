import Proofs.M4.ImportMembers
import Proofs.M4.ShellBudget
import Relations.M4.SourceImage

/-! Framing the module append. The ordinary lowering proof exposes
the final tables and new members. Run the existing owner theorem from
its intermediate graph to also recover the old member keys and words.
The stronger record argument covers all fields of each earlier body. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel RustM2 Lowering

variable {g h : graph.Graph} {u : graph.Unit} {t : RustM3.Units}
  {d : raw.Document} {cap : Usize} {profile : reader.Profile}

private theorem records (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (count : Counted g)
    (fit : Budget u g t d) (run : lower.append u t d g = .ok (baseOf u g,h)) :
    Keeps g.members.val h.members.val ∧ Keeps g.bodies.val h.bodies.val ∧
      Words.Embeds g.names h.names := by
  obtain ⟨a,_,_,ok,embed,names,len,ids,same,_,empty,prior,sizes,step⟩ :=
    initial_keep index fit.tables fit.slots
  have openSlots : ∀ i, g.bodies.val.length ≤ i → i < a.bodies.val.length →
      ∃ b, a.bodies.val[i]? = some b ∧ Empty b := by
    intro i le lt
    have low : i - g.bodies.val.length < d.tree.bodies.val.length := by omega
    obtain ⟨b,seen,free⟩ := empty _ _ (List.getElem?_eq_getElem low)
    rw [Nat.add_sub_of_le le] at seen
    exact ⟨b,seen,free⟩
  have ready : Prepared a (total d.tree d.tree.bodies.val) := by
    refine ⟨ok,?_,?_⟩
    · intro i x seen
      rw [same]
      by_cases earlier : i.val < g.bodies.val.length
      · rw [prior _ earlier] at seen
        exact count _ _ seen
      obtain ⟨b,get,blank⟩ := openSlots i.val (by omega) (List.getElem?_eq_some_iff.mp seen).choose
      cases Option.some.inj (seen.symm.trans get)
      simp [blank.2.1]
    obtain ⟨_,_,_,_,_,_,_⟩ := fit.reserve
    obtain ⟨_,_,_⟩ := sizes
    have := congrArg (fun v : Vec graph.Property => v.val.length) same
    constructor <;> omega
  have fresh : Fresh a (touched (baseOf u g) d.tree d.tree.bodies.val) := by
    intro i m
    obtain ⟨j,rfl,low,_⟩ := (ParserRoom.Shells.links read).1.edited m
    simp only [baseOf,alloc.vec.Vec.len_val,alloc.vec.Vec.length]
    obtain ⟨b,seen,free⟩ := openSlots (g.bodies.val.length + j) (by omega) (by omega)
    exact ⟨b,seen,free.1,free.2.2.1⟩
  have tail : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have blank : Blank a (g.bodies.val.length + 0) d.tree.bodies.val.length := by
    intro i le lt
    obtain ⟨b,seen,free⟩ := openSlots i.val (by omega) (by omega)
    exact ⟨b,seen,free.2.1⟩
  obtain ⟨b,set,_,_,grow,_⟩ :=
    owners tail fit.members (by simp [baseOf,enumerated]) len.ge ready blank fresh fit.separate
  rw [step,set,bind_ok] at run
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  refine ⟨by rw [←same];exact grow.members,?_,embed.trans grow.words⟩
  intro i x hit
  have low := (List.getElem?_eq_some_iff.mp hit).choose
  have src : Stored i x a := (prior i low).trans hit
  exact Stored.owners (r := baseOf u g) (it := enumerated d.tree.bodies)
    tail (by simp [enumerated]) src low set

theorem preserved (read : parser.parse t cap profile = .ok d)
    (index : Words.Indexed g.names) (count : Counted g) (fit : Budget u g t d)
    (run : lower.append u t d g = .ok (baseOf u g,h)) (old : Existing g h) :
    Preserved g h ∧ h.links.val.length = g.links.val.length + d.tree.links.val.length := by
  obtain ⟨nodes,levels,ls,append,pairs⟩ := Configured.Absent.appended_arrays index fit.tables run
  obtain ⟨members,bodies,names⟩ := records read index count fit run
  exact ⟨⟨nodes,members,bodies,Keeps.append ls append,old.rows,old.heads,names,levels⟩,
    by rw [append,List.length_append,←pairs.length_eq]⟩

end RustM4.SourceImage.Imported
