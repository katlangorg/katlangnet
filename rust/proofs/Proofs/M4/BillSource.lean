import Proofs.M4.BillOwners
import Proofs.M4.BillDistinct

/-! Enter the main document at body offset zero and row offset
one. Each nonzero row address comes from a distinct raw bundle.
Each source destination can be charged once to the body table. -/

namespace RustM4.Configured.Absent.Bill

open Aeneas.Std katlang_kernel RustM2 RustM3 Lowering ParserRoom SourceImage

variable {g h v : graph.Graph} {d : raw.Document} {p : prelude.Prelude}
  {t : Slice U16} {ops : Slice prelude.Operation} {cap : Usize} {profile : reader.Profile}

theorem raw_space (read : parser.parse t cap profile = .ok d) (i : Nat) :
    0 ≤ Bundles.balance d.tree i := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨_,_,_,_,_,_,seen,_,tree⟩ := actual le read
    rw [←tree]
    obtain ⟨xs,_,bound⟩ := Bundles.reached seen
    exact Int.le_trans (by unfold Bundles.reserve; omega) (bound i)
  obtain ⟨l,_,get,lex,_,_⟩ := Lex.tokenize t cap
  simp [Lex.Document,le] at lex
  obtain ⟨empty,_,_⟩ := lex
  simp [parser.parse,get,raw.Tree.new,alloc.vec.Vec.is_empty,empty] at read
  subst d
  simp [Bundles.balance,Bundles.owned]

theorem pairs (empty : graph.Graph.empty = .ok g)
    (len : h.bodies.val.length = d.tree.bodies.val.length)
    (bs : Bodies (baseOf 0#usize g) g.next_identity.val d.tree h) :
    h.bodies.val.flatMap pair = (Bundles.owned d.tree).map (1 + ·) := by
  have off := ParserRoom.offsets empty
  unfold Bundles.owned
  rw [List.map_flatMap,List.flatMap_def,List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp [len]
  intro j hj _
  have low : j < d.tree.bodies.val.length := by simpa [len] using hj
  obtain ⟨a,atA,⟨_,opens,out⟩,_⟩ := bs j _ (List.getElem?_eq_getElem low)
  change h.bodies.val[g.bodies.val.length + j]? = some a at atA
  rw [off.bodies,Nat.zero_add] at atA
  change a.opens.val = g.rows.val.length + _ at opens
  change a.output.val = g.rows.val.length + _ at out
  rw [List.getElem_map,(List.getElem?_eq_some_iff.mp atA).choose_spec,List.getElem_map]
  simp [pair,Bundles.pair,opens,out,off.rows]

theorem physical (read : parser.parse t cap profile = .ok d)
    (empty : graph.Graph.empty = .ok g)
    (sizes : Sizes g h d.tree) (exactRows : h.bodies.val.flatMap pair =
      (Bundles.owned d.tree).map (1 + ·)) (i : Nat) (pos : 0 < i) : 0 ≤ rows h i := by
  cases i with
  | zero => omega
  | succ k =>
    have eq : k + 1 = 1 + k := Nat.add_comm _ _
    unfold rows
    rw [sizes.rows,(ParserRoom.offsets empty).rows,exactRows,eq,
      List.count_map_of_injective _ (fun j => 1 + j)
        (fun _ _ h => Nat.add_left_cancel h) k]
    simpa [stock,Bundles.balance] using raw_space read k

theorem lowered (stage : Initial t d ops g h p v) (read : parser.parse t cap profile = .ok d) :
    Safe h := by
  obtain ⟨_,_,again,first,budget,_⟩ := ParserRoom.Meter.parser_storage t cap profile
  cases Result.ok_injective (again.symm.trans read)
  cases Result.ok_injective (first.symm.trans stage.first)
  obtain ⟨_,start,index,_,_,noMembers,_⟩ := Lowering.start
  cases Result.ok_injective (start.symm.trans stage.first)
  obtain ⟨a,prior,_,_,_,_,len,_,same,bs,unused,_,sizes,run⟩ :=
    initial_keep index budget.tables budget.slots
  have off := ParserRoom.offsets stage.first
  rw [off.bodies,Nat.zero_add] at len
  have done := stage.appended
  rw [run] at done
  obtain ⟨_,call,done⟩ := returned done
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Result.ok_injective done)
  have tail : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have step := Step.owners tail (by simp [enumerated]) call off.bodies
  have blank : Blank a := by
    obtain ⟨xs,atZero,eq⟩ := (Reserved.empty stage.first).rows
    have readZero : a.rows.val[0]? = some xs := prior.rows _ _ atZero
    simp [Blank,readZero,eq]
  have noArms : a.bodies.val.flatMap Ownership.RowStorage.branches = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hit
    obtain ⟨b,mem,arm⟩ := List.mem_flatMap.mp hit
    obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
    have low := (List.getElem?_eq_some_iff.mp get).choose
    rw [len] at low
    obtain ⟨_,atSlot,_,_,arms,_⟩ := unused _ _ (List.getElem?_eq_getElem low)
    rw [off.bodies,Nat.zero_add] at atSlot
    cases Option.some.inj (atSlot.symm.trans get)
    simp [Ownership.RowStorage.branches,arms] at arm
  refine ⟨step.blank blank,?_,?_,?_⟩
  · intro i pos
    have := physical read stage.first sizes (pairs stage.first len bs) i pos
    have more := step.bundles i pos
    unfold free at more
    omega
  · intro i _
    have left := step.targets i
    have := Bundles.consumed read i
    simp only [members,destinations,same,noMembers,len,List.map_nil,List.count_nil,
      stock,cost] at left
    unfold members stock destinations
    split_ifs at * <;> omega
  intro i
  have left := step.branches i
  have := Bundles.consumed read i
  simp only [arms,noArms,len,List.count_nil,stock,cost] at left
  unfold arms stock
  split_ifs at * <;> omega

end RustM4.Configured.Absent.Bill
