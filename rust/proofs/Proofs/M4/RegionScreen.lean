import Proofs.M4.RegionWrite

/-! No lexical path can supply a name absent from the whole member
arena. The screen only saves searches. Every raw name, place, and
edge used in the proof of the free-name relation survives unchanged. -/

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open scoped Classical

variable {g : graph.Graph} {d : Network} {root : Part} {r : Store}
    {xs : List Part} {m : Meter} {a : Aliases}

private def SubmittedNames (g : graph.Graph) (a : Aliases) : Prop :=
  Aligned a ∧ ∀ n, Entry a n 0#usize () ↔ ∃ p ∈ g.members.val, p.name = n

private theorem all_members (ok : Aligned a)
    {it : Iter graph.Property} {ys : List graph.Property} (tail : Rest it ys)
    (bound : a.entries.val.length + ys.length ≤ Usize.max) :
    ∃ u, admission.regions.submitted_names_loop it a = .ok u ∧ Aligned u ∧
      ∀ k, Entry u k 0#usize () ↔ Entry a k 0#usize () ∨ ∃ v ∈ ys, v.name = k := by
  induction ys generalizing it a with
  | nil =>
    refine ⟨a,?_,ok,by simp⟩
    rw [admission.regions.submitted_names_loop,exhausted tail,bind_ok]
    rfl
  | cons v ys ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    simp only [List.length_cons] at bound
    obtain ⟨b,c,ins,good,len,added⟩ := put_name ok v.name (by omega)
    obtain ⟨u,run,final,seen⟩ := ih good rest (by omega)
    refine ⟨u,?_,final,?_⟩
    · rw [admission.regions.submitted_names_loop,get,bind_ok]
      simp [ins,run]
    intro k
    simp [seen,added,show v.name = k ↔ k = v.name from eq_comm,or_assoc]

private theorem table_of (g : graph.Graph) :
    ∃ a, admission.regions.submitted_names g = .ok a ∧ SubmittedNames g a := by
  obtain ⟨t,make,ok,len,absent⟩ := empty Unit
  have rest : Rest ⟨alloc.vec.Vec.deref g.members,0⟩ g.members.val := by simp [Rest]
  obtain ⟨a,run,final,each⟩ := all_members ok rest (by simp [len])
  refine ⟨a,?_,final,?_⟩
  · simpa [admission.regions.submitted_names,make,core.slice.Slice.iter] using run
  intro n
  have no : ¬Entry t n 0#usize () := fun hit => by cases (absent n 0#usize ()).mpr hit
  simp [each,no]

private theorem impossible {n : graph.Name} (no : ¬∃ p ∈ g.members.val, p.name = n)
    (i : graph.Instance) : declared g i n = none := by
  cases hit : declared g i n with
  | none => rfl
  | some j =>
    simp only [declared] at hit
    cases get : body g i with
    | none => simp [get] at hit
    | some b =>
      rw [get,Option.bind_some] at hit
      split at hit
      · cases hit
      obtain ⟨v,mem,selected⟩ := List.exists_of_findSome?_eq_some hit
      obtain ⟨m,_,read⟩ := List.mem_filterMap.mp mem
      split at selected
      · exact (no ⟨v,List.mem_of_getElem? read,by assumption⟩).elim
      · cases selected

private def Missing (g : graph.Graph) (ns : List graph.Name) : Prop :=
  ∀ n ∈ ns, ¬∃ p ∈ g.members.val, p.name = n

private theorem scan_names (valid : SubmittedNames g a)
    {it : Iter graph.Name} {ns : List graph.Name} (tail : Rest it ns) (b : Bool) :
    ∃ flag, admission.regions.absent_loop0_loop0 it a b = .ok flag ∧
      (flag = true ↔ b = true ∧ Missing g ns) := by
  induction ns generalizing it b with
  | nil =>
    refine ⟨b,?_,by simp [Missing]⟩
    rw [admission.regions.absent_loop0_loop0,exhausted tail,bind_ok]
    rfl
  | cons n ns ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    rw [admission.regions.absent_loop0_loop0,get,bind_ok]
    simp only [uncurry_apply_pair]
    cases b with
    | false =>
      obtain ⟨flag,run,ok⟩ := ih rest false
      exact ⟨flag,by simpa using run,by simp [ok]⟩
    | true =>
      obtain ⟨o,read,same⟩ := indexed valid.1 n 0#usize
      have empty : o.isNone = true ↔ ¬∃ p ∈ g.members.val, p.name = n := by
        rw [←valid.2 n,←same ()]
        cases o <;> simp
      obtain ⟨flag,run,ok⟩ := ih rest o.isNone
      refine ⟨flag,?_,?_⟩
      · simp [read,core.option.Option.is_none,run]
      simp [ok,empty,Missing]

private noncomputable def flag (g : graph.Graph) (ns : Vec graph.Name) : Bool :=
  decide (Missing g ns.val)

private theorem all_lists (valid : SubmittedNames g a)
    {it : Iter (Vec graph.Name)} {ys : List (Vec graph.Name)} (tail : Rest it ys)
    (acc : Vec Bool) (bound : acc.val.length + ys.length ≤ Usize.max) :
    ∃ v, admission.regions.absent_loop0 it a acc = .ok v ∧
      v.val = acc.val ++ ys.map (flag g) := by
  induction ys generalizing it acc with
  | nil =>
    refine ⟨acc,?_,by simp⟩
    rw [admission.regions.absent_loop0,exhausted tail,bind_ok]
    rfl
  | cons ns ys ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    simp only [List.length_cons] at bound
    obtain ⟨bit,run,correct⟩ := scan_names valid (rest_start (alloc.vec.Vec.deref ns)) true
    have right : bit = flag g ns := by
      apply Bool.eq_iff_iff.mpr
      simpa [flag] using correct
    obtain ⟨u,push,eq⟩ := RustM2.push acc bit (by omega)
    obtain ⟨v,next,final⟩ := ih rest u (by simp [eq]; omega)
    refine ⟨v,?_,by simp [final,eq,right]⟩
    rw [admission.regions.absent_loop0,get,bind_ok]
    simp [core.slice.Slice.iter,run,push,next]

theorem screen_flags (g : graph.Graph) (r : Store) :
    ∃ bs, admission.regions.absent g (alloc.vec.Vec.deref r.lists) = .ok bs ∧
      Absent g {r with absent := bs} := by
  obtain ⟨a,construct,valid⟩ := table_of g
  obtain ⟨bs,run,eq⟩ := all_lists valid (rest_start (alloc.vec.Vec.deref r.lists))
    (alloc.vec.Vec.new Bool) (by simp)
  refine ⟨bs,by simp [admission.regions.absent,construct,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,run],?_⟩
  intro k hit
  simp only [eq,deref_val,show (alloc.vec.Vec.new Bool).val = [] from rfl,
    List.nil_append,List.getElem?_map] at hit
  obtain ⟨ns,get,bit⟩ := Option.map_eq_some_iff.mp hit
  have clear : Missing g ns.val := by simpa [flag] using bit
  exact ⟨ns.val,⟨ns,get,rfl⟩,fun n mem => impossible (clear n mem)⟩

theorem screen (h : Recorded g d root r xs m) :
    ∃ t, (do
      let any ← admission.regions.Regions.has_dependencies r
      if any then
        let bits ← admission.regions.absent g (alloc.vec.Vec.deref r.lists)
        Result.ok ({r with absent := bits},m)
      else Result.ok (r,m)) = .ok (t,m) ∧ Recorded g d root t xs m := by
  cases many : decide (1 < r.lists.val.length) with
  | false =>
    exact ⟨r,by simp [admission.regions.Regions.has_dependencies,UScalar.lt_equiv,many],h⟩
  | true =>
    obtain ⟨bits,run,valid⟩ := screen_flags g r
    refine ⟨{r with absent := bits},?_,?_,h.closed,h.sound,h.covers⟩
    · simp [admission.regions.Regions.has_dependencies,UScalar.lt_equiv,many,run]
    exact ⟨h.storage.ok,h.storage.size,h.storage.width,h.storage.zero,
      valid,h.storage.source,h.storage.absent⟩

end RustM4.HostRules.Regions
