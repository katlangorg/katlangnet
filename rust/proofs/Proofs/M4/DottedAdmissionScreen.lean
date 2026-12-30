import Proofs.M4.DottedAdmissionHeads

/-! The free-name screen also works in the converse direction for
these requests. No lookup can find a stored X name. -/

namespace RustM4.HostRules.DottedAdmission

open Aeneas.Std katlang_kernel Host.Input
open Host.Input.Dotted (Write matchesWrite row scopeOf heads entry)

open Structural ParentGraph RustM2 Ownership Regions

variable {g : graph.Graph} {a : Aliases} {s : host.Submission} {z : Size} {block : Bool}

private theorem preserve_miss (ok : Aligned a)
    {it : Iter graph.Property} {ys : List graph.Property} (tail : Rest it ys)
    (bound : a.entries.val.length + ys.length ≤ Usize.max) :
    ∃ u, admission.regions.submitted_names_loop it a = .ok u ∧ Aligned u ∧
      ∀ k, ¬Entry a k 0#usize () → (∀ v ∈ ys, v.name ≠ k) → ¬Entry u k 0#usize () := by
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
    intro k blank miss
    exact seen k (fun hit => (added k).mp hit |>.elim blank
      (fun eq => miss v List.mem_cons_self eq.symm)) (fun v mem => miss v (List.mem_cons_of_mem _ mem))

private theorem all_missing (valid : Aligned a)
    {it : Iter graph.Name} {ns : List graph.Name} (tail : Rest it ns)
    (miss : ∀ n ∈ ns, ¬Entry a n 0#usize ()) :
    admission.regions.absent_loop0_loop0 it a true = .ok true := by
  induction ns generalizing it with
  | nil =>
    rw [admission.regions.absent_loop0_loop0,exhausted tail,bind_ok]
    rfl
  | cons n ns ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨o,read,same⟩ := indexed valid n 0#usize
    have empty : o = none := by
      cases o with
      | none => rfl
      | some x => exact (miss n List.mem_cons_self ((same x).mp rfl)).elim
    subst o
    rw [admission.regions.absent_loop0_loop0,get,bind_ok]
    simp [read,core.option.Option.is_none,ih rest (fun k mem => miss k (List.mem_cons_of_mem _ mem))]

private theorem prefix_flags {it : Iter (Vec graph.Name)}
    {ys : List (Vec graph.Name)} (tail : Rest it ys) {acc : Vec Bool} {v}
    (run : admission.regions.absent_loop0 it a acc = .ok v) : ∃ bs, v.val = acc.val ++ bs := by
  induction ys generalizing acc it with
  | nil =>
    rw [admission.regions.absent_loop0,exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨[],by simp⟩
  | cons m ms ih =>
    obtain ⟨l,next,rest⟩ := RustM2.more tail
    rw [admission.regions.absent_loop0,next,bind_ok] at run
    simp only [uncurry_apply_pair,core.slice.Slice.iter,bind_ok] at run
    obtain ⟨b,_,run⟩ := returned run
    obtain ⟨u,added,run⟩ := returned run
    obtain ⟨ts,endAt⟩ := ih rest run
    exact ⟨b::ts,by simp [endAt,Host.pushedAny added]⟩

private theorem at_index (valid : Aligned a) {it : Iter (Vec graph.Name)}
    {ys : List (Vec graph.Name)} (tail : Rest it ys) {acc : Vec Bool} {v}
    (run : admission.regions.absent_loop0 it a acc = .ok v)
    {j : Nat} {ns} (get : ys[j]? = some ns) (miss : ∀ n ∈ ns.val, ¬Entry a n 0#usize ()) :
    v.val[acc.val.length + j]? = some true := by
  induction ys generalizing j it acc with
  | nil => simp at get
  | cons x ys ih =>
    obtain ⟨k,read,rest⟩ := RustM2.more tail
    rw [admission.regions.absent_loop0,read,bind_ok] at run
    simp only [uncurry_apply_pair,core.slice.Slice.iter,bind_ok] at run
    obtain ⟨bit,flag,run⟩ := returned run
    obtain ⟨acc',push,run⟩ := returned run
    have eq := Host.pushedAny push
    cases j with
    | succ j =>
      have hit := ih rest run (j := j) get
      simpa only [eq,List.length_append,List.length_singleton,Nat.add_assoc,Nat.add_comm 1] using hit
    | zero =>
      have hx : x = ns := Option.some.inj get
      subst ns
      have yes := all_missing valid (rest_start (alloc.vec.Vec.deref x)) (by simpa using miss)
      rw [Result.ok_injective (flag.symm.trans yes)] at eq
      obtain ⟨bs,endAt⟩ := prefix_flags rest run
      rw [endAt,eq,List.append_assoc,List.getElem?_append_right (by omega),Nat.add_zero,Nat.sub_self]
      rfl

def Screen (g : graph.Graph) (r : Store) : Prop :=
  1 < r.lists.val.length → ∀ k ns, Row r k ns →
    (∀ n ∈ ns, ∀ p ∈ g.members.val, p.name ≠ n) → r.absent.val[k.val]? = some true

private theorem screened {r : Store} {bs}
    (run : admission.regions.absent g (alloc.vec.Vec.deref r.lists) = .ok bs) :
    Screen g {r with absent := bs} := by
  obtain ⟨t,make,ok,len,absent⟩ := Ownership.empty Unit
  have rest : Rest ⟨alloc.vec.Vec.deref g.members,0⟩ g.members.val := by simp [Rest]
  obtain ⟨a,loop,final,miss⟩ := preserve_miss ok rest (by simp [len])
  have go : admission.regions.submitted_names g = .ok a := by
    simpa [admission.regions.submitted_names,make,core.slice.Slice.iter] using loop
  simp only [admission.regions.absent,go,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok] at run
  rintro _ k ns ⟨v,get,rfl⟩ avoid
  have hit := at_index final (rest_start (alloc.vec.Vec.deref r.lists)) run
    (j := k.val) (ns := v) (by simpa using get)
    (fun n mem => miss n (fun read => by cases (absent n 0#usize ()).mpr read) (avoid n mem))
  simpa using hit

theorem screen_of_run {r : Store} {st m t}
    (run : admission.regions.Regions.new g st m = .ok (r,t)) : Screen g r := by
  rw [admission.regions.Regions.new] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨w,u⟩,_,run⟩ := returned run
  obtain ⟨b,bit,run⟩ := returned run
  cases b with
  | false =>
    cases Result.ok_injective run
    simp [admission.regions.Regions.has_dependencies,UScalar.lt_equiv] at bit
    intro large
    omega
  | true =>
    obtain ⟨bs,call,run⟩ := returned run
    cases Result.ok_injective run
    exact screened call

theorem independent (h : familyChart z block s) {d root r xs}
    (ok : Storage s.arena d root r xs) (screen : Screen s.arena r)
    {p} (mem : p ∈ xs) :
    admission.regions.Regions.independent r p = .ok true ∨
      ∃ vs, admission.regions.Regions.names r p = .ok vs ∧ vs.val = [] := by
  obtain ⟨i,ns,read,src⟩ := ok.source _ mem
  by_cases many : 1 < r.lists.val.length
  · have bit := screen many i ns read.2 (fun n hit => unbound h (src _ hit))
    exact .inl (by simp [admission.regions.Regions.independent,read.place ok.ok,fetch,bit])
  have zero : i = 0#usize := by
    obtain ⟨v,get,_⟩ := read.2
    have := (List.getElem?_eq_some_iff.mp get).choose
    apply UScalar.eq_of_val_eq
    change i.val = 0
    omega
  subst i
  obtain ⟨vs,pick,eq⟩ := read.names ok.ok
  exact .inr ⟨vs,pick,eq.trans (read.2.same ok.zero)⟩

end RustM4.HostRules.DottedAdmission
