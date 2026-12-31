import Proofs.M4.ExistingIndex
import Proofs.M4.SearchOffers

/-! Termination of the marker chase during formation. Every recursive
call has just marked a previously unseen summary. When the index has
no spare entry, even a cycle that visits every body can reuse a key. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel Ownership «structure»

def Linked (f : Facts) (k : Link) : Prop :=
  ∀ j, k = .Target j → ∃ t, f.summaries.val[j.val]? = some t ∧
    ∀ b, t.endpoint = .Body b → b.val < f.summaries.val.length

def Markers (g : graph.Graph) (f : Facts) : Prop :=
  ∀ (i : graph.Instance) t, f.summaries.val[i.val]? = some t →
    t.held_marker = true → t.has_input = false → ∀ n, t.row = some n →
      ∃ k, queries.Facts.successor f g i n = .ok k ∧ Linked f k

private structure Marked (f : Facts) (seen : scope.Index Unit) (ks : List Nat) : Prop where
  ok : Aligned seen
  size : seen.entries.val.length = ks.length
  once : ks.Nodup
  bound : ∀ j ∈ ks, j < f.summaries.val.length
  used : ∀ i : graph.Instance, Entry seen i 0#usize () ↔ i.val ∈ ks

variable {g : graph.Graph} {f : Facts} {ks : List Nat} {seen : scope.Index Unit}
  {i : graph.Instance}

private theorem remember (ok : Marked f seen ks) (here : i.val < f.summaries.val.length)
    (fresh : i.val ∉ ks) :
    ∃ v, scope.Index.insert seen i 0#usize () = .ok (true,v) ∧ Marked f v (i.val::ks) := by
  have once := List.nodup_cons.mpr ⟨fresh,ok.once⟩
  have bound : ∀ j ∈ i.val::ks, j < f.summaries.val.length := by
    intro j h
    rcases List.mem_cons.mp h with rfl | old
    · exact here
    exact ok.bound j old
  have sub : (i.val::ks).Subperm (List.range f.summaries.val.length) :=
    once.subperm fun j h => List.mem_range.mpr (bound j h)
  have length := sub.length_le.trans List.length_range.le
  have room : seen.entries.val.length < Usize.max := by
    rw [ok.size]
    exact length.trans f.summaries.property
  obtain ⟨b,v,call,index,new,write⟩ := Ownership.insert ok.ok i 0#usize () room
  cases new.mpr (by rintro ⟨_,h⟩; exact fresh ((ok.used i).mp h))
  obtain ⟨add,entries⟩ := write
  refine ⟨v,call,index,by simp [add,ok.size],once,bound,?_⟩
  intro j
  rw [entries,ok.used,List.mem_cons]
  simp [or_comm,RustM2.eqval]

private theorem chase {ks : List Nat} {seen : scope.Index Unit}
    {i : graph.Instance} (safe : Markers g f) (first next : Link) (link : Linked f next)
    (here : i.val < f.summaries.val.length) (ok : Marked f seen ks) :
    ∃ k ep, queries.Facts.recovered_marker_loop f g first i next seen = .ok (k,ep) := by
  rw [queries.Facts.recovered_marker_loop]
  by_cases old : i.val ∈ ks
  · rw [reuse ok.ok () ⟨(),(ok.used i).mpr old⟩,bind_ok]
    exact ⟨_,_,rfl⟩
  obtain ⟨v,call,step⟩ := remember ok here old
  rw [call,bind_ok]
  simp only [uncurry_apply_pair,ite_true]
  cases next with
  | Target j =>
    obtain ⟨t,read,valid⟩ := link j rfl
    simp only [Lookup.summary read,bind_ok]
    cases way : t.endpoint <;> try exact ⟨_,_,rfl⟩
    case Body b =>
      have low := valid b way
      have stored := List.getElem?_eq_getElem low
      generalize val : f.summaries.val[b.val]'low = u at stored
      simp only [Lookup.summary stored,bind_ok]
      cases held : u.held_marker
      · exact ⟨_,_,rfl⟩
      cases input : u.has_input
      · cases row : u.row with
        | none => exact ⟨_,_,rfl⟩
        | some n =>
          obtain ⟨k,run,nextOk⟩ := safe b u stored held input n row
          simp only [Bool.false_eq_true,↓reduceIte,run,bind_ok]
          exact chase safe first k nextOk low step
      exact ⟨_,_,rfl⟩
  | _ => exact ⟨_,_,rfl⟩
termination_by f.summaries.val.length - ks.length
decreasing_by
  have less := step.once.subperm fun j h => List.mem_range.mpr (step.bound j h)
  have long := less.length_le
  simp at long
  simp
  omega

theorem marker_read (safe : Markers g f) {t : Summary} {n}
    (read : f.summaries.val[i.val]? = some t) (held : t.held_marker = true)
    (empty : t.has_input = false) (row : t.row = some n) :
    ∃ k ep, queries.Facts.recovered_marker f g i n = .ok (k,ep) := by
  obtain ⟨k,call,link⟩ := safe i t read held empty n row
  obtain ⟨seen,new,index,nil,absent⟩ := Ownership.empty Unit
  have ok : Marked f seen [] := by
    refine ⟨index,by simp [nil],.nil,by simp,?_⟩
    intro j
    rw [←absent j 0#usize ()]
    simp
  rw [queries.Facts.recovered_marker,call,bind_ok,new,bind_ok]
  exact chase safe k k link (List.getElem?_eq_some_iff.mp read).choose ok

end RustM4.Configured.Schedule
