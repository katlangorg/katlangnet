import Proofs.M4.DiscoverStep

/-! Termination of the extracted discovery loop for a finite
occurrence forest. The bound is independent of the initial nesting
level, directive spelling and selection mode. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel modules.discover Ownership Configured.Absent

variable {g : graph.Graph} {s : Scan} {xs : List Job} {k slots : Nat}

private theorem loop (links : Edges g) (safe : Readable g)
    (todo : Compact g xs k slots) (h : Holds s.work xs)
    (room : s.sites.val.length + slots ≤ Usize.max) :
    ∃ v, sites_loop g s = .ok v ∧ v.val.length ≤ s.sites.val.length + slots := by
  induction k using Nat.strongRecOn generalizing s xs slots with
  | ind k ih =>
    cases xs with
    | nil =>
      rw [sites_loop,h.empty,bind_ok]
      exact ⟨_,rfl,by simp⟩
    | cons j xs =>
      obtain ⟨t,q,pop,rfl,after⟩ := h.take
      obtain ⟨u,ys,m,_,run,ok,pending,less,_,bound⟩ :=
        consume (s := {s with work := q}) links safe todo after room
      obtain ⟨v,done,len⟩ := ih m less pending ok (bound.trans room)
      rw [sites_loop,pop,bind_ok]
      refine ⟨v,?_,len.trans bound⟩
      change Aeneas.Std.bind (Scan.step {s with work := q} g t) (sites_loop g) = .ok v
      rw [run,bind_ok,done]

theorem bounded (links : Edges g) (safe : Readable g)
    (key : graph.Name) (start : Start) (root : Compact g [.body start.body] k slots)
    (fits : slots ≤ Usize.max) :
    ∃ v, sites g key start = .ok v ∧ v.val.length ≤ slots := by
  obtain ⟨p,new,stack⟩ := Stack.fresh Task
  let c : Context := ⟨start.selected,none,none,start.level⟩
  have space := root.length
  obtain ⟨q,put,work⟩ := stack.push (.Body start.body c)
    (by simp only [List.length_cons,List.length_nil] at space ⊢; omega)
  let initial : Scan := ⟨q,key,alloc.vec.Vec.new _⟩
  have ready : Holds initial.work [.body start.body] := ⟨_,work,rfl⟩
  obtain ⟨v,done,len⟩ := loop (s := initial) links safe root ready (by simpa [initial] using fits)
  refine ⟨v,?_,by simpa [initial] using len⟩
  unfold c at put
  simp only [sites,new,bind_ok,put]
  exact done

theorem discover (links : Edges g) (safe : Readable g)
    (key : graph.Name) (start : Start) (root : Forest g [.body start.body] k)
    (fits : k ≤ Usize.max) :
    ∃ v, sites g key start = .ok v ∧ v.val.length ≤ k := by
  obtain ⟨_,shape,small⟩ := root.compact
  obtain ⟨v,run,len⟩ := bounded links safe key start shape (small.trans fits)
  exact ⟨v,run,len.trans small⟩

end RustM4.SourceImage.Discovery
