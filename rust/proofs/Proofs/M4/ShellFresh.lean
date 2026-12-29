import Proofs.M4.ShellAddresses

/-! A freshly appended body comes after every existing address and
has an empty declaration list, regardless of the bundle it adopts. -/

namespace RustM4.ParserRoom.Shells

open Aeneas.Std katlang_kernel RustM3 parser

variable {a b : raw.Tree} {i : raw.Body}

structure Fresh (a b : raw.Tree) (i : raw.Body) : Prop where
  step : Advance a b
  pos : i.val = a.bodies.val.length
  size : b.bodies.val.length = i.val + 1
  saved : cells b = cells a
  nodes : b.nodes = a.nodes
  groups : b.groups = a.groups
  origin : ∀ u ∈ b.bodies.val, ∀ d ∈ u.declarations.val, ∃ t ∈ a.bodies.val, d ∈ t.declarations.val
  blank : ∀ s, b.bodies.val[i.val]? = some s → held s = []

theorem Fresh.free (f : Fresh a b i) (h : Ready a) : Free b i.val := by
  refine ⟨by rw [f.size];omega,?_⟩
  rw [f.saved,f.pos]
  exact fun mem => Nat.lt_irrefl _ (h.1.inside _ mem).2

private theorem append {s : raw.Scope} (pos : i.val = a.bodies.val.length)
    (added : b.bodies.val = a.bodies.val ++ [s]) (empty : s.declarations.val = [])
    (nodes : b.nodes = a.nodes) (groups : b.groups = a.groups) : Fresh a b i := by
  have quiet : held s = [] := by simp [held,empty]
  have saved : cells b = cells a := by simp [cells,added,quiet]
  have size : b.bodies.val.length = i.val + 1 := by simp [added,pos]
  have free : Carries a b := by
    rintro k ⟨prior,clear⟩
    exact ⟨by rw [size,pos];omega,by rwa [saved]⟩
  refine ⟨⟨?_,free⟩,pos,size,saved,nodes,groups,?_,?_⟩
  · rintro ⟨ok,n⟩
    refine ⟨⟨by rw [saved];exact ok.unique,?_,?_,?_,?_,?_⟩,by rw [size];omega⟩
    · rw [saved,size,pos]
      intro k mem
      obtain ⟨positive,bound⟩ := ok.inside k mem
      exact ⟨positive,by omega⟩
    · rw [saved,added]
      intro k mem
      rw [List.getElem?_append_left (ok.inside k mem).2]
      exact ok.empty k mem
    · rw [added]
      intro u mem x d
      rcases List.mem_append.mp mem with old | last
      · exact free.member (ok.props u old x d)
      cases List.mem_singleton.mp last
      simp [empty] at d
    · rw [nodes]
      exact fun e h => free.form (ok.blocks e h)
    · rw [groups]
      exact fun g h c m => free _ (ok.arms g h c m)
  · rw [added]
    intro u mem x d
    rcases List.mem_append.mp mem with old | last
    · exact ⟨_,old,d⟩
    cases List.mem_singleton.mp last
    simp [empty] at d
  intro u hit
  have eq : s = u := by simpa [added,pos] using hit
  exact eq ▸ quiet

theorem allocate {out block} (call : raw.Tree.body a out block = .ok (i,b)) :
    Fresh a b i := by
  rw [raw.Tree.body] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  rw [raw.Tree.bundle] at make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  obtain ⟨_,push,call⟩ := returned call
  cases Result.ok_injective call
  exact append rfl (Host.pushedAny push) rfl rfl rfl

end RustM4.ParserRoom.Shells
