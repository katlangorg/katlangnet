import Proofs.M4.Index
import Relations.M4.ExternalHeads

/-! The auxiliary index is built in a single pass over the property
arena. Its size is at most the number of submitted properties. The
lookup includes the properties supplied by host parents. -/

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Ownership

abbrev Aliases := scope.Index Unit

structure Tracks (g : graph.Graph) (a : Aliases) : Prop where
  ok : Aligned a
  exactNames : ∀ n, Entry a n 0#usize () ↔ MayContinue g n
  size : a.entries.val.length ≤ g.members.val.length

variable {g : graph.Graph} {a : Aliases}

theorem is_alias (g : graph.Graph) (i : graph.Instance) :
    admission.regions.is_alias g i = .ok (target g i).isSome := by
  simp only [admission.regions.is_alias,fetch,bind_ok,target,body]
  cases get : g.bodies.val[i.val]? with
  | none => simp [get]
  | some b => cases form : b.kind <;> simp [get,form]

theorem put_name (ok : Aligned a) (n : graph.Name) (room : a.entries.val.length < Usize.max) :
    ∃ b u, scope.Index.insert a n 0#usize () = .ok (b,u) ∧ Aligned u ∧
      u.entries.val.length ≤ a.entries.val.length + 1 ∧
      ∀ k, Entry u k 0#usize () ↔ Entry a k 0#usize () ∨ k = n := by
  obtain ⟨b,u,step,valid,fresh,app⟩ := Ownership.insert ok n 0#usize () room
  cases b with
  | true =>
    simp only [↓reduceIte] at app
    exact ⟨_,u,step,valid,by simp [app.1],fun k => by simp [app.2]⟩
  | false =>
    have prev : Entry a n 0#usize () := by
      by_contra no
      have impossible := fresh.mpr (by rintro ⟨⟨⟩,yes⟩; exact no yes)
      cases impossible
    have same : u = a := app
    subst u
    refine ⟨_,_,step,valid,by omega,?_⟩
    exact fun k => ⟨.inl, fun e => e.elim id fun eq => eq.symm ▸ prev⟩

private theorem scan_names (g : graph.Graph) (ok : Aligned a)
    {it : Iter graph.Property} {xs : List graph.Property} (tail : Rest it xs)
    (bound : a.entries.val.length + xs.length ≤ Usize.max) :
    ∃ u, admission.regions.alias_names_loop it g.levels g.next_identity g.names
      g.nodes g.rows g.links g.patterns g.bodies g.members a = .ok u ∧ Aligned u ∧
      u.entries.val.length ≤ a.entries.val.length + xs.length ∧
      ∀ k, Entry u k 0#usize () ↔ Entry a k 0#usize () ∨
        ∃ v ∈ xs, v.name = k ∧ (target g v.body).isSome := by
  induction xs generalizing it a with
  | nil =>
    refine ⟨a,?_,ok,by simp,by simp⟩
    rw [admission.regions.alias_names_loop,exhausted tail,bind_ok]
    rfl
  | cons v xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    simp only [List.length_cons] at bound
    rw [admission.regions.alias_names_loop,get,bind_ok]
    simp only [uncurry_apply_pair]
    rw [is_alias,bind_ok]
    cases active : (target g v.body).isSome with
    | false =>
      obtain ⟨u,run,final,size,seen⟩ := ih ok rest (by omega)
      refine ⟨u,?_,final,by simp only [List.length_cons];omega,?_⟩
      · simpa using run
      intro k
      simp [seen,active]
    | true =>
      obtain ⟨b,c,ins,good,len,added⟩ := put_name ok v.name (by omega)
      obtain ⟨u,run,final,size,seen⟩ := ih good rest (by omega)
      refine ⟨u,?_,final,by simp only [List.length_cons];omega,?_⟩
      · simpa [ins] using run
      intro k
      simp [seen,added,active,show v.name = k ↔ k = v.name from eq_comm,or_assoc]

theorem alias_names (g : graph.Graph) :
    ∃ a, admission.regions.alias_names g = .ok a ∧ Tracks g a := by
  obtain ⟨t,make,ok,len,absent⟩ := empty Unit
  have rest : Rest ⟨alloc.vec.Vec.deref g.members,0⟩ g.members.val := by simp [Rest]
  obtain ⟨a,run,final,short,each⟩ := scan_names g ok rest (by simp [len])
  refine ⟨a,?_,final,?_,by simpa [len] using short⟩
  · simpa [admission.regions.alias_names,make,core.slice.Slice.iter] using run
  intro n
  have no : ¬Entry t n 0#usize () := fun hit => by cases (absent n 0#usize ()).mpr hit
  simp [each,no,MayContinue]

end RustM4.HostRules.Regions
