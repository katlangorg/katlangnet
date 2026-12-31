import Proofs.M4.SourceChoosingWalk

/-! The reads of one body. Its rows are walked, and every use of a known
signature becomes a read of its equation. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g : graph.Graph} {r : signature.roles.References} {R : graph.Node → Prop}
  {c : signature.Selection} {y : signature.System}

/-- The reads of all equations. -/
def reads (y : signature.System) : Nat := (y.equations.val.map fun e => e.reads.val.length).sum

/-- Replacing one item changes a sum by the difference. -/
theorem replaced {α : Type} (f : α → Nat) {x d : α} : ∀ (xs : List α) (k : Nat), xs[k]? = some x →
    ((xs.set k d).map f).sum + f x = (xs.map f).sum + f d
  | [], k, h => by simp at h
  | a::xs, .zero, h => by simp at h; subst h; simp; omega
  | a::xs, .succ k, h => by
    have := replaced (d := d) f xs k (by simpa using h)
    change f a + ((xs.set k d).map f).sum + f x = f a + (xs.map f).sum + f d
    omega

/-- One equation may be replaced by any equation that fits. -/
theorem edit_fit (h : Fit g y) {k : signature.Key} (low : k.val < y.equations.val.length) :
    signature.System.edit y k ⦃ e back => y.equations.val[k.val]? = some e ∧
      ∀ d, d.owner = e.owner → d.own = e.own → (∀ r ∈ d.reads.val, r.reference.val < g.nodes.val.length ∧
          r.identity.val < g.bodies.val.length ∧ Aimed g y.equations.val.length r.target) →
        Fit g (back d) ∧ (back d).equations.val = y.equations.val.set k.val d ∧
          back d = {y with equations := (back d).equations} ∧
          reads (back d) + e.reads.val.length = reads y + d.reads.val.length ⦄ := by
  obtain ⟨x,read⟩ : ∃ x, y.equations.val[k.val]? = some x := ⟨_,List.getElem?_eq_getElem low⟩
  have mem := List.mem_of_getElem? read
  have write : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice signature.Equation)
      y.equations.slice k = .ok (y.equations.val[k.val]?,y.equations.slice.set_opt k) := RustM3.update _ _
  refine returns (x := (x,fun v => {y with equations := RustM3.write y.equations k v}))
    (by simp [signature.System.edit,lift,alloc.vec.Vec.deref_mut,write,read]; rfl)
    ⟨read,fun d owner own fits => ⟨?_,by simp [RustM3.write_val],rfl,?_⟩⟩
  · refine ⟨h.uses,h.signatures,h.rows,?_,h.callees,?_,?_⟩
    · intro x hx
      simpa [RustM3.write_val] using h.known x hx
    · intro e he
      rcases List.mem_or_eq_of_mem_set (by simpa [RustM3.write_val] using he) with old | rfl
      · exact h.owners e old
      · rw [owner,own]; exact h.owners x mem
    · intro e he
      rcases List.mem_or_eq_of_mem_set (by simpa [RustM3.write_val] using he) with old | rfl
      · simpa [RustM3.write_val] using h.reads e old
      · simpa [RustM3.write_val] using fits
  · have := replaced (fun e => e.reads.val.length) y.equations.val k.val read (d := d)
    simpa [reads,RustM3.write_val] using this

/-- Only the reads of the equations differ. -/
def Alike (y z : signature.System) : Prop := z = {y with equations := z.equations} ∧
  z.equations.val.map (fun e => (e.owner,e.own,e.link)) = y.equations.val.map fun e => (e.owner,e.own,e.link)

theorem Alike.refl (y : signature.System) : Alike y y := ⟨rfl,rfl⟩

theorem Alike.trans {a b c : signature.System} (x : Alike a b) (y : Alike b c) : Alike a c :=
  ⟨by rw [y.1,x.1],y.2.trans x.2⟩

theorem Alike.length {y z : signature.System} (h : Alike y z) : z.equations.val.length = y.equations.val.length := by
  simpa using congrArg List.length h.2

theorem looked {α : Type} {x : scope.Index α} (h : Aligned x) (i j : Usize) :
    scope.Index.get x i j ⦃ _o => True ⦄ := by
  obtain ⟨o,run,_⟩ := indexed h i j
  exact returns run trivial

theorem noted {α : Type} {x : scope.Index α} (h : Aligned x) (i j : Usize) (v : α)
    (room : x.entries.val.length < Usize.max) :
    scope.Index.insert x i j v ⦃ _new u => Aligned u ∧ u.entries.val.length ≤ x.entries.val.length + 1 ⦄ := by
  obtain ⟨fresh,u,run,ok,_,change⟩ := Ownership.insert h i j v room
  refine returns run ⟨ok,?_⟩
  cases fresh
  · have same : u = x := change
    rw [same]; omega
  · have grown := change.1
    rw [grown]; simp

/-- One more read of an equation. -/
theorem adds (h : Fit g y) {k : signature.Key} (low : k.val < y.equations.val.length) (d : signature.Read)
    (ok : d.reference.val < g.nodes.val.length ∧ d.identity.val < g.bodies.val.length ∧
      Aimed g y.equations.val.length d.target) (room : reads y < Usize.max) (u : scope.Index Unit) :
    (do
      let (e,back) ← signature.System.edit y k
      let v ← alloc.vec.Vec.push e.reads d
      Result.ok (back {e with reads := v},u)) ⦃ z w => w = u ∧ Fit g z ∧ Alike y z ∧ reads z = reads y + 1 ⦄ := by
  step with edit_fit h low as ⟨e,back,read,good⟩
  have part : e.reads.val.length ≤ reads y := by
    have := List.single_le_sum (l := y.equations.val.map fun e => e.reads.val.length) (by simp) e.reads.val.length
      (List.mem_map_of_mem (List.mem_of_getElem? read))
    exact this
  obtain ⟨v,push,grown⟩ := RustM2.push e.reads d (by omega)
  rw [push,bind_ok]
  obtain ⟨fits,list,near,sum⟩ := good {e with reads := v} rfl rfl (by
    intro r mem
    simp only [grown,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact h.reads e (List.mem_of_getElem? read) r old
    · exact ok)
  refine returns rfl ⟨rfl,fits,⟨near,?_⟩,?_⟩
  · rw [list,List.map_set]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_set]
    split
    · rename_i eq
      subst eq
      obtain ⟨_,at_k⟩ := List.getElem?_eq_some_iff.mp read
      simp [low,at_k]
    · rfl
  · simp only [grown,List.length_append,List.length_singleton] at sum
    omega

/-- A use of a known signature becomes a read of the equation. -/
theorem record_use (h : Fit g y) {k : signature.Key} (low : k.val < y.equations.val.length) {n : graph.Node}
    (here : n.val < g.nodes.val.length) {u : scope.Index Unit} (table : Aligned u)
    (room : u.entries.val.length < Usize.max) (space : reads y < Usize.max) :
    signature.equations.System.record y k n u ⦃ z w => Fit g z ∧ Alike y z ∧ Aligned w ∧
      w.entries.val.length ≤ u.entries.val.length + 1 ∧ reads z ≤ reads y + 1 ⦄ := by
  have stays : Fit g y ∧ Alike y y ∧ Aligned u ∧ u.entries.val.length ≤ u.entries.val.length + 1 ∧
      reads y ≤ reads y + 1 := ⟨h,.refl y,table,by omega,by omega⟩
  unfold signature.equations.System.record
  step with usage_fit h here as ⟨x,callee⟩
  split
  · exact returns rfl stays
  rename_i i eq
  have stored := callee i eq
  step with signature_fit h stored as ⟨s,known⟩
  split
  · rename_i target
    have aimed := known target rfl
    split
    · exact returns rfl stays
    · step with looked table as ⟨o⟩
      split
      · step with noted table i 0#usize () room as ⟨new,w,table',size⟩
        split
        · refine WP.spec_mono (adds h low ⟨n,i,target,none⟩ ⟨here,stored,aimed⟩ space w) ?_
          rintro ⟨z,v⟩ ⟨rfl,fits,near,sum⟩
          exact ⟨fits,near,table',size,by omega⟩
        · exact returns rfl ⟨h,.refl y,table',size,by omega⟩
      · exact returns rfl stays
    · rename_i q _
      simp only [lift,bind_ok]
      step with looked table as ⟨o⟩
      split
      · step with noted table i (core.num.Usize.saturating_add q 1#usize) () room as ⟨new,w,table',size⟩
        split
        · refine WP.spec_mono (adds h low ⟨n,i,target,some q⟩ ⟨here,stored,aimed⟩ space w) ?_
          rintro ⟨z,v⟩ ⟨rfl,fits,near,sum⟩
          exact ⟨fits,near,table',size,by omega⟩
        · exact returns rfl ⟨h,.refl y,table',size,by omega⟩
      · exact returns rfl stays
  · exact returns rfl stays
  · exact returns rfl stays

end RustM4.Configured.SourceChoosing
