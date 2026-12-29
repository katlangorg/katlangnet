import Proofs.M4.ResourceKeys

/-! Canonical lookup precedes insertion. An existing canonical key
therefore controls the fresh aliases of a later resource, even if the
key was itself introduced as an alias. -/

namespace RustM4.SourceImage.Resources

open Aeneas.Std katlang_kernel

structure Adding (n : graph.Names) (t : Table) (rs : List Resource)
    (r : Resource) (z : Target) : Prop extends Entries n t (rs ++ [r]) where
  prior : ∀ w, Asked rs w → Has n t w
  assigned : ∀ w, Advertises r w → (∀ p ∈ rs, ¬ Advertises p w) →
    Match n (rs ++ [r]) w z

variable {n u : graph.Names} {t : Table} {rs : List Resource}
  {r : Resource} {z : Target} {k : graph.Name} {w : Key}

theorem Complete.choose (state : Complete n t rs)
    (label : Words.Spells n k (.text r.canonical.val)) {id : Usize} (pos : id.val = rs.length) :
    ∃ answer, scope.Index.get t k 0#usize = .ok answer ∧
      Adding n t rs r (match answer with | some known => known | none => ⟨k,id⟩) := by
  obtain ⟨answer,call,exactly⟩ := Ownership.indexed state.table k 0#usize
  refine ⟨answer,call,⟨⟨state.names,state.table,?_⟩,state.covers,?_⟩⟩
  · intro j x hit
    obtain ⟨word,seen,old⟩ := state.sound _ _ hit
    exact ⟨word,seen,old.extend _⟩
  intro word offers early
  cases answer with
  | none =>
    have free : ¬∃ x, Ownership.Entry t k 0#usize x := by
      rintro ⟨x,hit⟩
      cases (exactly x).mpr hit
    have out := absent state.names label free
    exact ⟨r,by simp [pos],label,.here offers early
      (fun p mem seen => out (state.covers _ ⟨p,mem,seen⟩))⟩
  | some known =>
    obtain ⟨prior,get,canon,choice⟩ := state.toEntries.read label ((exactly known).mp rfl)
    exact ⟨prior,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose,get],
      canon,.earlier offers early choice⟩

theorem Adding.later (stage : Adding n t rs r z) (words : Words.Embeds n u)
    (valid : Words.Indexed u) : Adding u t rs r z := by
  refine ⟨stage.toEntries.later words valid,?_,fun _ a b => (stage.assigned _ a b).later words⟩
  intro x mem
  obtain ⟨i,y,get,hit⟩ := stage.prior x mem
  exact ⟨i,y,words _ _ get,hit⟩

theorem Adding.publish (stage : Adding n t rs r z) (label : Words.Spells n k (.text w))
    (offer : Advertises r w) (space : t.entries.val.length < Usize.max) :
    ∃ b v, scope.Index.insert t k 0#usize z = .ok (b,v) ∧ Adding n v rs r z ∧
      v.entries.val.length ≤ t.entries.val.length + 1 ∧ Has n v w ∧
      ∀ x, Has n t x → Has n v x := by
  obtain ⟨b,v,call,index,fresh,how⟩ := Ownership.insert stage.table k 0#usize z space
  cases b with
  | false =>
    change v = t at how
    subst v
    have old : ∃ x, Ownership.Entry t k 0#usize x := by
      by_contra miss
      cases fresh.mpr miss
    obtain ⟨x,seen⟩ := old
    exact ⟨false,t,call,stage,by omega,⟨k,x,label,seen⟩,fun _ h => h⟩
  | true =>
    simp only [↓reduceIte] at how
    obtain ⟨len,law⟩ := how
    have keep : ∀ x, Has n t x → Has n v x := by
      rintro x ⟨i,y,get,hit⟩
      exact ⟨i,y,get,(law _ _ _).mpr (.inl hit)⟩
    refine ⟨true,v,call,⟨⟨stage.names,index,?_⟩,fun _ p => keep _ (stage.prior _ p),
      stage.assigned⟩,by simp [len],⟨k,z,label,(law _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩,keep⟩
    intro i y hit
    rcases (law _ _ _).mp hit with seen | ⟨rfl,_,rfl⟩
    · exact stage.sound _ _ seen
    have free := absent stage.names label (fresh.mp rfl)
    exact ⟨w,label,stage.assigned _ offer
      (fun p mem seen => free (stage.prior _ ⟨p,mem,seen⟩))⟩

end RustM4.SourceImage.Resources
