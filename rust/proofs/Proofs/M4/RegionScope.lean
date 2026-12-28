import Proofs.M4.RegionReach
import Proofs.M4.RegionExact

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order}
    {l : Option graph.Instance} {u : Group} {n : graph.Name} {m : Meter}
    {r : Store} {xs : List Part} {ns : List graph.Name}

variable {c : Chains} {k : Usize} {path : Path} {i : graph.Instance}

private theorem any_name (aligned : Aligned s.members) (known : Declares g s.members i)
    {it : Iter graph.Name} (rest : Rest it ns) (b : Bool) :
    ∃ a, admission.aliases.declares_loop it s i b = .ok a ∧
      (a = false ↔ b = false ∧ ∀ n ∈ ns, declared g i n = none) := by
  induction ns generalizing it b with
  | nil =>
    refine ⟨b,?_,by simp⟩
    rw [admission.aliases.declares_loop,exhausted rest,bind_ok]
    rfl
  | cons n ns ih =>
    obtain ⟨j,get,tail⟩ := RustM2.more rest
    rw [admission.aliases.declares_loop,get,bind_ok,uncurry_apply_pair]
    cases b with
    | true =>
      obtain ⟨v,run,ok⟩ := ih tail true
      exact ⟨v,run,by simp [ok]⟩
    | false =>
      obtain ⟨o,read,ex⟩ := indexed aligned i n
      conv =>
        enter [1,v,1,1]
        dsimp only
        rw [ite_eq_right Bool.false_ne_true,read,bind_ok]
      rcases known n o ex with ⟨rfl,no⟩|⟨j,a,rfl,_,yes⟩
      · obtain ⟨v,run,ok⟩ := ih tail false
        exact ⟨v,run,by simp [ok,no]⟩
      obtain ⟨v,run,ok⟩ := ih tail true
      exact ⟨v,run,by simp [ok,yes]⟩

/-- Only owners that cannot answer any listed name can be discarded. -/
def Preserves (g : graph.Graph) (names : List graph.Name)
    (slots : List admission.aliases.Level) (path : Path) (v : Usize) : Prop :=
  ∃ q, Coded slots v q ∧ Cut g (fun n => n ∈ names) path q

theorem scan_names (aligned : Aligned s.members)
    (known : ∀ i ∈ path, Declares g s.members i)
    (code : Coded c.slots.val k path) (names : Slice graph.Name) (m : Meter) :
    ∃ v w, admission.aliases.Chains.region_loop c s names m k 0#usize = .ok (w,v) ∧
      Advances m w ∧ Preserves g names.val c.slots.val path v := by
  induction path generalizing k m with
  | nil =>
    cases code
    refine ⟨0#usize,m,?_,.refl _,[],.nil,.empty⟩
    rw [admission.aliases.Chains.region_loop]
    simp
  | cons i path ih =>
    have whole := code
    cases code with
    | @cons _ up _ _ j read num tail =>
      have nz : (k != 0#usize) = true := by
        rw [bne_iff_ne]
        intro zero
        simp [zero] at num
      have low : (core.num.Usize.saturating_sub k 1#usize).val = j := by
        simp [RustM3.sub_val,num]
      obtain ⟨_,w,bill,adv,_,_⟩ := charged m (Slice.len names)
      obtain ⟨b,loop,no⟩ := any_name aligned (known i List.mem_cons_self) (rest_start names) false
      have run : admission.aliases.declares s i names = .ok b := by
        simpa [admission.aliases.declares,core.slice.Slice.iter] using loop
      rw [admission.aliases.Chains.region_loop]
      simp only [nz,↓reduceIte,lift,bind_ok,fetch,deref_val,low,read,bill,uncurry_apply_pair,run]
      cases b with
      | true =>
        refine ⟨k,w,?_,adv,_,whole,?_⟩
        · simp only [↓reduceIte]
          rw [admission.aliases.Chains.region_loop]
          simp
        have hit : ∃ n ∈ names.val, declared g i n ≠ none := by
          by_contra absent
          have miss : ∀ n ∈ names.val, declared g i n = none := by
            intro n mem
            by_contra yes
            exact absent ⟨n,mem,yes⟩
          exact Bool.false_ne_true (no.mpr ⟨rfl,miss⟩).symm
        obtain ⟨n,mem,yes⟩ := hit
        exact .keep mem yes
      | false =>
        obtain ⟨v,z,next,after,q,used,pass⟩ :=
          ih (fun a mem => known _ (List.mem_cons_of_mem _ mem)) tail w
        exact ⟨v,z,next,adv.trans after,q,used,.drop (no.mp rfl).2 pass⟩

theorem region (aligned : Aligned s.members)
    (known : ∀ i ∈ path, Declares g s.members i)
    (code : Coded c.slots.val k path) (names : Slice graph.Name) (m : Meter) :
    ∃ v w, admission.aliases.Chains.region c s names k m = .ok (v,w) ∧
      Advances m w ∧ Preserves g names.val c.slots.val path v := by
  by_cases empty : names.val = []
  · exact ⟨0#usize,m,by simp [admission.aliases.Chains.region,core.slice.Slice.is_empty,
      Slice.length,empty],.refl _,[],.nil,.no_reads _ _ (by simp [empty])⟩
  obtain ⟨v,w,run,adv,ok⟩ := scan_names aligned known code names m
  exact ⟨v,w,by simp [admission.aliases.Chains.region,core.slice.Slice.is_empty,Slice.length,
    empty,run],adv,ok⟩

end RustM4.HostRules.Regions
