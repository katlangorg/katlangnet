import Proofs.M4.Record
import Relations.M4.HostRules

/-! The member table holds the first declaration of every name in every
recorded level, also in a level that repeats a name. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural Ownership

/-- The first listed member with this name. -/
def leading (g : graph.Graph) (ms : List graph.Member) (n : graph.Name) : Option graph.Member :=
  ms.find? fun m => (g.members.val[m.val]?).any fun p => decide (p.name = n)

variable {g : graph.Graph} {ms : List graph.Member} {i : graph.Instance}
  {o : admission.order.Order}

theorem table_loop (known : ∀ m ∈ ms, ∃ p, g.members.val[m.val]? = some p)
    {it : Iter graph.Member} (tail : Rest it ms) (ok : Aligned o.members)
    (room : o.members.entries.val.length + ms.length ≤ Usize.max) :
    ∃ r, admission.order.Order.record_loop it o g i = .ok r ∧
      ∀ j n m, Entry r.members j n m ↔ Entry o.members j n m ∨
        (j = i ∧ (∀ x, ¬Entry o.members i n x) ∧ leading g ms n = some m) := by
  induction ms generalizing it o with
  | nil =>
    exact ⟨o,by rw [admission.order.Order.record_loop,exhausted tail,bind_ok];rfl,by simp [leading]⟩
  | cons m ms ih =>
    obtain ⟨u,get,rest⟩ := RustM2.more tail
    obtain ⟨p,stored⟩ := known m List.mem_cons_self
    simp only [List.length_cons] at room
    obtain ⟨fresh,t,put,valid,isNew,change⟩ := Ownership.insert ok i p.name m (by omega)
    have prop := (Admit.property_iff _ _ _).mpr stored
    have size : t.entries.val.length + ms.length ≤ Usize.max := by
      cases fresh with
      | false =>
        have same : t = o.members := change
        rw [same]
        omega
      | true =>
        simp only [↓reduceIte] at change
        rw [change.1,List.length_append,List.length_singleton]
        omega
    have step : ∃ dup, admission.order.Order.record_loop it o g i =
        admission.order.Order.record_loop u {o with members := t, duplicate := dup} g i := by
      rw [admission.order.Order.record_loop,get,bind_ok]
      cases fresh with
      | true => exact ⟨o.duplicate,by simp [prop,put]⟩
      | false =>
        cases dup : o.duplicate with
        | none => exact ⟨some m,by simp [prop,put,core.option.Option.is_none]⟩
        | some x => exact ⟨some x,by simp [prop,put,core.option.Option.is_none]⟩
    obtain ⟨dup,step⟩ := step
    obtain ⟨r,run,exact'⟩ := ih (fun x h => known x (List.mem_cons_of_mem _ h)) rest
      (o := {o with members := t, duplicate := dup}) valid size
    refine ⟨r,step.trans run,fun j n x => ?_⟩
    have first : leading g (m::ms) n = if p.name = n then some m else leading g ms n := by
      simp only [leading,List.find?_cons,stored,Option.any_some]
      by_cases eq : p.name = n <;> simp [eq]
    rw [exact' j n x,first]
    change (Entry t j n x ∨ (j = i ∧ (∀ y, ¬Entry t i n y) ∧ leading g ms n = some x)) ↔ _
    cases fresh with
    | false =>
      have same : t = o.members := change
      rw [same]
      have old : ∃ y, Entry o.members i p.name y := by simpa using isNew
      by_cases eq : p.name = n
      · rw [eq] at old
        obtain ⟨y,hit⟩ := old
        constructor
        · rintro (h|⟨_,no,_⟩)
          · exact .inl h
          · exact (no y hit).elim
        · rintro (h|⟨_,no,_⟩)
          · exact .inl h
          · exact (no y hit).elim
      · rw [ite_eq_right eq]
    | true =>
      simp only [↓reduceIte] at change
      have absent : ∀ y, ¬Entry o.members i p.name y := by simpa using isNew
      by_cases eq : p.name = n
      · rw [ite_eq_left eq]
        rw [eq] at absent
        have write := change.2
        rw [eq] at write
        constructor
        · rintro (h|⟨_,no,_⟩)
          · rcases (write _ _ _).mp h with h|⟨a,_,b⟩
            · exact .inl h
            · exact .inr ⟨a,absent,by rw [b]⟩
          · exact (no m ((write _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩))).elim
        · rintro (h|⟨a,_,b⟩)
          · exact .inl ((write _ _ _).mpr (.inl h))
          · exact .inl ((write _ _ _).mpr (.inr ⟨a,rfl,(Option.some.inj b).symm⟩))
      · rw [ite_eq_right eq]
        have same (a : Usize) (b : graph.Member) : Entry t a n b ↔ Entry o.members a n b := by
          rw [change.2]
          constructor
          · rintro (h|⟨_,e,_⟩)
            · exact h
            · exact (eq e.symm).elim
          · exact .inl
        simp only [same]

theorem leading_declared {a : graph.Algorithm} (stored : g.bodies.val[i.val]? = some a)
    (live : a.pending = false)
    (known : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p) (n : graph.Name) :
    (leading g a.properties.val n = none ∧ declared g i n = none) ∨
    ∃ m p, leading g a.properties.val n = some m ∧ g.members.val[m.val]? = some p ∧ p.name = n ∧
      declared g i n = some p.body := by
  have goal : declared g i n = (a.properties.val.filterMap fun m => g.members.val[m.val]?).findSome?
      fun p => if p.name = n then some p.body else none := by
    simp [declared,body,stored,live]
  rw [goal]
  clear goal stored live
  generalize a.properties.val = ms at known ⊢
  induction ms with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons m ms ih =>
    obtain ⟨p,hit⟩ := known m List.mem_cons_self
    rw [List.filterMap_cons_some (f := fun m : graph.Member => g.members.val[m.val]?) hit]
    by_cases eq : p.name = n
    · exact .inr ⟨m,p,by simp [leading,hit,eq],hit,eq,by simp [eq]⟩
    · have first : leading g (m::ms) n = leading g ms n := by simp [leading,hit,eq]
      have second : ((p :: ms.filterMap fun m => g.members.val[m.val]?).findSome?
          fun p => if p.name = n then some p.body else none) =
          (ms.filterMap fun m => g.members.val[m.val]?).findSome?
            fun p => if p.name = n then some p.body else none := by simp [eq]
      rw [first,second]
      exact ih fun x h => known x (List.mem_cons_of_mem _ h)

theorem known_members {arcs : List Arc} (props : List.Forall₂ (memberEdge g) ms arcs) :
    ∀ m ∈ ms, ∃ p, g.members.val[m.val]? = some p := by
  induction props with
  | nil => simp
  | cons one _ ih =>
    obtain ⟨p,_,get,_⟩ := one
    intro m mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨p,get⟩
    · exact ih m mem

/-- The table finds the declaration of every name in one body. -/
def Declares (g : graph.Graph) (t : scope.Index graph.Member) (i : graph.Instance) : Prop :=
  ∀ n r, Exact t i n r →
    (r = none ∧ declared g i n = none) ∨
    ∃ m v, r = some m ∧ g.members.val[m.val]? = some v ∧ declared g i n = some v.body

theorem Declares.keep {t u : scope.Index graph.Member} (h : Declares g t i)
    (same : ∀ n m, Entry u i n m ↔ Entry t i n m) : Declares g u i :=
  fun n r ex => h n r fun v => (ex v).trans (same n v)

theorem table_row {a : graph.Algorithm} (stored : g.bodies.val[i.val]? = some a)
    (live : a.pending = false)
    (known : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p) (ok : Aligned o.members)
    (unused : ∀ n m, ¬Entry o.members i n m)
    (room : o.members.entries.val.length + a.properties.val.length ≤ Usize.max)
    {it : Iter graph.Member} (tail : Rest it a.properties.val) :
    ∃ r, admission.order.Order.record_loop it o g i = .ok r ∧ Declares g r.members i ∧
      ∀ j, j ≠ i → ∀ n m, Entry r.members j n m ↔ Entry o.members j n m := by
  obtain ⟨r,run,exact'⟩ := table_loop (i := i) known tail ok room
  refine ⟨r,run,?_,?_⟩
  · intro n out ex
    rcases leading_declared stored live known n with ⟨no,decl⟩|⟨m,p,yes,hit,_,decl⟩
    · refine .inl ⟨?_,decl⟩
      cases out with
      | none => rfl
      | some v =>
        rcases (exact' _ _ _).mp ((ex v).mp rfl) with old|⟨_,_,lead⟩
        · exact (unused _ _ old).elim
        · rw [no] at lead
          cases lead
    · exact .inr ⟨m,p,(ex m).mpr ((exact' _ _ _).mpr (.inr ⟨rfl,unused n,yes⟩)),hit,decl⟩
  · intro j ne n m
    rw [exact']
    constructor
    · rintro (h|⟨eq,_⟩)
      · exact h
      · exact (ne eq).elim
    · exact .inl

end RustM4.HostRules
