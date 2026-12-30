import Proofs.M4.RootPromote
import Proofs.M4.FactEdits

/-! Closing a cycle can refuse a target, recover a direct namespace,
or mark a returning member after recording an endless extent.
The backward path updates existing slots in all four cases. -/

namespace RustM4.Lookup.Census

open Aeneas.Std katlang_kernel Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)

variable {base f t : «structure».Facts} {bound : Nat}

private theorem visits (s : scope.Scopes) (repeated : Bool) :
    ∀ path x q marks mode, Kept base x bound →
      Returns (fun p => Kept base p.1 bound) (visit_loop1 path s x q marks mode repeated) := by
  apply visit_loop1.fixpoint_induct s repeated
    (motive := fun loop => ∀ path x q marks mode, Kept base x bound →
      Returns (fun p => Kept base p.1 bound) (loop path x q marks mode))
  · frame_admissible
  · intro loop ih path x q marks mode h p run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some item =>
      obtain ⟨id,member⟩ := item
      obtain ⟨_,_,run⟩ := returned run
      cases repeated with
      | false => exact ih j _ _ _ _ h _ run
      | true =>
        cases mode with
        | Target | Surface | Direct =>
          obtain ⟨⟨_,_⟩,write,run⟩ := returned run
          obtain ⟨_,_,run⟩ := returned run
          exact ih j _ _ _ _ (h.put write _ (by rfl)) _ run
        | Receiver =>
          obtain ⟨⟨_,_⟩,write,run⟩ := returned run
          obtain ⟨y,step,run⟩ := returned run
          have indexed : Kept base y bound := by
            split at step
            · obtain ⟨⟨_,_⟩,flag,step⟩ := returned step
              cases Result.ok_injective step
              exact (h.put write _ (by rfl)).put flag _ (by rfl)
            cases Result.ok_injective step
            exact h.put write _ (by rfl)
          obtain ⟨_,_,run⟩ := returned run
          exact ih j _ _ _ _ indexed _ run
        | DirectReceiver =>
          cases member with
          | false => exact ih j _ _ _ _ h _ run
          | true =>
            obtain ⟨⟨_,_⟩,write,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            exact ih j _ _ _ _ (h.put write _ (by rfl)) _ run

theorem Kept.visit {g s q marks id mode u v} (h : Kept base f bound)
    (run : solve.visit g s f q marks id mode = .ok (t,u,v)) : Kept base t bound := by
  rw [solve.visit] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact visits s _ _ f q _ mode h (t,u,v) run

private theorem colours (g : graph.Graph) (v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6) (mode : solve.Path) :
    ∀ it x q ms, Kept base x bound → Returns (fun p => Kept base p.1 bound)
      (cycles_loop1 it g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 x q mode ms) := by
  apply cycles_loop1.fixpoint_induct g v v1 i i1 v2 v3 v4 i2 i3 i4 i5 v5 v6 mode
    (motive := fun loop => ∀ it x q ms, Kept base x bound →
      Returns (fun p => Kept base p.1 bound) (loop it x q ms))
  · frame_admissible
  · intro loop ih it x q ms h p run
    dsimp only at run
    obtain ⟨⟨o,j⟩,_,run⟩ := returned run
    cases o with
    | none => cases Result.ok_injective run; exact h
    | some id =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨flag,_,run⟩ := returned run
      cases flag with
      | false => exact ih j _ _ _ h _ run
      | true =>
        obtain ⟨⟨_,_⟩,_,run⟩ := returned run
        obtain ⟨⟨_,_,_⟩,step,run⟩ := returned run
        exact ih j _ _ _ (h.visit step) _ run

theorem kept_cycled (g : graph.Graph) (s : scope.Scopes) (x : Facts) (q : Queue) (mode : solve.Path) :
    Kept base x bound → Returns (fun p => Kept base p.1 bound) (cycles g s x q mode) := by
  intro h p run
  rw [cycles] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  exact colours g _ _ _ _ _ _ _ _ _ _ _ _ _ mode _ _ _ _ h p run

theorem Keys.visit {g s q marks id mode u v} (h : Keys f bound)
    (run : solve.visit g s f q marks id mode = .ok (t,u,v)) : Keys t bound :=
  (h.start.visit run).toKeys

theorem cycled (g : graph.Graph) (s : scope.Scopes) (x : Facts) (q : Queue) (mode : solve.Path) :
    Keys x bound → Returns (fun p => Keys p.1 bound) (cycles g s x q mode) := by
  intro h p run
  exact (kept_cycled g s x q mode h.start p run).toKeys

end RustM4.Lookup.Census
