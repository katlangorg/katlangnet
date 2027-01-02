import Proofs.M4.SourceClauseArrivalLedger

/-! Keep the key of each answer through a read, reset, snapshot or installation. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open signature.rounds

variable {x : Ledger g} {z : Ledger h} {r b : Reading} {sys : signature.System}
  {m n : budget.Meter} {keys : Slice signature.Key} {vs : Slice (Option signature.Answer)}
  {ks : List signature.Key} {ys : List (Option signature.Answer)} {o : Option signature.Answer}
  {P : Credit}

def Paired (P : Credit) (ks : List signature.Key) (ys : List (Option signature.Answer)) : Prop :=
  ∀ (i : Nat) k a, ks[i]? = some k → ys[i]? = some (some a) → P k.val a

theorem Paired.append {k : signature.Key} (paid : Paired P ks ys) (len : ks.length = ys.length)
    (value : ∀ a, o = some a → P k.val a) : Paired P (ks ++ [k]) (ys ++ [o]) := by
  intro i j a get hit
  by_cases low : i < ks.length
  · rw [List.getElem?_append_left low] at get
    rw [List.getElem?_append_left (len ▸ low)] at hit
    exact paid _ _ _ get hit
  have high := (List.getElem?_eq_some_iff.mp get).choose
  simp only [List.length_append,List.length_cons,List.length_nil] at high
  have at_ : i = ks.length := by omega
  rw [at_,List.getElem?_append_right le_rfl,Nat.sub_self] at get
  rw [at_,len,List.getElem?_append_right le_rfl,Nat.sub_self] at hit
  cases get
  exact value _ (Option.some.inj hit)

theorem Paired.more (step : x.Extends z) (paid : Paired x.allows ks ys) :
    Paired z.allows ks ys := fun _ _ _ get hit => step.2 _ _ (paid _ _ _ get hit)

theorem Listed.more (step : x.Extends z) (paid : Listed x.allows ys) :
    Listed z.allows ys := fun _ _ hit => step.2 _ _ (paid _ _ hit)

theorem Listed.set {k : signature.Key} (old : Listed P r.cells.val) (value : ∀ a, o = some a → P k.val a)
    (call : Reading.set r k o = .ok b) : Listed P b.cells.val := by
  unfold Reading.set at call
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held] at call
  cases hit : r.cells.val[k.val]? with
  | none =>
    rw [hit] at call
    cases Result.ok_injective call
    change Listed P (r.cells.slice.set_opt k none).val
    rw [Slice.set_opt_val_eq,SourceLocating.unset]
    exact old
  | some v =>
    rw [hit] at call
    cases Result.ok_injective call
    change Listed P (RustM3.write r.cells k o).val
    rw [RustM3.write_val]
    intro i a get
    by_cases at_ : k.val = i
    · subst i
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose] at get
      exact value _ (Option.some.inj get)
    rw [List.getElem?_set_ne at_] at get
    exact old _ _ get

theorem Listed.get {k : signature.Key} (old : Listed P r.cells.val)
    (call : Reading.get r k = .ok o) : ∀ a, o = some a → P k.val a := by
  unfold Reading.get at call
  simp only [fetch,deref_val,bind_ok] at call
  split at call
  · simp at call
  rename_i here
  cases Result.ok_injective call
  intro a eq
  exact old _ _ (here.trans (congrArg some eq))

theorem Listed.reset (old : Listed P r.cells.val) (init : ∀ i a, o = some a → P i a)
    (call : Reading.reset r keys o = .ok b) : Listed P b.cells.val := by
  suffices all : ∀ (ks : List signature.Key) (it : Iter signature.Key) (q : Reading), Rest it ks →
      Listed P q.cells.val → Reading.reset_loop it q o = .ok b → Listed P b.cells.val by
    unfold Reading.reset at call
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at call
    exact all _ _ _ (rest_start _) old call
  intro ks
  induction ks with
  | nil =>
    intro it q rest ok run
    rw [Reading.reset_loop.eq_def,exhausted rest,bind_ok] at run
    cases Result.ok_injective run
    exact ok
  | cons k ks ih =>
    intro it q rest ok run
    obtain ⟨_,next,rest⟩ := RustM2.more rest
    rw [Reading.reset_loop.eq_def,next,bind_ok] at run
    obtain ⟨_,set,run⟩ := returned run
    exact ih _ _ rest (ok.set (init _) set) run

theorem Listed.install (old : Listed P r.cells.val) (paid : Paired P keys.val vs.val)
    (call : Reading.install r keys vs = .ok b) : Listed P b.cells.val := by
  suffices all : ∀ (ks : List signature.Key) (it : Cursor signature.Key) (q : Reading), Rest it.iter ks →
      it.count.val + ks.length ≤ Usize.max → ks = keys.val.drop it.count.val →
      Listed P q.cells.val → Reading.install_loop it q vs = .ok b → Listed P b.cells.val by
    unfold Reading.install at call
    simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
    exact all keys.val ⟨⟨keys,0⟩,0#usize⟩ r (rest_start keys) (by simp) (by simp) old call
  intro ks
  induction ks with
  | nil =>
    intro it q rest _ _ ok run
    rw [Reading.install_loop.eq_def,last rest,bind_ok] at run
    cases Result.ok_injective run
    exact ok
  | cons k ks ih =>
    intro it q rest room eq ok run
    obtain ⟨it',next,rest',step⟩ := advance rest room
    have read : keys.val[it.count.val]? = some k := by
      have at_ : (keys.val.drop it.count.val)[0]? = some k := by rw [← eq]; rfl
      rw [List.getElem?_drop,Nat.add_zero] at at_
      exact at_
    have tail : ks = keys.val.drop it'.count.val := by
      rw [step]
      simpa [List.drop_drop] using congrArg (List.drop 1) eq
    simp only [List.length_cons] at room
    rw [Reading.install_loop.eq_def,next,bind_ok] at run
    simp only [uncurry_apply_pair,fetch,bind_ok] at run
    cases hit : vs.val[it.count.val]? with
    | none => rw [hit] at run; exact ih _ _ rest' (by omega) tail ok run
    | some o =>
      rw [hit] at run
      obtain ⟨_,set,run⟩ := returned run
      exact ih _ _ rest' (by omega) tail (ok.set (fun a e => paid _ _ _ read (e ▸ hit)) set) run

end RustM4.Configured.SourceClauseArrival.Nesting
