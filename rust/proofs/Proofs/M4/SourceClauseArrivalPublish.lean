import Proofs.M4.SourceClauseArrivalVerdicts

/-! The write into the selection and the write into the trial state use the same key. -/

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

open signature.select
variable {c d : signature.Selection}

theorem choose {k : signature.Key} (written : Listed P c.answers.val)
    (old : Listed P r.cells.val) (value : ∀ a, o = some a → P k.val a)
    (call : Selection.choose c r k o = .ok (d,b)) :
    d.system = c.system ∧ Listed P d.answers.val ∧ Listed P b.cells.val := by
  unfold Selection.choose at call
  obtain ⟨_,fix,call⟩ := returned call
  have next := old.finalize value fix
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held] at call
  cases hit : c.answers.val[k.val]? with
  | none =>
    rw [hit] at call
    cases Result.ok_injective call
    refine ⟨rfl,?_,next⟩
    change Listed P (c.answers.slice.set_opt k none).val
    rw [Slice.set_opt_val_eq,SourceLocating.unset]
    exact written
  | some v =>
    rw [hit] at call
    cases Result.ok_injective call
    refine ⟨rfl,?_,next⟩
    change Listed P (RustM3.write c.answers k o).val
    rw [RustM3.write_val]
    intro i a get
    by_cases at_ : k.val = i
    · subst i
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hit).choose] at get
      exact value _ (Option.some.inj get)
    rw [List.getElem?_set_ne at_] at get
    exact written _ _ get

theorem publish {e} (written : Listed P c.answers.val) (old : Listed P r.cells.val)
    (paid : Paired P keys.val vs.val) (call : Selection.publish c r keys vs = .ok (e,b)) :
    e.system = c.system ∧ Listed P e.answers.val ∧ Listed P b.cells.val := by
  suffices all : ∀ (ks : List signature.Key) (it : Cursor signature.Key) (d : signature.Selection) (q : Reading), Rest it.iter ks →
      it.count.val + ks.length ≤ Usize.max → ks = keys.val.drop it.count.val →
      Listed P d.answers.val → Listed P q.cells.val →
      Selection.publish_loop it d q vs = .ok (e,b) →
      e.system = d.system ∧ Listed P e.answers.val ∧ Listed P b.cells.val by
    unfold Selection.publish at call
    simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default,bind_ok] at call
    exact all keys.val ⟨⟨keys,0⟩,0#usize⟩ c r (rest_start keys) (by simp) (by simp) written old call
  intro ks
  induction ks with
  | nil =>
    intro it d q rest _ _ prior ok run
    rw [Selection.publish_loop.eq_def,last rest,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨rfl,prior,ok⟩
  | cons k ks ih =>
    intro it d q rest room eq prior ok run
    obtain ⟨it',next,rest',step⟩ := advance rest room
    have read : keys.val[it.count.val]? = some k := by
      have at_ : (keys.val.drop it.count.val)[0]? = some k := by rw [← eq]; rfl
      rw [List.getElem?_drop,Nat.add_zero] at at_
      exact at_
    have tail : ks = keys.val.drop it'.count.val := by
      rw [step]
      simpa [List.drop_drop] using congrArg (List.drop 1) eq
    simp only [List.length_cons] at room
    rw [Selection.publish_loop.eq_def,next,bind_ok] at run
    simp only [uncurry_apply_pair,fetch,bind_ok] at run
    cases hit : vs.val[it.count.val]? with
    | none => rw [hit] at run; exact ih _ _ _ rest' (by omega) tail prior ok run
    | some o =>
      rw [hit] at run
      obtain ⟨⟨_,_⟩,set,run⟩ := returned run
      obtain ⟨same,w,s⟩ := choose prior ok (fun a e => paid _ _ _ read (e ▸ hit)) set
      obtain ⟨last,rest⟩ := ih _ _ _ rest' (by omega) tail w s run
      exact ⟨last.trans same,rest⟩

private theorem recorded : ∀ it c r, Listed P c.answers.val → Listed P r.cells.val →
    Returns (fun p => p.1.system = c.system ∧ Listed P p.1.answers.val ∧ Listed P p.2.cells.val)
      (Selection.record_local_loop it c r) := by
  apply Selection.record_local_loop.fixpoint_induct
    (motive := fun loop => ∀ it c r, Listed P c.answers.val → Listed P r.cells.val →
      Returns (fun p => p.1.system = c.system ∧ Listed P p.1.answers.val ∧ Listed P p.2.cells.val)
        (loop it c r))
  · frame_admissible
  intro loop ih it c r written old out call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact ⟨rfl,written,old⟩
  | some =>
    obtain ⟨_,get,call⟩ := returned call
    obtain ⟨⟨_,_⟩,set,call⟩ := returned call
    obtain ⟨eq,w,s⟩ := choose written old (old.get get) set
    obtain ⟨same,ok⟩ := ih _ _ _ w s _ call
    exact ⟨same.trans eq,ok⟩

theorem locally (written : Listed P c.answers.val) (old : Listed P r.cells.val) (keys) :
    ∀ it, Returns (fun p => p.2.1.system = c.system ∧ Listed P p.2.1.answers.val ∧ Listed P p.2.2.cells.val)
      (Selection.local_loop it c.finished c.system c.plans c.forms c.bundles c.gates c.cycles
        c.answers c.refusals c.ranges c.rounds c.classifications c.interrupted r keys) := by
  apply Selection.local_loop.fixpoint_induct c.finished c.system c.plans c.forms c.bundles c.gates c.cycles
    c.answers c.refusals c.ranges c.rounds c.classifications c.interrupted r keys
    (motive := fun loop => ∀ it, Returns (fun p => p.2.1.system = c.system ∧
      Listed P p.2.1.answers.val ∧ Listed P p.2.2.cells.val) (loop it))
  · frame_admissible
  intro loop ih it out call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none =>
    obtain ⟨⟨_,_⟩,save,call⟩ := returned call
    cases Result.ok_injective call
    unfold Selection.record_local at save
    obtain ⟨_,_,save⟩ := returned save
    exact recorded _ c r written old _ save
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    dsimp only at call
    split at call
    · cases Result.ok_injective call; exact ⟨rfl,written,old⟩
    exact ih _ _ call

end RustM4.Configured.SourceClauseArrival.Nesting
