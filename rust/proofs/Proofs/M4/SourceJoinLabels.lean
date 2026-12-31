import Proofs.M4.Assigned
import Proofs.M4.CaptureIndex

/-! A clause joins an admitted host through the tracker that compared the
host's own declarations. Its postorder therefore meets an index which
already holds classes and can be full. Follow any successful pass from an
aligned index. The written fields behind a class, the order of the parts
and the success of the pass are separate questions. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 Written.Keys
open Ownership (Aligned Entry)

/-- A hit returns the same table and needs no room. For a new address
the push in this very call supplies the bound for the insertion theorem. -/
private theorem retained {t u : scope.Index Usize} {i j x : Usize} {fresh : Bool}
    (ok : Aligned t) (call : scope.Index.insert t i j x = .ok (fresh,u)) :
    (∀ a b y, Entry t a b y → Entry u a b y) ∧ ∃ y, Entry u i j y := by
  obtain ⟨k,pack,left,right⟩ := Ownership.pair i j
  obtain ⟨o,read,hit⟩ := RustM3.Names.find ok.keys k
  have step := call
  rw [scope.Index.insert,pack,bind_ok,catalog.Catalog.intern,read,bind_ok] at step
  cases o with
  | some id =>
    rw [bind_ok] at step
    cases Result.ok_injective step
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    rw [ok.size] at low
    exact ⟨fun _ _ _ old => old,_,_,_,hit,left,right,List.getElem?_eq_getElem low⟩
  | none =>
    obtain ⟨_,intern,_⟩ := returned step
    obtain ⟨v,push,_⟩ := returned intern
    have room := v.property
    rw [Access.Root.appended push,List.length_append,List.length_singleton,ok.size] at room
    obtain ⟨_,_,run,_,new,effect⟩ := Ownership.insert ok i j x room
    cases Result.ok_injective (run.symm.trans call)
    cases fresh with
    | false =>
      cases effect
      exact ⟨fun _ _ _ old => old,by simpa using new⟩
    | true => exact ⟨fun _ _ _ old => (effect.2 _ _ _).mpr (.inl old),
        x,(effect.2 _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩)⟩

variable {g : graph.Graph} {acc : Slice host.Access} {s t : admission.written.Shapes}

/-- The catalog offers some class for the key. Only an address without a
class takes it. -/
private theorem put {tag i : Usize} {k : catalog.Key} (ok : Aligned s.table)
    (call : admission.written.Shapes.put s tag i k = .ok t) :
    Aligned t.table ∧ Includes s t ∧ Known t tag i := by
  rw [admission.written.Shapes.put] at call
  obtain ⟨⟨⟨_,_⟩,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,write,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨ok.inserted write,retained ok write⟩

/-- A family needs two classes, one for its declarations and one for its
branches. A head writes nothing. Its pattern group is a separate part. -/
private theorem visit {p : preflight.Part} (ok : Aligned s.table)
    (call : admission.written.Shapes.visit s g acc p = .ok t) :
    Aligned t.table ∧ Includes s t ∧ ((∀ j, p ≠ .Head j) → AvailablePart g t p) := by
  unfold admission.written.Shapes.visit at call
  cases p with
  | Level =>
    cases Result.ok_injective call
    exact ⟨ok,.same _,fun _ => trivial⟩
  | Head j =>
    cases Result.ok_injective call
    exact ⟨ok,.same _,fun other => (other j rfl).elim⟩
  | Expr =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨index,keep,known⟩ := put ok call
    exact ⟨index,keep,fun _ => known⟩
  | Rows | Patterns =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨index,keep,known⟩ := put ok call
    exact ⟨index,keep,fun _ => known⟩
  | Body i =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨u,members,call⟩ := returned call
    obtain ⟨a,read,call⟩ := returned call
    obtain ⟨index,keep,known⟩ := put ok members
    by_cases kind : a.kind = .Family
    · simp only [kind,bind_ok,ite_true] at call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨last,extend,branches⟩ := put index call
      exact ⟨last,keep.thenStep extend,fun _ => ⟨extend.keep known,fun _ _ _ => branches⟩⟩
    have eq : u = t := by
      cases how : a.kind <;> simp [how] at kind <;> simpa [how] using call
    subst t
    refine ⟨index,keep,fun _ => ⟨known,fun b here yes => ?_⟩⟩
    cases Option.some.inj (((Admit.body_iff g i a).mp read).symm.trans here)
    exact (kind yes).elim

/-- Every address keeps the class it had before the pass. Afterwards all
visited parts except heads have the classes that a comparison reads. -/
theorem source_join_labels {it : Iter preflight.Part} {xs : List preflight.Part}
    {g : graph.Graph} {acc : Slice host.Access} {t u : admission.declarations.Tracker}
    (tail : Rest it xs) (valid : Ownership.Aligned t.exact.table)
    (pass : admission.declarations.Tracker.add_loop0 it t g acc = .ok u) :
    Ownership.Aligned u.exact.table ∧ Includes t.exact u.exact ∧
      ∀ p ∈ xs, (∀ j, p ≠ .Head j) → AvailablePart g u.exact p := by
  induction xs generalizing it t with
  | nil =>
    rw [admission.declarations.Tracker.add_loop0,exhausted tail,bind_ok] at pass
    cases Result.ok_injective pass
    exact ⟨valid,.same _,by simp⟩
  | cons p xs ih =>
    obtain ⟨_,step,rest⟩ := more tail
    rw [admission.declarations.Tracker.add_loop0,step,bind_ok] at pass
    obtain ⟨s,write,pass⟩ := returned pass
    obtain ⟨index,keep,here⟩ := visit valid write
    obtain ⟨last,extend,later⟩ := ih (t := {t with exact := s}) rest index pass
    refine ⟨last,keep.thenStep extend,fun q hit other => ?_⟩
    rcases List.mem_cons.mp hit with rfl|mem
    · exact extend.part (here other)
    exact later q mem other

end RustM4.Clauses
