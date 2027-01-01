import Proofs.M4.SourceSheetMovesChecks

/-! Enter and Check do not schedule arbitrary expression visits. Nodes
come from the original written rows, then from children of those rows. -/

namespace RustM4.Sheet.SourceSheetMoves.Audit

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceSettling (Placed)
open Configured.SourceLocating (before)
open Access.Root
open reports.detection

variable {o : Opening} {q : Edited o} {a : Settled o} {n : graph.Node} {k : graph.Name}
  {id : graph.Instance} {d v : reports.Reports} {s u : State} {g : graph.Graph}

def Allows (a : Settled o) : reports.detection.Step → Prop
  | .Enter _ | .Check _ => True
  | .Visit n => Placed a.u n
  | .MemberGrace _ => False
  | .Children n _ =>
    ∃ e j site, o.l.program.nodes.val[n.val]? = some e ∧ e.term = .Spread j site ∧ Placed a.u j
  | .Arguments r _ =>
    ∃ xs, Bundle o.l.program r xs ∧ ∀ j ∈ xs, Placed a.u j

structure Ready (a : Settled o) (s : State) : Prop where
  held : Held (Allows a) s.work
  decided : s.decided = true

private theorem entering (a : Settled o) (list : Slice scope.Inner) :
    ∀ s i, Ready a s → Returns (Ready a) (State.enter_loop s list i) := by
  apply State.enter_loop.fixpoint_induct list
    (motive := fun loop => ∀ s i, Ready a s → Returns (Ready a) (loop s i))
  · frame_admissible
  intro loop ih s i ok u run
  dsimp only at run
  split at run
  swap
  · cases Result.ok_injective run; exact ok
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨x,_,run⟩ := returned run
  cases x with
  | none => exact ih _ _ ok _ run
  | some _ =>
    obtain ⟨_,push,run⟩ := returned run
    refine ih _ _ ?_ _ run
    exact ⟨ok.held.push (x := .Enter _) True.intro push,ok.decided⟩

theorem enter {list} (ok : Ready a s) (run : State.enter s list = .ok u) : Ready a u :=
  entering _ _ _ _ ok _ run

private theorem writing (a : Settled o) (flag) (rows : alloc.vec.Vec scope.Row)
    (all : ∀ row ∈ rows.val, Placed a.u row.value) :
    ∀ s i, Ready a s → Returns (Ready a) (State.nodes_loop s flag rows i) := by
  apply State.nodes_loop.fixpoint_induct flag rows
    (motive := fun loop => ∀ s i, Ready a s → Returns (Ready a) (loop s i))
  · frame_admissible
  intro loop ih s i ok u run
  dsimp only at run
  split at run
  swap
  · cases Result.ok_injective run; exact ok
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨x,at_,run⟩ := returned run
  cases x with
  | none => exact ih _ _ ok _ run
  | some row =>
    simp only [fetch,deref_val] at at_
    have good := all _ (List.mem_of_getElem? (Result.ok_injective at_))
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,push,run⟩ := returned run
      refine ih _ _ ?_ _ run
      exact ⟨ok.held.push (x := .Visit _) good push,ok.decided⟩
    exact ih _ _ ok _ run

theorem level_at {l} (run : scope.Scopes.level a.u id = .ok l) :
    a.u.levels.val[id.val]? = some l := by
  exact Configured.SourceAnswering.level_iff.mp run

theorem written {flag} (ok : Ready a s) (run : State.nodes s a.u id flag = .ok u) : Ready a u := by
  unfold State.nodes at run
  obtain ⟨_,get,run⟩ := returned run
  exact writing _ _ _ (placed (a := a) (level_at (a := a) get)) _ _ ok _ run

theorem visit (ok : Ready q.toSettled s) (here : Placed q.u n) (clean : q.a.failure = none)
    (answers : Answers q.toSettled)
    (run : State.expression s q.z q.u q.f q.overlay n d = .ok (u,v)) :
    Ready q.toSettled u ∧ Same d v := by
  have shape : Tame o.l.program (Cast.key o.c 0#usize) n := by
    obtain ⟨l,mem,hit⟩ := here
    exact q.toSettled.order.2.2.2.2.nodes l mem n hit
  have child := (parents q.toSettled).1.child n here
  cases shape with
  | @leaf _ e get atom =>
    rw [State.expression,expr (before (nodes q) get),bind_ok] at run
    generalize form : e.term = t at atom run
    cases atom with
    | empty | boolean => cases Result.ok_injective run; exact ⟨ok,.refl _⟩
    | read =>
      obtain ⟨⟨_,_⟩,call,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨⟨ok.held,ok.decided⟩,read_same clean answers get form call⟩
  | call get form _ row _ =>
    rw [State.expression,expr (before (nodes q) get),bind_ok,form] at run
    obtain ⟨_,one,run⟩ := returned run
    obtain ⟨_,two,run⟩ := returned run
    cases Result.ok_injective run
    rw [kids_call get form row] at child
    refine ⟨⟨(ok.held.push ?_ one).push ?_ two,ok.decided⟩,.refl _⟩
    · exact child _ List.mem_cons_self
    exact ⟨_,row,fun j hit => child _ (List.mem_cons_of_mem _ hit)⟩
  | spread get form _ =>
    rw [State.expression,expr (before (nodes q) get),bind_ok,form] at run
    obtain ⟨_,one,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨⟨ok.held.push ?_ one,ok.decided⟩,.refl _⟩
    exact ⟨_,_,_,get,form,child _ (by simp [kids,get,form])⟩

end RustM4.Sheet.SourceSheetMoves.Audit
