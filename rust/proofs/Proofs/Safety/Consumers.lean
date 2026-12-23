import Proofs.Safety.Spellings
import Proofs.Theorems

/-! Successful application checks establish the dynamic invariants
needed for entering the verified M1 binder. -/

namespace RustM3.Safety

open Aeneas.Std katlang_kernel RustM2

section

variable {text : Text} {id : source.Span} {ps : Elab.Params} {proc : elaboration.Procedure}
  {args : List syntax.Argument}

def Suspendable (args : List syntax.Argument) : Prop :=
  ∀ a ∈ args, ∀ n, a.expression.term ≠ .Reference n

theorem callCheck (text : Text) (id : Span) (it : Iter syntax.Argument)
    (h : Rest it args) :
    ∃ b, elaboration.check_calls_loop it text id = .ok b ∧ (b = true → Suspendable args) := by
  induction args generalizing it with
  | nil =>
    rw [elaboration.check_calls_loop,exhausted h]
    exact ⟨true,by simp,by simp [Suspendable]⟩
  | cons a args ih =>
    obtain ⟨j,get,hj⟩ := more h
    obtain ⟨b,run,ok⟩ := ih j hj
    rw [elaboration.check_calls_loop,get]
    cases he : a.expression.term with
    | Reference => exact ⟨false,by simp [he],by simp⟩
    | Literal =>
      refine ⟨b,by simp [he,run],?_⟩
      intro yes x mem n
      rcases List.mem_cons.mp mem with rfl|hm
      · simp [he]
      exact ok yes _ hm _
    | Nullary target =>
      obtain ⟨same,eq⟩ := sameTotal text id target
      cases same with
      | false => exact ⟨false,by simp [he,eq],by simp⟩
      | true =>
        refine ⟨b,by simp [he,eq,run],?_⟩
        intro yes x mem n
        rcases List.mem_cons.mp mem with rfl|hm
        · simp [he]
        exact ok yes _ hm _

theorem callsTotal (text : Text) (id : source.Span) (s : Slice syntax.Argument) :
    ∃ b, elaboration.check_calls text id s = .ok b ∧ (b = true → Suspendable s.val) := by
  simpa [elaboration.check_calls,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    using callCheck text id _ (rest_start s)

def Checked (proc : elaboration.Procedure) : Prop :=
  ∃ ps, proc.tags.val = ps.map RustBinder.classify ∧ RustBinder.Valid ps ∧
    ∀ i, proc.body = .Parameter i → i.val < ps.length

theorem applicationTotal (text : Text) (a : syntax.Application)
    (few : collectors a.parameters.val ≤ 1) :
    (∃ l, elaboration.application text a = .ok (.Err l) ∧ l ≠ .Invariant) ∨
    (∃ p, elaboration.application text a = .ok (.Ok (.Accepted (.Call p a.site a.arguments))) ∧
      Checked p ∧ Suspendable a.arguments.val) := by
  obtain ⟨special,setting⟩ := settingTotal text a.name
  obtain ⟨same,cmp⟩ := sameTotal text a.name a.callee
  obtain ⟨b,ck,ok⟩ := callsTotal text a.name (alloc.vec.Vec.deref a.arguments)
  cases special
  case true => exact .inl ⟨.Binding,by simp [elaboration.application,setting],by simp⟩
  cases same
  case false => exact .inl ⟨.Binding,by simp [elaboration.application,setting,cmp],by simp⟩
  cases b
  case false => exact .inl ⟨.Binding,by simp [elaboration.application,setting,cmp,ck],by simp⟩
  rcases signatureTotal text (alloc.vec.Vec.deref a.parameters) with repeatName | ⟨w,sig,kinds⟩
  · exact .inl ⟨.Repeated,by simp [elaboration.application,setting,cmp,ck,repeatName],by simp⟩
  rcases resolveTotal text (alloc.vec.Vec.deref a.parameters) a.body.term with
    ⟨l,res,ne⟩|⟨body,res,bound⟩
  · exact .inl ⟨l,by simp [elaboration.application,setting,cmp,ck,sig,res],ne⟩
  rw [deref_val] at kinds bound ok
  have layout := RustBinder.validate _ (patterns text a.parameters.val) ((deref_val w).trans kinds)
  have good := (Elab.valid text _).mpr few
  unfold RustBinder.Validation at layout
  rw [ite_eq_left good] at layout
  obtain ⟨l,accepted,_⟩ := layout
  let p := elaboration.Procedure.mk a.name a.parameters
    (l.fixed != alloc.vec.Vec.len a.parameters) w body
  exact .inr ⟨p,by simp [elaboration.application,setting,cmp,ck,sig,res,accepted,binder.Layout.minimum,p],
    ⟨_,kinds,good,by simpa [p] using bound⟩,ok rfl⟩

end

/-! The supply is the same slice the binder inspects. A borrowed
collector or chosen cell cannot exceed that slice even on inputs
outside the historical source fragment. -/

section

variable {ps : Elab.Params} {proc : elaboration.Procedure}

open evaluation

def Fits (n : Nat) : Selection → Prop
  | .Constant _ => True
  | .One _ => 0 < n
  | .Many xs => xs.val.length ≤ n

theorem selectionFits (xs : List Cell) {ps : List KatLang.NeedPattern} {i : Nat} {choice src}
    (here : (KatLang.needLevelSources ps xs)[i]? = some src) (ok : selected choice src) :
    Fits xs.length choice := by
  unfold KatLang.needLevelSources at here
  rw [List.getElem?_map] at here
  obtain ⟨index,_,eq⟩ := Option.map_eq_some_iff.mp here
  subst src
  unfold KatLang.needSourceAt at ok
  split at ok
  · cases choice <;> try contradiction
    simp only [selected] at ok
    simp only [Fits,ok,List.length_take,List.length_drop]
    omega
  split at ok
  · rename_i get
    have := (List.getElem?_eq_some_iff.mp get).choose
    cases choice <;> try contradiction
    exact Nat.zero_lt_of_lt this
  cases choice <;> contradiction

theorem enterTotal (h : Checked proc) (cells : Slice Cell) (site : Span) (level : CallLevel) :
    (∃ err, enter proc cells site level = .ok (.Err (.Arity err))) ∨
    (∃ choice, enter proc cells site level = .ok (.Ok choice) ∧ Fits cells.val.length choice) := by
  obtain ⟨ps,tags,valid,bound⟩ := h
  have decision := (supply_binding proc ps cells site level tags valid bound).2
  split at decision
  · obtain ⟨choice,get,rule⟩ := decision
    refine .inr ⟨_,get,?_⟩
    split at rule
    · obtain ⟨_,_,rfl⟩ := rule
      trivial
    obtain ⟨_,atI,ok⟩ := rule
    exact selectionFits _ atI ok
  obtain ⟨err,run,_⟩ := decision
  exact .inl ⟨err,run⟩

end

/-! Entering or forcing one suspended computation adds at most two
events. The only possible error on this path is an arity mismatch. -/

section

variable {proc : elaboration.Procedure}

open evaluation

variable {s : State} {xs : Slice Cell}

/-- The budget is an upper bound on the final event vector. -/
def Settles {α : Type} (bound : Nat)
    (action : Result ((core.result.Result α Fault) × State)) :=
  (∃ x t, action = .ok (.Ok x,t) ∧ t.events.val.length ≤ bound) ∨
  (∃ a t, action = .ok (.Err (.Arity a),t))

theorem emptyTotal (h : Checked proc) (empty : xs.val.length = 0)
    (room : s.events.val.length < Usize.max) (site : Span) (level : CallLevel) :
    Settles (s.events.val.length + 1) (empty_call proc xs site level s) := by
  rcases enterTotal h xs site level with ⟨err,run⟩|⟨choice,run,ok⟩
  · exact .inr ⟨err,s,by simp [empty_call,run]⟩
  obtain ⟨v,push,eq⟩ := RustM2.push s.events (.Body site.start) room
  simp only [empty_call,run,bind_ok]
  cases choice with
  | Constant c =>
    cases s.publication <;> simp [Settles,push,eq,core.option.Option.is_none]
  | One => simp [Fits,empty] at ok
  | Many cells =>
    have zero : cells.val.length = 0 := by simpa [Fits,empty] using ok
    cases s.publication <;>
      simp [Settles,push,eq,core.option.Option.is_none,core.slice.Slice.is_empty,zero]

theorem evaluateTotal (h : Checked proc) (room : s.events.val.length < Usize.max)
    (choice : Computation) :
    Settles (s.events.val.length + 1) (evaluate proc choice s) := by
  cases choice with
  | Literal | Ready => exact .inl ⟨_,s,rfl,by omega⟩
  | Call loc =>
    simp only [evaluate,lift,bind_ok]
    exact emptyTotal h (xs := Array.to_slice (Aeneas.Std.Array.empty Cell)) rfl room loc .Nested

theorem demandTotal (h : Checked proc) (room : s.events.val.length + 2 ≤ Usize.max)
    (cell : Cell) :
    Settles (s.events.val.length + 2) (demand proc cell s) := by
  obtain ⟨v,push,eq⟩ := RustM2.push s.events (.Demand cell.identity) (by omega)
  cases kind : cell.computation with
  | Ready b => exact .inl ⟨.Boolean b,s,by simp [demand,kind,evaluate],by omega⟩
  | Literal | Call =>
    have run := evaluateTotal (s := {s with events := v}) h (by simp [eq];omega) cell.computation
    simpa [demand,kind,push,eq] using run

end

end RustM3.Safety
