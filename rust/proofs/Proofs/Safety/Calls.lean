import Proofs.Safety.Consumers

/-! Each successful collector demand consumes one element of
its slice. It can contribute only one item to the result. -/

namespace RustM3.Safety

open Aeneas.Std katlang_kernel RustM2

section

variable {proc : elaboration.Procedure}

open evaluation

variable {s : State} {xs : Slice Cell}

theorem Settles.more {α : Type} {op : Result ((core.result.Result α Fault) × State)}
    {m n : Nat} (h : Settles m op) (le : m ≤ n) : Settles n op := by
  rcases h with ⟨x,t,get,ok⟩|bad
  · exact .inl ⟨x,t,get,ok.trans le⟩
  exact .inr bad

theorem collectItems (h : Checked proc) (xs : List Cell) (it : Iter Cell) (items : Vec Item)
    (tail : Rest it xs) (cap : items.val.length + xs.length ≤ Usize.max)
    (room : s.events.val.length + 2 * xs.length ≤ Usize.max) :
    Settles (s.events.val.length + 2 * xs.length) (collect_loop it proc s items) := by
  induction xs generalizing s it items with
  | nil =>
    rw [collect_loop,exhausted tail]
    exact .inl ⟨.List items,s,by simp,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    simp only [List.length_cons] at cap room ⊢
    rw [collect_loop,get]
    rcases demandTotal h (s := s) (by omega) x with ⟨v,t,run,bound⟩|⟨a,t,run⟩
    · obtain ⟨w,add,hw⟩ := RustM2.push items v (by omega)
      simp [run,add]
      exact (ih (s := t) j w rest (by rw [hw,List.length_append];simp;omega)
        (by omega)).more (n := s.events.val.length + 2 * (xs.length + 1)) (by omega)
    exact .inr ⟨a,t,by simp [run]⟩

theorem collectTotal (h : Checked proc) (room : s.events.val.length + 2 * xs.val.length ≤ Usize.max) :
    Settles (s.events.val.length + 2 * xs.val.length) (collect proc xs s) := by
  simpa [collect,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    using collectItems h xs.val _ (alloc.vec.Vec.new _) (rest_start xs) (by simp) room

end

/-! A spread may form no cell, one cell or an arity error.
No step can increase the supplied count by more than one. -/

section

variable {proc : elaboration.Procedure} {args : List syntax.Argument}

open evaluation

variable {s : State} {xs : Slice syntax.Argument}

theorem suspendTotal (x : syntax.Argument)
    (ok : ∀ n, x.expression.term ≠ .Reference n) :
    ∃ c, suspend x = .ok (.Ok c) := by
  cases eq : x.expression.term with
  | Reference n => exact (ok n eq).elim
  | Nullary => simp [suspend,eq]
  | Literal l => cases l <;> simp [suspend,eq,literal]

def Forms (bound count : Nat) (op : Result ((core.result.Result (Vec Cell) Fault) × State)) :=
  (∃ cells t, op = .ok (.Ok cells,t) ∧ t.events.val.length ≤ bound ∧ cells.val.length ≤ count) ∨
  (∃ a t, op = .ok (.Err (.Arity a),t))

theorem formSlots (h : Checked proc) (ok : Suspendable args)
    (it : Iter syntax.Argument) (v : Vec Cell) (tail : Rest it args)
    {bound count : Nat} (cap : v.val.length + args.length ≤ count) (finite : count ≤ Usize.max)
    (room : s.events.val.length + 2 * args.length ≤ bound) (space : bound ≤ Usize.max) :
    Forms bound count (form_loop it proc s v) := by
  induction args generalizing s it v with
  | nil =>
    rw [form_loop,exhausted tail]
    exact .inl ⟨v,s,by simp,by simpa using room,by simpa using cap⟩
  | cons x args ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    obtain ⟨c,read⟩ := suspendTotal x (ok x (.head _))
    have valid : Suspendable args := fun a m => ok a (.tail x m)
    simp only [List.length_cons] at cap room
    rw [form_loop,get]
    cases spread : x.spread with
    | false =>
      obtain ⟨w,add,hw⟩ := RustM2.push v ⟨x.expression.span.start,c⟩ (by omega)
      simp [read,spread,add]
      exact ih (s := s) valid j w rest (by rw [hw,List.length_append];simp;omega) (by omega)
    | true =>
      obtain ⟨events,add,eq⟩ := RustM2.push s.events (.Spread x.expression.span.start) (by omega)
      rcases evaluateTotal (s := {s with events := events}) h (by simp [eq];omega) c with
        ⟨item,t,run,b⟩|⟨a,t,run⟩
      · have cost : t.events.val.length + 2 * args.length ≤ bound := by
          simp [eq] at b;omega
        cases item with
        | EmptyList | EmptySequence =>
          simp [read,spread,add,run]
          exact ih (s := t) valid j v rest (by omega) cost
        | Boolean b =>
          obtain ⟨w,put,hw⟩ := RustM2.push v ⟨x.expression.span.start,.Ready b⟩ (by omega)
          simp [read,spread,add,run,put]
          exact ih (s := t) valid j w rest (by rw [hw,List.length_append];simp;omega) cost
      exact .inr ⟨a,t,by simp [read,spread,add,run]⟩

theorem formTotal (h : Checked proc) (ok : Suspendable xs.val)
    (room : s.events.val.length + 2 * xs.val.length ≤ Usize.max) :
    Forms (s.events.val.length + 2 * xs.val.length) xs.val.length (form proc xs s) := by
  simpa [form,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    using formSlots h ok _ (alloc.vec.Vec.new _) (rest_start xs) (by simp)
      xs.property (le_refl _) room

end

/-! The entire call costs at most four recorded events per written
argument plus the root body event, counting every nested empty call. -/

section

variable {proc : elaboration.Procedure} {args : List syntax.Argument}

open evaluation

variable {s : State} {xs : Slice syntax.Argument}

theorem callTotal (h : Checked proc) (ok : Suspendable xs.val)
    (room : s.events.val.length + 4 * xs.val.length + 1 ≤ Usize.max) (site : Span) :
    Settles Usize.max (call proc site xs s) := by
  rcases formTotal (s := s) h ok (by omega) with ⟨cells,t,run,cost,num⟩|⟨a,t,run⟩
  · have size : (alloc.vec.Vec.deref cells).val.length = cells.val.length := by simp
    rw [call,run,bind_ok]
    by_cases zero : cells.val.length = 0
    · have yes : cells.val = [] := by simpa using zero
      rcases emptyTotal (s := t) h (size.trans zero) (by omega) site .Root with
        ⟨v,u,step,credit⟩|⟨err,u,step⟩
      · exact .inl ⟨.Single v,u,by simp [alloc.vec.Vec.is_empty,yes,step],by omega⟩
      exact .inr ⟨err,u,by simp [alloc.vec.Vec.is_empty,yes,step]⟩
    have no : cells.val ≠ [] := by simpa using zero
    rcases enterTotal h (alloc.vec.Vec.deref cells) site .Root with ⟨err,take⟩|⟨sel,take,fits⟩
    · exact .inr ⟨err,t,by simp [alloc.vec.Vec.is_empty,no,take]⟩
    obtain ⟨events,add,eq⟩ := RustM2.push t.events (.Body site.start) (by omega)
    simp [alloc.vec.Vec.is_empty,no,take,add]
    cases sel with
    | Constant item => exact .inl ⟨.Single item,{t with events := events},rfl,events.property⟩
    | One cell =>
      rcases demandTotal (s := {t with events := events}) h (by simp [eq];omega) cell with
        ⟨v,u,read,credit⟩ | ⟨a,u,read⟩
      · exact .inl ⟨.Single v,u,by simp [read],u.events.property⟩
      exact .inr ⟨a,u,by simp [read]⟩
    | Many slice =>
      have bound : slice.val.length ≤ cells.val.length := by simpa [Fits] using fits
      exact (collectTotal (s := {t with events := events}) (xs := slice)
        h (by simp [eq];omega)).more (n := Usize.max) (by simp [eq];omega)
  exact .inr ⟨a,t,by simp [call,run]⟩

theorem executionTotal (h : Checked proc) (site : Span) (args : Vec syntax.Argument)
    (ok : Suspendable args.val) (room : 4 * args.val.length + 1 ≤ Usize.max) :
    ∃ r, execute (.Call proc site args) = .ok (.Ok r) := by
  have ran := callTotal (s := ⟨none,alloc.vec.Vec.new _⟩) (xs := alloc.vec.Vec.deref args) h
    (by simpa) (by simpa) site
  rcases ran with ⟨value,t,run,_⟩|⟨err,t,run⟩ <;> simp [execute,State.empty,run]

end

end RustM3.Safety
