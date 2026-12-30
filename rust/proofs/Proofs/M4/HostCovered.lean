import Proofs.M4.HostLoopCost

/-! No reported stop is possible on a fitting well-formed submission.
Start with the exact first job and clock obtained from that submission. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

variable {g : graph.Graph} {root q : Part} {d : Network} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {R : Regions.Store} {names : List graph.Name}
    {keys spent spare : List ContextKey} {places : List Place} {height steps : Nat}
    {v z : Validation} {k : Usize} {p path : Path} {title : Option graph.Name}
    {label : Option graph.Member} {ps : List Part} {work storage n : Nat}

variable {plan : Plan g d root s keep R names keys places height steps} {rank : Nat}

theorem Ready.safe {t : Meter} {out} (ready : Ready g root s v)
    (call : admission.validation.check_loop g s v = .ok (t,out)) :
    t.failure = none := by
  obtain ⟨d,keep,names,keys,places,h,k,wd,live,_,_,stack,cover,width,room⟩ := ready
  obtain ⟨_,_,seq,_⟩ := Admit.Walk.survey wd.table wd.here
  obtain ⟨xs,tour,_⟩ := seq.visit
  let plan : Plan g d root s keep v.regions names keys places h k :=
    ⟨wd,cover,width,xs,tour⟩
  let n := 0 + 1 + names.length * h
  let bound := n + 1 + PendingCost g d names.length h keys
  have due : Owed plan v bound := by
    refine ⟨_,_,n,live,stack,.entry .root .nil .none .nil,
      [],keys,History.start _ _ _ _,le_rfl,Pool.start ?_ _⟩
    unfold Reserve hopWork hopStorage PendingCost PendingSpace
    unfold stackWork stackStorage at room
    simp only [n,Nat.zero_add]
    exact room.smaller (by omega) (by omega)
  exact due.safe call

theorem cover_safe {qs : List Host.Input.Request} {ids : List Usize} {u : host.Submission}
    {e : host.Entry} {a : Host.Registration.Accesses} {stop : budget.Stop}
    (room : Host.Input.Room qs) (fits : Host.Input.FitsKeys qs)
    (calls : Host.Input.Calls qs ids u) (record : Host.Input.Record qs ids u)
    (pack : Host.Registration.Packed u.arena u.access u.parents.val g a)
    (good : Host.WellFormed u e g a) (covered : FitsContexts g (Admit.start e)) :
    host.submit u e ≠ .ok ⟨g,a,e,.Limit stop⟩ := by
  intro answer
  obtain ⟨_,_,_,_,_,_,_,ready,run,hit⟩ := submitted_stop room fits calls record pack covered good answer
  rw [ready.safe run] at hit
  cases hit

end RustM4.HostRules.Allowance
