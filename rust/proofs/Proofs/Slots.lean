import Proofs.Events

/-! A joint supply of source locations, Rust cells and live heap addresses. Only the projections reach either program. -/

namespace RustM2

open KatLang katlang_kernel

namespace Execution

structure Slot where
  arg : syntax.Argument
  cell : evaluation.Cell
  address : Nat

def Slot.sourced (w : Invocation) (p : Slot) : NeedSupply.Sourced :=
  (p.address,if p.arg.spread then none else some (w.operand p.arg))

def Slot.suspended (a : syntax.Argument) (c : evaluation.Computation) (i : Nat) : Slot :=
  ⟨a,⟨a.expression.span.start,c⟩,i⟩

def Slot.ready (a : syntax.Argument) (b : Bool) (i : Nat) : Slot :=
  ⟨a,⟨a.expression.span.start,.Ready b⟩,i⟩

inductive Link (w : Invocation) : Slot → NeedSuspension → Prop where
  | ordinary (a : syntax.Argument) (c : evaluation.Computation) (i : Nat)
      (written : a ∈ w.app.arguments.val) (plain : a.spread = false)
      (suspend : evaluation.suspend a = .ok (.Ok c)) :
      Link w (.suspended a c i) (.expression (w.operand a) w.caller [])
  | opened (a : syntax.Argument) (b : Bool) (i : Nat) (explicit : a.spread = true) :
      Link w (.ready a b i) (.ready (counted (.bool b)))

def Stored (w : Invocation) (s : EvalState) (p : Slot) : Prop :=
  ∃ x, Link w p x ∧ s.needs[p.address]? = some { suspension := x }

def Ordered (xs : List Slot) := xs.Pairwise (fun a b => a.address < b.address)

/-- A sub-supply can be read from left to right with no prior demands at
these addresses. True also of the suffix, or of any collector slice. -/
structure Available (w : Invocation) (s : EvalState) (xs : List Slot) : Prop where
  order : Ordered xs
  cells : ∀ p ∈ xs, Stored w s p
  quiet : ∀ p ∈ xs, Quiet s (p.address+1)

structure Formed (w : Invocation) (s t : EvalState) (xs : List Slot) : Prop where
  ext : Extends s t
  order : Ordered xs
  fresh : ∀ p ∈ xs, s.needs.size ≤ p.address
  stored : ∀ p ∈ xs, Stored w t p

variable {w : Invocation} {s t u : EvalState} {p : Slot} {xs ys : List Slot}

theorem Stored.size (h : Stored w s p) : p.address < s.needs.size := by
  obtain ⟨x,_,get⟩ := h
  exact (Array.getElem?_eq_some_iff.mp get).choose

theorem Stored.transport (h : Stored w s p)
    (k : ∀ {c}, s.needs[p.address]? = some c → t.needs[p.address]? = some c) :
    Stored w t p := by
  obtain ⟨x,link,get⟩ := h
  exact ⟨x,link,k get⟩

theorem Available.part (h : Available w s xs) (sub : ys.Sublist xs) : Available w s ys :=
  ⟨h.order.sublist sub,fun _ m => h.cells _ (sub.subset m),fun _ m => h.quiet _ (sub.subset m)⟩

theorem Available.tail {es : List Expr} (h : Available w s (p::xs))
    (change : Tracks s t p.address es) : Available w t xs := by
  have ⟨later,order⟩ := List.pairwise_cons.mp h.order
  refine ⟨order,?_,?_⟩
  · intro q mem
    exact (h.cells q (.tail _ mem)).transport (change.later (later q mem))
  · intro q mem
    exact Quiet.later (Nat.succ_le_succ (later q mem).le) (change.quiet (h.quiet _ (.head _)))

theorem Formed.available (h : Formed w s t xs) (ext : Extends t u) (none : completed s = []) :
    Available w u xs :=
  ⟨h.order,fun p mem => (h.stored p mem).transport ext.get,
    fun _ _ => Quiet.initial ((h.ext.trans ext).completions.trans none) _⟩

theorem Formed.join (h : Formed w s t xs) (k : Formed w t u ys) : Formed w s u (xs ++ ys) := by
  refine ⟨h.ext.trans k.ext,List.pairwise_append.mpr ⟨h.order,k.order,?_⟩,?_,?_⟩
  · intro p hp q hq
    exact Nat.lt_of_lt_of_le (h.stored p hp).size (k.fresh q hq)
  · intro p mem
    rcases List.mem_append.mp mem with l|r
    · exact h.fresh p l
    · exact h.ext.size.trans (k.fresh p r)
  · intro p mem
    rcases List.mem_append.mp mem with l|r
    · exact (h.stored p l).transport k.ext.get
    · exact k.stored p r

theorem Formed.none (w : Invocation) (h : Extends s t) : Formed w s t [] :=
  ⟨h,.nil,by simp,by simp⟩

theorem Formed.one (h : Extends s t) {susp : NeedSuspension} (link : Link w p susp)
    (index : p.address = t.needs.size) : Formed w s (allocate t susp) [p] := by
  have here : Stored w (allocate t susp) p :=
    ⟨susp,link,by rw [index]; exact allocate_get _ _⟩
  exact ⟨h.trans (silent_alloc t susp).heap,by simp [Ordered],
    by simpa [index] using h.size,by simpa using here⟩

end Execution
end RustM2
