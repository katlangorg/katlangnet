import Proofs.M4.HostEnterCost

/-! A continuation pays a scan and entry per remaining child and
one terminal scan. Heads and pattern groups complete immediately,
so their structural children may be omitted from the schedule. -/

namespace RustM4.HostRules.Allowance

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph

-- Resolve the imported expression operators to ordinary arithmetic.
local infixl:65 (priority := high) " + " => HAdd.hAdd
local infixl:70 (priority := high) " * " => HMul.hMul

def pending (arcs : List Arc) (i : Usize) := (arcs.map (·.part)).drop i.val

inductive Queue (g : graph.Graph) (keep : graph.Instance → Bool) (root : Part) (scan : Nat)
    (slots : List admission.aliases.Level) : List Job → List Part → Nat → Prop where
  | nil : Queue g keep root scan slots [] [] 0
  | entry {q p title k label jobs ps n} :
      Seen g keep root ⟨q,p,title⟩ → Coded slots k p → Tagged g label title →
      Queue g keep root scan slots jobs ps n →
      Queue g keep root scan slots (.Enter ⟨q,k,label,0#usize⟩ :: jobs) (q::ps) (n+1+scan)
  | next {y : Point} {p title names arcs jobs ps n} :
      Children g true y.part arcs → Owner g y.part names → Coded slots y.context p →
      Tagged g y.label title → (∀ f ∈ below p names title arcs, Seen g keep root f) →
      arcs.length ≤ Usize.max → Queue g keep root scan slots jobs ps n →
      Queue g keep root scan slots (.More y :: jobs) (pending arcs y.index ++ ps)
        (n + 1 + (pending arcs y.index).length * (2+scan))

variable {g : graph.Graph} {root q : Part} {d : Network} {s : admission.order.Order}
    {keep : graph.Instance → Bool} {R : Regions.Store} {names : List graph.Name}
    {keys spent spare : List ContextKey} {places : List Place} {height steps : Nat}
    {v z : Validation} {k : Usize} {p path : Path} {title : Option graph.Name}
    {label : Option graph.Member} {ps : List Part} {work storage n : Nat}

variable {plan : Plan g d root s keep R names keys places height steps} {rank : Nat}

variable {jobs : List Job} {slots : List admission.aliases.Level} {scan : Nat}

theorem Queue.grow {slots'} (h : Queue g keep root scan slots jobs ps n)
    (more : ∃ tail, slots' = slots ++ tail) : Queue g keep root scan slots' jobs ps n := by
  induction h with
  | nil => exact .nil
  | entry seen code tag _ ih => exact .entry seen (code.grow more) tag ih
  | next kids owner code tag seen size _ ih =>
    exact .next kids owner (code.grow more) tag seen size ih

theorem Queue.bound (h : Queue g keep root scan slots jobs ps n) : jobs.length ≤ n := by
  induction h <;> simp only [List.length_cons,List.length_nil] <;> omega

def Owed (plan : Plan g d root s keep R names keys places height steps) (v : Validation)
    (rank : Nat) :=
  ∃ jobs ps n, Live g keep R v ∧ Stack v.todo jobs ∧
    Queue g keep root (names.length * height) v.chains.slots.val jobs ps n ∧
    Ledger plan v ps (n+1) rank

theorem Opened.continueAt {f : Frame}
    (h : Opened plan v f jobs ps (n+1) rank z)
    (queue : Queue g keep root (names.length * height) v.chains.slots.val jobs ps n)
    (seen : Seen g keep root f) :
    (z.clock.failure = none ∧ z.error ≠ none) ∨ Owed plan z rank := by
  cases h with
  | refused clean err => exact .inl ⟨clean,err⟩
  | again live stack same paid =>
    exact .inr ⟨_,_,_,live,stack,by rw [same]; exact queue,paid⟩
  | visit down todo live more paid =>
    have tail := queue.grow more
    cases todo with
    | nothing stack =>
      exact .inr ⟨_,_,_,live,stack,tail,paid.skip.weaken (Nat.le_add_right _ _)⟩
    | @children y p localNames name' arcs part start code tag kids owner stack =>
      have here := (seen.reached plan.world.table plan.world.here).2
      have eq := children_same kids (plan.world.table.read _ here)
      have bound := plan.world.table.bounded _ here
      have next := Queue.next (y := y) (part.symm ▸ kids) (part.symm ▸ owner) code tag
        (fun c mem => seen.under down mem) (eq ▸ bound) tail
      have same : pending arcs y.index = destinations d f.part := by
        rw [pending,start,eq]
        rfl
      rw [same] at next
      refine .inr ⟨_,_,_,live,stack,next,paid.weaken ?_⟩
      simp only [schedule,destinations,List.length_map]
      omega

end RustM4.HostRules.Allowance
