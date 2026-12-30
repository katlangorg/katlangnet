import Proofs.M4.Stack

/-! Scheduling in the discovery pass. The context determines the
classification of a directive but never the addresses put on the
stack. Keep the actual context in every production step. -/

namespace RustM4.SourceImage.Discovery

open Aeneas.Std katlang_kernel modules.discover

inductive Job where
  | body (id : graph.Instance)
  | row (node : graph.Node)
  | rest (node : graph.Node) (index : Usize)

def job : Task → Job
  | .Body id _ => .body id
  | .Row n _ => .row n
  | .Children n _ i => .rest n i

abbrev Work := walk.Pending Task

def Holds (p : Work) (xs : List Job) : Prop :=
  ∃ tasks, Stack p tasks ∧ tasks.map job = xs

variable {p : Work} {xs : List Job} {s : Scan}

theorem Holds.push (h : Holds p xs) (t : Task) (room : xs.length < Usize.max) :
    ∃ q, walk.Pending.push p t = .ok q ∧ Holds q (job t :: xs) := by
  obtain ⟨tasks,stack,rfl⟩ := h
  obtain ⟨q,put,after⟩ := stack.push t (by simpa using room)
  exact ⟨q,put,t::tasks,after,rfl⟩

def Scheduled (s : Scan) (zs : List Job) (r : Result Scan) : Prop :=
  ∃ q, r = .ok {s with work := q} ∧ Holds q zs

/-- All three reverse loops restore the written order. The induction
tracks the smaller prefix still to schedule above the same suffix. -/
theorem schedule {α : Type} (items : List α) (f : α → Job) (run : Scan → Usize → Result Scan)
    (zero : ∀ t (i : Usize), i.val = 0 → run t i = .ok t)
    (step : ∀ (t : Scan) (i : Usize) (k : Nat) (a : α) (prior : List Job), i.val = k + 1 → items[k]? = some a →
      Holds t.work prior → prior.length < Usize.max →
      ∃ (j : Usize) (q : Work), j.val = k ∧ run t i = run {t with work := q} j ∧ Holds q (f a :: prior))
    (h : Holds s.work xs) (i : Usize) (valid : i.val ≤ items.length)
    (room : xs.length + i.val ≤ Usize.max) :
    Scheduled s ((items.take i.val).map f ++ xs) (run s i) := by
  generalize eq : i.val = k at *
  induction k generalizing s xs i with
  | zero => exact ⟨_,zero s i eq,by simpa using h⟩
  | succ k ih =>
    have inside : k < items.length := by omega
    obtain ⟨j,q,sub,next,after⟩ := step s i k _ xs eq (List.getElem?_eq_getElem inside) h (by omega)
    obtain ⟨u,done,stack⟩ := ih (s := {s with work := q}) after j sub inside.le (by simp;omega)
    rw [List.take_succ_eq_append_getElem inside]
    exact ⟨u,next.trans done,by simpa only [List.map_append,List.map_singleton,
      List.append_assoc,List.singleton_append] using stack⟩

theorem rows (c : Context) (ns : Slice graph.Node) (h : Holds s.work xs)
    (room : xs.length + ns.val.length ≤ Usize.max) :
    Scheduled s (ns.val.map Job.row ++ xs) (Scan.rows_loop s c ns (Slice.len ns)) := by
  have zero : ∀ t (i : Usize), i.val = 0 → Scan.rows_loop t c ns i = .ok t := by
    intro t i eq
    rw [Scan.rows_loop,ite_eq_right (by simp [UScalar.lt_equiv,eq])]
  suffices Scheduled s ((ns.val.take (Slice.len ns).val).map Job.row ++ xs)
      (Scan.rows_loop s c ns (Slice.len ns)) by simpa using this
  refine schedule ns.val Job.row (fun t i => Scan.rows_loop t c ns i)
    zero ?_ h _ (by simp) (by simpa using room)
  intro t i k n prior eq get state free
  let j := core.num.Usize.saturating_sub i 1#usize
  have dec : j.val = k := by simp [j,RustM3.sub_val,eq]
  obtain ⟨q,put,after⟩ := state.push (.Row n c) free
  refine ⟨j,q,dec,?_,after⟩
  rw [Scan.rows_loop,ite_eq_left (by simp [UScalar.lt_equiv,eq])]
  unfold j at dec ⊢
  simp only [lift,bind_ok,fetch,dec,get,put]

end RustM4.SourceImage.Discovery
