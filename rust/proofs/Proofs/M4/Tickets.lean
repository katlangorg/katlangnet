import Proofs.M4.Filed

/-! The queue projection erases routing data, leaving every need,
key, port number, pending job and charge untouched. It is used only
*after* the actual filter has accepted a need. This lets us reuse the
insertion lemma before the final reader graph is available. -/

namespace RustM4.Access

open Aeneas.Std katlang_kernel Ownership RustM2

def ticket (p : Port) : Port := ⟨.Trail,p.needs,.new _⟩

def tickets (f : Flow) : Flow :=
  { f with
    sets := .from (f.sets.val.map ticket) (by simp)
    levels := ⟨.new _⟩
    row_slots := .new _ }

variable {f z : Flow} {xs : List Job} {i : Slot} {p : Port}

theorem ticket_rows (f : Flow) : (tickets f).sets.val = f.sets.val.map ticket := by simp [tickets]

theorem ticket_read (get : f.sets.val[i.val]? = some p) :
    (tickets f).sets.val[i.val]? = some (ticket p) := by
  rw [ticket_rows,List.getElem?_map,get]; rfl

theorem ticket_origin {q : Port} (get : (tickets f).sets.val[i.val]? = some q) :
    ∃ p, f.sets.val[i.val]? = some p ∧ ticket p = q := by
  rw [ticket_rows,List.getElem?_map] at get
  exact Option.map_eq_some_iff.mp get

private theorem neutral (f : Flow) : Shape (tickets f) (fun _ => []) := by
  constructor
  · intro j lt
    exact (Nat.not_lt_zero _ lt).elim
  · exact fun _ e => nomatch e
  · intro j q get
    obtain ⟨a,_,rfl⟩ := ticket_origin get
    trivial
  · rintro j k ⟨q,get,hit⟩
    obtain ⟨a,_,rfl⟩ := ticket_origin (f := f) (i := j) get
    exact nomatch hit

theorem Filed.tickets_ready (h : Filed f xs) : Collecting (tickets f) (fun _ => []) xs := by
  apply Filed.collecting _ (neutral f)
  refine h.change rfl rfl rfl rfl rfl ?_ ?_
  · intro j q get
    obtain ⟨a,read,rfl⟩ := ticket_origin get
    exact .inr ⟨a,read,rfl⟩
  · intro j q read
    exact ⟨Access.ticket q,ticket_read read,rfl⟩

theorem unproject (h : Filed (tickets f) xs) : Filed f xs := by
  refine h.change rfl rfl rfl rfl rfl ?_ ?_
  · intro j q read
    exact .inr ⟨ticket q,ticket_read read,rfl⟩
  · intro j q get
    obtain ⟨a,read,rfl⟩ := ticket_origin get
    exact ⟨a,read,rfl⟩

theorem ticket_key (f : Flow) (n : Need) {k : Usize} {u : Flow}
    (read : exposure.settle.Flow.key f n = .ok (k,u)) :
    exposure.settle.Flow.key (tickets f) n = .ok (k,tickets u) ∧ u.clock = f.clock ∧
      u.accepted = f.accepted ∧ u.sets = f.sets ∧ u.work = f.work ∧ u.levels = f.levels := by
  unfold exposure.settle.Flow.key at read ⊢
  obtain ⟨o,seen,read⟩ := returned read
  simp only [show (tickets f).distinct = f.distinct from rfl,seen,bind_ok]
  cases o with
  | some =>
    cases Result.ok_injective read
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | none =>
    obtain ⟨j,count,read⟩ := returned read
    obtain ⟨⟨b,t⟩,put,read⟩ := returned read
    cases Result.ok_injective read
    rw [count,bind_ok,put,bind_ok]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem ticket_write (f : Flow) (i : Slot) (q : Port) :
    (tickets {f with sets := RustM3.write f.sets i q}).sets =
      RustM3.write (tickets f).sets i (ticket q) := by
  apply alloc.vec.Vec.ext
  rw [ticket_rows]
  simp only [RustM3.write_val,ticket_rows,List.map_set]

end RustM4.Access
