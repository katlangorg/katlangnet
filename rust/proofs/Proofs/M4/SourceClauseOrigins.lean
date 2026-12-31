import Proofs.M4.Index
import Proofs.Write

/-! An operation records where its copies come from in two indexes. The
first origin of a copy is final, and the newest copy of a written
expression wins. Pairs may repeat and copies may share an origin, so a
pair adds at most one entry to each index and may add none. Every step
reads the tables that the step before it left. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2 materialization.copy

/-- A new key takes the next entry. The class of a known key has an entry
already, and the write under it keeps the size. -/
private theorem replaced {α : Type} {t : scope.Index α} (h : Ownership.Aligned t)
    (a b : Usize) (x : α) (room : t.entries.val.length < Usize.max) :
    ∃ u, scope.Index.replace t a b x = .ok u ∧ Ownership.Aligned u ∧
      u.entries.val.length ≤ t.entries.val.length + 1 := by
  obtain ⟨k,pack,_,_⟩ := Ownership.pair a b
  obtain ⟨i,fresh,keys,run,ok,read,law⟩ := RustM3.Names.intern h.keys k (by rwa [h.size])
  change ∃ u, Aeneas.Std.bind (scope.pair a b) _ = .ok u ∧ _
  rw [pack,bind_ok,run,bind_ok]
  cases fresh with
  | true =>
    obtain ⟨v,push,eq⟩ := RustM2.push t.entries x room
    refine ⟨⟨keys,v⟩,?_,⟨ok,by simp [law.2.2,eq,h.size]⟩,by simp [eq]⟩
    change Aeneas.Std.bind (alloc.vec.Vec.push t.entries x) _ = _
    rw [push,bind_ok]
  | false =>
    obtain rfl : keys = t.keys := law
    have low := (List.getElem?_eq_some_iff.mp read).choose
    rw [h.size] at low
    refine ⟨⟨t.keys,RustM3.write t.entries i x⟩,?_,
      ⟨h.keys,by simp [RustM3.write_val,h.size]⟩,by simp [RustM3.write_val]⟩
    change Aeneas.Std.bind (.ok _) _ = _
    rw [bind_ok]
    change Aeneas.Std.bind
      (core.slice.Slice.get_mut _ (alloc.vec.Vec.deref_mut t.entries).1 i) _ = _
    rw [RustM3.update,bind_ok,List.getElem?_eq_getElem low]
    rfl

/-- The unread pairs bound what the rest of the loop can add. -/
private theorem recorded {ps : List (graph.Node × graph.Node)}
    {it : Iter (graph.Node × graph.Node)} {s l : scope.Index graph.Node} (rest : Rest it ps)
    (sources : Ownership.Aligned s) (latest : Ownership.Aligned l)
    (sourceRoom : s.entries.val.length + ps.length ≤ Usize.max)
    (latestRoom : l.entries.val.length + ps.length ≤ Usize.max) :
    ∃ z, Origins.record_loop it ⟨s,l⟩ = .ok z ∧
      Ownership.Aligned z.sources ∧ Ownership.Aligned z.latest ∧
      z.sources.entries.val.length ≤ s.entries.val.length + ps.length ∧
      z.latest.entries.val.length ≤ l.entries.val.length + ps.length := by
  induction ps generalizing it s l with
  | nil =>
    refine ⟨⟨s,l⟩,?_,sources,latest,le_rfl,le_rfl⟩
    rw [Origins.record_loop,exhausted rest,bind_ok]
    rfl
  | cons p ps ih =>
    obtain ⟨copy,origin⟩ := p
    rw [List.length_cons] at sourceRoom latestRoom ⊢
    obtain ⟨next,get,rest⟩ := more rest
    obtain ⟨source,written⟩ : ∃ n, Origins.written ⟨s,l⟩ origin = .ok n := by
      obtain ⟨found,look,_⟩ := Ownership.indexed sources origin 0#usize
      refine ⟨found.getD origin,?_⟩
      change Aeneas.Std.bind (scope.Index.get s origin 0#usize) _ = _
      rw [look,bind_ok]
      cases found <;> rfl
    obtain ⟨fresh,s',insert,first,_,grown⟩ :=
      Ownership.insert sources copy 0#usize source (by omega)
    have size : s'.entries.val.length ≤ s.entries.val.length + 1 := by
      split at grown <;> simp [grown]
    obtain ⟨l',replace,newest,limit⟩ := replaced latest source 0#usize copy (by omega)
    obtain ⟨z,run,left,right,few,small⟩ := ih rest first newest (by omega) (by omega)
    refine ⟨z,?_,left,right,by omega,by omega⟩
    rw [Origins.record_loop,get,bind_ok]
    change Aeneas.Std.bind (Origins.written ⟨s,l⟩ origin) _ = _
    rw [written,bind_ok]
    change Aeneas.Std.bind (scope.Index.insert s copy 0#usize source) _ = _
    rw [insert,bind_ok]
    change Aeneas.Std.bind (scope.Index.replace l source 0#usize copy) _ = _
    rwa [replace,bind_ok]

/-- `record` returns for any two aligned indexes with room for the pairs.
Both stay aligned and grow by at most one entry per pair. -/
theorem source_clause_origins {o : Origins} (ps : Slice (graph.Node × graph.Node))
    (sources : Ownership.Aligned o.sources) (latest : Ownership.Aligned o.latest)
    (sourceRoom : o.sources.entries.val.length + ps.val.length ≤ Usize.max)
    (latestRoom : o.latest.entries.val.length + ps.val.length ≤ Usize.max) :
    ∃ z, Origins.record o ps = .ok z ∧
      Ownership.Aligned z.sources ∧ Ownership.Aligned z.latest ∧
      z.sources.entries.val.length ≤ o.sources.entries.val.length + ps.val.length ∧
      z.latest.entries.val.length ≤ o.latest.entries.val.length + ps.val.length := by
  obtain ⟨z,run,bounds⟩ := recorded (rest_start ps) sources latest sourceRoom latestRoom
  refine ⟨z,?_,bounds⟩
  change Aeneas.Std.bind (.ok _) _ = _
  rwa [bind_ok]

end RustM4.Clauses
