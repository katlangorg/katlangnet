import Relations.M4.FixedMiss
import Proofs.M4.Index
import Proofs.M4.Priority

/-! The index used by the MOD-10 owner check. This proof follows the
actual detection scan, including duplicate occurrences, ignored open
targets and the preservation of all other owners' entries. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel «structure» RustM2

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts}
variable {id : graph.Instance} {n : graph.Node} {ns : List graph.Node}
variable {it : Iter graph.Node}

private theorem add_key (valid : Ownership.Aligned f.candidates) (owner : graph.Instance)
    (key : graph.Name) (room : f.candidates.entries.val.length < Usize.max) :
    ∃ b t, scope.Index.insert f.candidates owner key () = .ok (b,t) ∧
      Ownership.Aligned t ∧ t.entries.val.length ≤ f.candidates.entries.val.length + 1 ∧
      ∀ i k, Ownership.Entry t i k () ↔
        Ownership.Entry f.candidates i k () ∨ i = owner ∧ k = key := by
  obtain ⟨b,t,put,ok,fresh,table⟩ := Ownership.insert valid owner key () room
  refine ⟨b,t,put,ok,?_⟩
  cases b
  · change t = f.candidates at table
    subst t
    have old : Ownership.Entry f.candidates owner key () := by
      by_contra absent
      exact Bool.false_ne_true (fresh.mpr fun ⟨u,entry⟩ => absent (by cases u; exact entry))
    refine ⟨by omega,fun i k => ?_⟩
    constructor
    · exact Or.inl
    rintro (e|⟨rfl,rfl⟩)
    · exact e
    exact old
  obtain ⟨len,reads⟩ := table
  exact ⟨by simp [len],fun i k => by simpa using reads i k ()⟩

private theorem scan_one {it' : Iter graph.Node} {e : graph.Expression}
    (read : g.nodes.val[n.val]? = some e)
    (next : core.slice.iter.IteratorSliceIter.next it = .ok (some n,it'))
    (valid : Ownership.Aligned f.candidates)
    (room : f.candidates.entries.val.length < Usize.max) (s : scope.Scopes) (id : graph.Instance) :
    ∃ t, Facts.collect_candidates_loop it f g s id =
        Facts.collect_candidates_loop it' {f with candidates := t} g s id ∧
      Ownership.Aligned t ∧ t.entries.val.length ≤ f.candidates.entries.val.length + 1 ∧
      ∀ i k, Ownership.Entry t i k () ↔
        Ownership.Entry f.candidates i k () ∨ i = id ∧ Candidate g s n k := by
  have skip (eq : Facts.collect_candidates_loop it f g s id =
      Facts.collect_candidates_loop it' f g s id) (no : ∀ k, ¬ Candidate g s n k) :
      ∃ t, Facts.collect_candidates_loop it f g s id =
          Facts.collect_candidates_loop it' {f with candidates := t} g s id ∧
        Ownership.Aligned t ∧ t.entries.val.length ≤ f.candidates.entries.val.length + 1 ∧
        ∀ i k, Ownership.Entry t i k () ↔
          Ownership.Entry f.candidates i k () ∨ i = id ∧ Candidate g s n k :=
    ⟨f.candidates,eq,valid,by omega,by simp [no]⟩
  have found := (Admit.expr_iff ..).mpr read
  cases kind : e.term with
  | Read key =>
    cases pos : s.sites.val[n.val]? with
    | none => exact skip (by
        rw [Facts.collect_candidates_loop]
        simp [next,found,kind,scope.Scopes.site,fetch,pos]) (by simp [Candidate,read,pos])
    | some opt =>
      cases opt with
      | none => exact skip (by
          rw [Facts.collect_candidates_loop]
          simp [next,found,kind,scope.Scopes.site,fetch,pos]) (by simp [Candidate,read,pos])
      | some atN =>
        cases opened : atN.in_open with
        | true =>
          exact skip (by
            rw [Facts.collect_candidates_loop]
            simp [next,found,kind,scope.Scopes.site,fetch,pos,opened])
            (by simp [Candidate,read,pos,opened])
        | false =>
          obtain ⟨b,t,put,ok,bound,entries⟩ := add_key valid id key room
          refine ⟨t,?_,ok,bound,?_⟩
          · rw [Facts.collect_candidates_loop]
            simp [next,found,kind,scope.Scopes.site,fetch,pos,opened,put]
          intro i k
          rw [entries]
          by_cases same : k = key
          · simp [Candidate,read,kind,pos,opened,same]
          simp [Candidate,read,kind,pos,opened,same,Ne.symm same]
  | _ =>
    apply skip
    · rw [Facts.collect_candidates_loop]
      simp [next,found,kind]
    simp [Candidate,read,kind]

private theorem scan (rest : Rest it ns)
    (stored : ∀ n : graph.Node, n ∈ ns → ∃ e, g.nodes.val[n.val]? = some e)
    (valid : Ownership.Aligned f.candidates)
    (room : f.candidates.entries.val.length + ns.length ≤ Usize.max) (s : scope.Scopes) (id : graph.Instance) :
    ∃ t, Facts.collect_candidates_loop it f g s id = .ok {f with candidates := t} ∧
      Ownership.Aligned t ∧ t.entries.val.length ≤ f.candidates.entries.val.length + ns.length ∧
      ∀ i k, Ownership.Entry t i k () ↔ Ownership.Entry f.candidates i k () ∨
        i = id ∧ ∃ n ∈ ns, Candidate g s n k := by
  induction ns generalizing it f with
  | nil =>
    refine ⟨f.candidates,?_,valid,by simp,by simp⟩
    rw [Facts.collect_candidates_loop]
    simp [exhausted rest]
  | cons n ns ih =>
    obtain ⟨it',next,tail⟩ := more rest
    obtain ⟨e,read⟩ := stored n (by simp)
    simp only [List.length_cons] at room
    obtain ⟨u,run,ok,bound,entries⟩ := scan_one read next valid (by omega) s id
    obtain ⟨t,ended,good,limit,out⟩ := ih (f := {f with candidates := u}) tail
      (fun p mem => stored p (List.mem_cons_of_mem _ mem)) ok (by dsimp only; omega)
    change t.entries.val.length ≤ u.entries.val.length + ns.length at limit
    refine ⟨t,run.trans ended,good,by simp only [List.length_cons]; omega,?_⟩
    intro i k
    rw [out]
    by_cases h : i = id <;> simp [entries,h,or_assoc]

/-- Every slot added by this phase comes from a read in these rows.
The same input and output facts are used by the resolution authority. -/
theorem candidates {level : scope.Level} (slot : s.levels.val[id.val]? = some level)
    (stored : ∀ n : graph.Node, n ∈ level.occurrences.val → ∃ e, g.nodes.val[n.val]? = some e)
    (valid : Ownership.Aligned f.candidates)
    (room : f.candidates.entries.val.length + level.occurrences.val.length ≤ Usize.max) :
    ∃ t, Facts.collect_candidates f g s id = .ok {f with candidates := t} ∧
      Ownership.Aligned t ∧ t.entries.val.length ≤
        f.candidates.entries.val.length + level.occurrences.val.length ∧
      ∀ i k, Ownership.Entry t i k () ↔ Ownership.Entry f.candidates i k () ∨
        i = id ∧ ∃ n ∈ level.occurrences.val, Candidate g s n k := by
  have rest : Rest ⟨alloc.vec.Vec.deref level.occurrences,0⟩ level.occurrences.val := by simp [Rest]
  simpa [Facts.collect_candidates,scope.Scopes.level,fetch,slot,core.slice.Slice.iter]
    using scan rest stored valid room s id

end RustM4.FixedMiss
