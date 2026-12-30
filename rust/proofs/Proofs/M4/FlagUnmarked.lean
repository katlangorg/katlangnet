import Proofs.M4.FlagForward

/-! Count possible first visits by address. Space for a bit may be
allocated lazily. The bound also covers a table with previously set
bits and a body that was already visited. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2

def Unmarked (s : scope.Scopes) (k : Nat) :=
  ∃ bs ns : List Nat, bs.length + ns.length = k ∧
    (∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → l.reaches = false → i.val ∈ bs) ∧
    (∀ (n : graph.Node) r, s.sites.val[n.val]? = some (some r) →
      s.module_reads.val[n.val]? ≠ some true → n.val ∈ ns)

variable {s : scope.Scopes} {g : graph.Graph} {k : Nat} {i : graph.Instance}
  {l : scope.Level} {n : graph.Node} {r : scope.Occurrence} {v : Vec Bool}

theorem Routes.unmarked (ok : Routes g s) :
    Unmarked s (g.bodies.val.length + g.nodes.val.length) := by
  refine ⟨List.range g.bodies.val.length,List.range g.nodes.val.length,by simp,?_,?_⟩
  · intro j _ read _
    exact List.mem_range.mpr ((List.getElem?_eq_some_iff.mp read).choose.trans_eq ok.size)
  intro j x read _
  exact List.mem_range.mpr (ok.sites j x read).1

theorem Routes.edit (ok : Routes g s) (read : s.levels.val[i.val]? = some l)
    (b : scope.Level) (same : b.ingress = l.ingress) : Routes g (locate s i b) := by
  refine ⟨by simp [locate,RustM3.write_val,ok.size],?_,ok.sites⟩
  simp only [locate,RustM3.write_val]
  apply all_set ok.entries
  rw [same]
  exact ok.entries l (List.mem_of_getElem? read)

theorem Unmarked.unused (h : Unmarked s k) (v) : Unmarked {s with unused := v} k := h

theorem Unmarked.edit (h : Unmarked s k) (read : s.levels.val[i.val]? = some l)
    (b : scope.Level) (same : b.reaches = l.reaches) : Unmarked (locate s i b) k := by
  obtain ⟨bs,ns,size,bodies,nodes⟩ := h
  refine ⟨bs,ns,size,?_,nodes⟩
  intro j x hit clear
  by_cases eq : i = j
  · subst j
    rw [entered s b (List.getElem?_eq_some_iff.mp read).choose] at hit
    cases Option.some.inj hit
    exact bodies i l read (same.symm.trans clear)
  rw [elsewhere s b eq] at hit
  exact bodies j x hit clear

theorem Unmarked.body (h : Unmarked s k) (read : s.levels.val[i.val]? = some l)
    (fresh : l.reaches = false) :
    0 < k ∧ Unmarked (locate s i {l with reaches := true}) (k-1) := by
  obtain ⟨bs,ns,size,bodies,nodes⟩ := h
  obtain ⟨left,right,eq⟩ := List.append_of_mem (bodies i l read fresh)
  rw [eq,List.length_append,List.length_cons] at size
  refine ⟨by omega,left ++ right,ns,by rw [List.length_append]; omega,?_,nodes⟩
  intro j x hit clear
  have ne : i.val ≠ j.val := by
    intro same
    cases UScalar.eq_of_val_eq same
    rw [entered _ _ (List.getElem?_eq_some_iff.mp read).choose] at hit
    cases Option.some.inj hit
    contradiction
  rw [elsewhere _ _ (fun h => ne (congrArg (·.val) h))] at hit
  simpa [eq,Ne.symm ne] using bodies j x hit clear

theorem Unmarked.bits (h : Unmarked s k)
    (keep : ∀ i : Nat, s.module_reads.val[i]? = some true → v.val[i]? = some true) :
    Unmarked {s with module_reads := v} k := by
  obtain ⟨bs,ns,size,bodies,nodes⟩ := h
  exact ⟨bs,ns,size,bodies,fun j x hit clear =>
    nodes j x hit (fun seen => clear (keep _ seen))⟩

theorem Unmarked.node (h : Unmarked s k) (read : s.sites.val[n.val]? = some (some r))
    (fresh : s.module_reads.val[n.val]? ≠ some true)
    (keep : ∀ i : Nat, s.module_reads.val[i]? = some true → v.val[i]? = some true)
    (set : v.val[n.val]? = some true) :
    0 < k ∧ Unmarked {s with module_reads := v} (k-1) := by
  obtain ⟨bs,ns,size,bodies,nodes⟩ := h
  obtain ⟨left,right,eq⟩ := List.append_of_mem (nodes n r read fresh)
  rw [eq,List.length_append,List.length_cons] at size
  refine ⟨by omega,bs,left ++ right,by rw [List.length_append]; omega,bodies,?_⟩
  intro j x hit clear
  have ne : j.val ≠ n.val := fun same => clear (by change v.val[j.val]? = _; rwa [same])
  simpa [eq,ne] using nodes j x hit (fun seen => clear (keep _ seen))

end RustM4.FixedMiss
