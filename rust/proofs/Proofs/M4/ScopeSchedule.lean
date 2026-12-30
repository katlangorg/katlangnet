import Proofs.M4.ScopeOwners

/-! Ordinary rows and the right side of a deconstruction have
the same lexical owner. Each value still uses its own row address.
Clause arms keep the family as container and its parent as owner. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel Host.Storage Structural

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {l o : scope.Level} {e : scope.Entry} {a : graph.Algorithm}
  {n : graph.Node} {q : graph.Expression}
  {r : scope.Occurrence} {ts jobs : Jobs}

private theorem item (links : Edges g) {row xs} (read : containsRows g row xs) :
    ∀ x ∈ xs, x.val < g.nodes.val.length := by
  obtain ⟨_,get,rfl⟩ := read
  exact links.rows _ (List.mem_of_getElem? get)

private theorem consecutive {owner i xs rows} (placed : Consecutive owner i xs rows) :
    ∀ r ∈ rows, r.value ∈ xs := by
  induction placed with
  | endAt => simp
  | next _ ih =>
    intro r mem
    rcases List.mem_cons.mp mem with rfl|hit
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih _ hit)

private theorem woven (links : Edges g) {owner nodes ms i j rows k}
    (write : Woven g owner nodes ms i j rows) (out : containsRows g k nodes) :
    ∀ r ∈ rows, r.value.val < g.nodes.val.length := by
  induction write with
  | nil => simp
  | skip _ _ _ _ ih => exact ih
  | holder _ _ _ values part _ ih =>
    intro r hit
    simp only [List.mem_append] at hit
    rcases hit with (first|rhs)|last
    · exact item links out _ (List.mem_of_mem_drop
        (List.mem_of_mem_take (consecutive part _ first)))
    · obtain ⟨_,mem,rfl⟩ := List.mem_map.mp rhs
      exact item links values _ mem
    exact ih _ last

theorem written_nodes (links : Edges g) {owner rows} (write : Written g owner rows) :
    ∀ r ∈ rows, r.value.val < g.nodes.val.length := by
  obtain ⟨_,_,_,_,_,_,out,early,late,rfl⟩ := write
  intro r mem
  rcases List.mem_append.mp mem with left|right
  · exact woven links early out _ left
  exact item links out _ (List.mem_of_mem_drop (consecutive late _ right))

private theorem property (links : Edges g) {id m task}
    (owner : hasParent s id) (get : propertyTask g id m = some task) : Anchored g s task := by
  unfold propertyTask at get
  obtain ⟨_,_,get⟩ := Option.bind_eq_some_iff.mp get
  obtain ⟨_,body,get⟩ := Option.bind_eq_some_iff.mp get
  split at get
  · contradiction
  cases Option.some.inj get
  have fields := links.entries _ (List.mem_of_getElem? body)
  exact ⟨(List.getElem?_eq_some_iff.mp body).choose,fields.2.2.1,owner,trivial⟩

theorem assigned_tasks (links : Edges g) {rows}
    (get : g.bodies.val[e.body.val]? = some a)
    (write : Written g e.body rows) (picked : adopted g e rows a jobs)
    (owner : hasParent s e.body) (parent : hasParent s e.parent) :
    ∀ x ∈ jobs, Anchored g s x := by
  intro task mem
  unfold adopted at picked
  split at picked
  · obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
    have low := (List.getElem?_eq_some_iff.mp atI).choose
    rw [picked.1] at low
    have high := lt_of_lt_of_le low a.arms.property
    let j := Usize.ofNatCore i (by simp [Usize.max,Usize.numBits] at high ⊢; omega)
    have read := picked.2 j _ (List.getElem?_eq_getElem low)
    cases Option.some.inj (read.symm.trans atI)
    have arm := (links.entries _ (List.mem_of_getElem? get)).2.2.2.2.2 _ (List.getElem_mem low)
    exact ⟨arm.1,arm.2,parent,owner⟩
  obtain ⟨_,targets,rfl⟩ := picked
  simp only [orderTasks,List.mem_append] at mem
  rcases mem with (opened|member)|out
  · obtain ⟨_,hit,rfl⟩ := List.mem_map.mp opened
    exact ⟨item links targets _ hit,owner⟩
  · obtain ⟨_,_,call⟩ := List.mem_filterMap.mp member
    exact property links owner call
  obtain ⟨_,hit,rfl⟩ := List.mem_map.mp out
  exact ⟨written_nodes links write _ hit,owner⟩

end RustM4.Ownership
