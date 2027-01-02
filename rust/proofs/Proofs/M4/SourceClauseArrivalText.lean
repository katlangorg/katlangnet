import Proofs.M4.SourceClauseArrivalLower

/-! Stability of the text test. A splice can turn a local member target
into an earlier module root. Even then it cannot manufacture a holder. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceEntering SourceAdmission SourceImage
open SourceAdmission.SourceBranches SourceImage.Imported

variable {source a g h : graph.Graph} {O : graph.Instance → Prop} {p : Nat}

def Untouched (g : graph.Graph) (O : graph.Instance → Prop) : Prop :=
  ∀ (i : graph.Instance) x, ¬O i → g.bodies.val[i.val]? = some x → Unchanged g O x

private theorem extended (old : Untouched g O) (edges : Edges g) (stay : Preserved g h)
    (bound : ∀ i, O i → i.val < g.bodies.val.length)
    (new : ∀ (i : graph.Instance) x, g.bodies.val.length ≤ i.val →
      h.bodies.val[i.val]? = some x → LocalBody g h x) : Untouched h O := by
  intro i x free place
  by_cases low : i.val < g.bodies.val.length
  · have read := List.getElem?_eq_getElem low
    cases Option.some.inj (place.symm.trans (stay.2.2.1 _ _ read))
    have same := old i _ free read
    have mem := List.getElem_mem low
    refine ⟨?_,same.direct,?_,same.arms⟩
    · intro kind v row
      have at_ := List.getElem?_eq_getElem (edges.entries _ mem).2.1
      cases Option.some.inj (row.symm.trans (stay.2.2.2.2.1 _ _ at_))
      exact same.family kind _ at_
    intro m hit y get seen b entry
    have at_ := List.getElem?_eq_getElem (edges.properties _ mem m hit)
    cases Option.some.inj (get.symm.trans (stay.2.1 _ _ at_))
    have prior := List.getElem?_eq_getElem (bound _ seen)
    cases Option.some.inj (entry.symm.trans (stay.2.2.1 _ _ prior))
    exact same.members m hit _ at_ seen _ prior
  have fresh := new i x (Nat.le_of_not_lt low) place
  refine ⟨fresh.family,fresh.direct,?_,fun _ y hit seen =>
    (Nat.not_lt_of_ge (fresh.arms y hit) (bound _ seen)).elim⟩
  intro m hit y get seen
  obtain ⟨q,at_,after⟩ := fresh.members m hit
  cases Option.some.inj (get.symm.trans at_)
  exact (Nat.not_lt_of_ge after (bound _ seen)).elim

private structure SameText (g h : graph.Graph) : Prop where
  rows : h.rows = g.rows
  members : h.members = g.members
  bodies : ∀ (i : graph.Instance) y, h.bodies.val[i.val]? = some y →
    ∃ x, g.bodies.val[i.val]? = some x ∧ y.kind = x.kind ∧ y.output = x.output ∧
      y.properties = x.properties ∧ y.arms = x.arms ∧ y.assignment = x.assignment

private theorem SameText.kept (frame : SameText g h) (old : Untouched g O) : Untouched h O := by
  intro i y outside place
  obtain ⟨x,read,kind,output,properties,arms,_⟩ := frame.bodies i y place
  have same := old i x outside read
  constructor
  · rw [kind,output,frame.rows]
    exact same.family
  · rw [kind]
    exact same.direct
  · rw [properties,frame.members]
    intro m hit v get parent b at_
    obtain ⟨w,body,_,_,_,_,eq⟩ := frame.bodies v.body b at_
    simpa only [beforeAssignment,eq] using same.members m hit v get parent w body
  rw [kind,arms]
  exact same.arms

private theorem changes {i : graph.Instance} {x y : graph.Algorithm}
    (read : g.bodies.val[i.val]? = some x) (rows : h.rows = g.rows)
    (members : h.members = g.members)
    (bodies : h.bodies.val = g.bodies.val.set i.val y)
    (same : y.kind = x.kind ∧ y.output = x.output ∧ y.properties = x.properties ∧
      y.arms = x.arms ∧ y.assignment = x.assignment) : SameText g h := by
  refine ⟨rows,members,?_⟩
  intro j z hit
  rw [bodies] at hit
  by_cases eq : i = j
  · subst j
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at hit
    cases Option.some.inj hit
    exact ⟨_,read,same⟩
  rw [List.getElem?_set_ne (fun h => eq (UScalar.eq_of_val_eq h))] at hit
  exact ⟨_,hit,rfl,rfl,rfl,rfl,rfl⟩

private theorem replace_target {id node holder} (old : Untouched g O)
    (free : LoadedRows.Unassigned g id) (edit : Replacement g h node holder id) :
    Untouched h O := by
  cases holder with
  | none =>
    obtain ⟨_,_,_,rfl,_⟩ := edit
    refine SameText.kept ?_ old
    exact ⟨rfl,rfl,fun _ _ get => ⟨_,get,rfl,rfl,rfl,rfl,rfl⟩⟩
  | some m =>
    obtain ⟨source,ms,read,rfl,set⟩ := edit
    intro i x absent get
    have same := old i x absent get
    refine ⟨same.family,same.direct,?_,same.arms⟩
    intro k hit y at_ parent b body
    change ms.val[k.val]? = some y at at_
    rw [set] at at_
    by_cases eq : m.val = k.val
    · rw [← eq,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose] at at_
      cases Option.some.inj at_
      obtain ⟨v,entry,none⟩ := free
      change g.bodies.val[id.val]? = some b at body
      cases Option.some.inj (body.symm.trans entry)
      simp [beforeAssignment,none]
    rw [List.getElem?_set_ne eq] at at_
    exact same.members k hit y at_ parent b body

theorem Trail.text (path : Trail source a g p) (old : Untouched a O)
    (bound : ∀ i, O i → i.val < a.bodies.val.length) : Untouched g O := by
  induction path with
  | @start base item n x _ first _ get _ =>
    have init := extended old first.prior first.saved bound (fun i y low hit => (first.copied i.val y low hit).1)
    refine SameText.kept ?_ init
    exact changes (y := {x with pending := false}) get rfl rfl
      (RustM3.write_val _ _ _) ⟨rfl,rfl,rfl,rfl,rfl⟩
  | spend _ _ ih => exact ih
  | words _ _ ih =>
    refine SameText.kept ?_ ih
    exact ⟨rfl,rfl,fun _ _ get => ⟨_,get,rfl,rfl,rfl,rfl,rfl⟩⟩
  | @mark _ _ _ _ unit _ edit ih =>
    obtain ⟨x,_,read,rfl,set⟩ := edit
    refine SameText.kept (changes read rfl rfl set ?_) ih
    cases unit <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | splice _ _ free edit ih => exact replace_target ih free edit
  | append path access stored read _ index fit call stay _ ih =>
    have more := (prior% SourceEnteringRested Configured.SourceEntering.Extends.size) path.keeps
    refine extended ih access.edges stay (fun i h => (bound i h).trans_le ?_)
      (fresh_append read access stored index fit call)
    exact more.2.2.2

end RustM4.Configured.SourceClauseArrival
