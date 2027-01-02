import Proofs.M4.SourceClauseArrivalAnalysis

/-! Initial scope entries and charges passed through both publications. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel Ownership SourceEntering SourceAdmission

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {l : Loaded} {a : Analysis}

/-- Ingress at the first scope build of a clause requires ingress at its family. -/
def FamilySeats (l : Loaded) : Prop :=
  ∀ s, scope.build l.program l.prelude l.root = .ok s →
    ∀ (i : graph.Instance) x, l.program.bodies.val[i.val]? = some x → x.kind = .Family →
      ∀ arm ∈ x.arms.val, hasParent s arm.body → hasParent s i

private theorem Analyzed.original_body (p : Analyzed l a) {i : graph.Instance} {y}
    (read : a.program.bodies.val[i.val]? = some y) :
    ∃ x, l.program.bodies.val[i.val]? = some x ∧
      Access.Placement.retained y = Access.Placement.retained x := by
  have fields := congrArg (·[i.val]?) p.same.fields
  simp only [List.getElem?_map,read,Option.map_some] at fields
  obtain ⟨x,hit,eq⟩ := Option.map_eq_some_iff.mp fields.symm
  exact ⟨x,hit,eq.symm⟩

theorem Analyzed.text (p : Analyzed l a) (seats : FamilySeats l) :
    Untouched a.program (hasParent a.scopes) := by
  intro i y outside place
  obtain ⟨x,get,eq⟩ := p.original_body place
  obtain ⟨_,at_,kind,_,paid⟩ := p.cost.body i x get
  cases Option.some.inj (at_.symm.trans place)
  have change := (kind outside).1
  obtain ⟨⟨w,here,blank⟩,_,direct⟩ := SourceRecording.loaded_empty p.input
  have plain := direct x (List.mem_of_getElem? get)
  refine ⟨?_,by rw [change]; exact plain.2,?_,?_⟩
  · intro fam v row
    have le := paid.width
    rw [plain.1 (change.symm.trans fam)] at le
    simp only [rowWidth,row,here,Option.map_some,Option.getD_some,blank,List.length_nil] at le
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero le)
  · intro m _ z _ parent b body
    obtain ⟨v,entry,same⟩ := p.original_body body
    have tag : b.assignment = v.assignment := (congrArg (·.assignment) same :)
    unfold beforeAssignment
    rw [tag]
    split
    · rename_i n mark
      exact (p.free z.body parent ⟨n,by rw [entry]; exact mark⟩).elim
    rfl
  intro fam
  have arms : y.arms = x.arms := (congrArg (·.arms) eq :)
  rw [arms]
  obtain ⟨s,start,same⟩ := p.original
  exact fun arm hit used => outside ((same i).mpr (seats s start i x get
    (change.symm.trans fam) arm hit ((same _).mp used)))

private theorem Analyzed.holder (p : Analyzed l a) (m) :
    fromHolder a.program m ≤ fromHolder l.program m := by
  unfold fromHolder
  rw [p.same.members]
  cases l.program.members.val[m.val]? with
  | none => exact le_rfl
  | some z =>
    simp only
    cases place : a.program.bodies.val[z.body.val]? with
    | none => exact Nat.zero_le _
    | some y =>
      obtain ⟨x,entry,same⟩ := p.original_body place
      obtain ⟨_,hit,_,_,paid⟩ := p.cost.body _ _ entry
      cases Option.some.inj (hit.symm.trans place)
      have tag : y.assignment = x.assignment := (congrArg (·.assignment) same :)
      have mark : beforeAssignment y = beforeAssignment x := by simp only [beforeAssignment,tag]
      simp only [entry,mark]
      split <;> first | exact paid.width | exact Nat.zero_le _

private theorem compare_total {α : Type} {xs ys : List α} {f k : α → Nat}
    (len : xs.length = ys.length)
    (each : ∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → f x ≤ k y) :
    total f xs ≤ total k ys := by
  induction xs generalizing ys with
  | nil => simp [total]
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [total,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (each 0 _ _ rfl rfl) (ih (Nat.succ.inj len)
        (fun i => each (i + 1)))

theorem Analyzed.price (p : Analyzed l a) :
    Ownership.total (bodyCost a.program) a.program.bodies.val ≤ 301989888 := by
  refine le_trans (compare_total ?_ ?_) (initial_total p.input)
  · simpa only [List.length_map] using congrArg List.length p.same.fields
  intro j y x get at_
  obtain ⟨i,rfl⟩ := Lowering.address
    ((List.getElem?_eq_some_iff.mp get).choose.trans_le a.program.bodies.property)
  obtain ⟨z,hit,eq⟩ := p.original_body (i := i) get
  cases Option.some.inj (hit.symm.trans at_)
  obtain ⟨_,place,_,left,right⟩ := p.cost.body i x at_
  cases Option.some.inj (place.symm.trans get)
  have props : y.properties = x.properties := (congrArg (·.properties) eq :)
  have arms : y.arms = x.arms := (congrArg (·.arms) eq :)
  unfold bodyCost rowCount
  rw [props,arms]
  have smaller : total (fromHolder a.program) x.properties.val ≤
      total (fromHolder l.program) x.properties.val := List.sum_le_sum fun m _ => p.holder m
  have := left.width
  have := right.width
  omega

end RustM4.Configured.SourceClauseArrival
