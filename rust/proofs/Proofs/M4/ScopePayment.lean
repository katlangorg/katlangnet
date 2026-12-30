import Proofs.M4.ScopeQueue
import Proofs.M4.WiringCount

/-! Reserve the two prelude namespaces first. A shared body never
appears twice in the order. Charge each fresh body's written
properties against its own part of the member vector. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel Host.Storage Structural

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {l o : scope.Level} {e : scope.Entry} {a : graph.Algorithm}
  {n : graph.Node} {q : graph.Expression}
  {r : scope.Occurrence} {ts jobs : Jobs}

def charged (s : scope.Scopes) (p : prelude.Prelude) :=
  p.owner.val :: p.math.val :: s.order.val.map (·.val)

def widthAt (g : graph.Graph) (i : Nat) :=
  ((g.bodies.val[i]?).map propertyCount).getD 0

structure Paid (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) : Prop where
  once : (charged s p).Nodup
  ready : ∀ i ∈ charged s p, ∃ k : graph.Instance, k.val = i ∧ hasParent s k
  bound : ∀ i ∈ charged s p, i < g.bodies.val.length
  width : s.properties.entries.val.length ≤ total (widthAt g) (charged s p)

theorem Initial.paid {base math} (start : Initial s g p base math) (data : Outer g p base math) :
    Paid g p s := by
  obtain ⟨_,_,_,_,_,_,_,_,levels⟩ := start.levels
  have left := (List.getElem?_eq_some_iff.mp data.bindings.1).choose
  have right := (List.getElem?_eq_some_iff.mp data.module.1).choose
  have apart : p.owner.val ≠ p.math.val := fun h => data.separate (UScalar.eq_of_val_eq h)
  refine ⟨by simp [charged,start.order,apart],?_,?_,?_⟩
  · intro j hit
    simp only [charged,start.order,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact ⟨p.owner,rfl,by rw [seen];simp [marker,levels,Ne.symm apart,left]⟩
    exact ⟨p.math,rfl,by rw [seen];simp [marker,levels,right]⟩
  · simp [charged,start.order,left,right]
  simpa [charged,start.order,total,widthAt,data.bindings.1,data.module.1,propertyCount]
    using start.width

theorem Paid.fresh {i : graph.Instance} (prior : Paid g p s)
    (level : s.levels.val[i.val]? = some l) (free : l.ingress = none) :
    i.val ∉ charged s p := by
  intro hit
  obtain ⟨k,eq,alive⟩ := prior.ready _ hit
  cases UScalar.eq_of_val_eq eq
  obtain ⟨_,read,occupied⟩ := alive
  cases Option.some.inj (read.symm.trans level)
  exact occupied free

theorem Paid.enter (prior : Paid g p s) (slot : Fresh g s e a l o ts)
    (done : Enrolled g p s e a l o t jobs) : Paid g p t := by
  obtain ⟨keep,here⟩ := done.retains slot
  have more : charged t p = charged s p ++ [e.body.val] := by simp [charged,done.order]
  have low := (List.getElem?_eq_some_iff.mp slot.body).choose
  refine ⟨?_,?_,?_,?_⟩
  · simp [more,List.nodup_append,prior.once]
    rintro i hit rfl
    exact prior.fresh slot.level slot.unset hit
  · intro i hit
    rw [more,List.mem_append,List.mem_singleton] at hit
    rcases hit with before|rfl
    · obtain ⟨id,eq,old⟩ := prior.ready _ before
      exact ⟨id,eq,keep.levels _ old⟩
    exact ⟨e.body,rfl,here⟩
  · intro j hit
    rw [more,List.mem_append,List.mem_singleton] at hit
    rcases hit with before|rfl
    · exact prior.bound _ before
    exact low
  have cost : widthAt g e.body.val = a.properties.val.length := by
    simp [widthAt,slot.body,propertyCount]
  rw [more,show total (widthAt g) (charged s p ++ [e.body.val]) =
      total (widthAt g) (charged s p) + a.properties.val.length by simp [total,cost]]
  exact done.width.trans (Nat.add_le_add_right prior.width _)

private theorem Paid.attach (ih : Paid g p s) (vacant : s.sites.val[n.val]? = some none)
    (here : s.levels.val[r.owner.val]? = some l) (record : Attached s n r l t) : Paid g p t := by
  have keep := record.retains vacant here
  have same : charged t p = charged s p := by rw [charged,record.order];rfl
  refine ⟨by rw [same];exact ih.once,?_,by rw [same];exact ih.bound,?_⟩
  · intro i hit
    rw [same] at hit
    obtain ⟨id,eq,old⟩ := ih.ready _ hit
    exact ⟨id,eq,keep.levels _ old⟩
  rw [same,record.properties]
  exact ih.width

theorem Prefix.paid {xs ys} (path : Prefix g p s xs t ys) (start : Paid g p s) :
    Paid g p t := by
  induction path with
  | refl => exact start
  | next _ step ih =>
    cases step with
    | shared | present | last | child => exact ih
    | openLevel slot _ registered => exact ih.enter slot registered
    | occurrence _ vacant here _ record =>
      exact ih.attach vacant here record

end RustM4.Ownership
