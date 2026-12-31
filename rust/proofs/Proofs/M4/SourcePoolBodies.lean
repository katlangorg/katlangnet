import Proofs.M4.SourcePoolNodes

/-! A family contributes arms instead of properties and output.
Under that layout, the two kinds of body edge followed by the
copier have already been counted by discovery. -/

namespace RustM4.Clauses.CopyWalk.Pool

open Aeneas.Std katlang_kernel SourceImage.Discovery

variable {g : graph.Graph} {rs : List Record} {xs : List Job} {a : graph.Algorithm}

def SplitBody (g : graph.Graph) (a : graph.Algorithm) : Prop :=
  (a.kind = .Family → a.properties.val = [] ∧
    ∀ v, g.rows.val[a.output.val]? = some v → v.val = []) ∧
  (a.kind ≠ .Family → a.arms.val = [])

theorem recorded (source : ∀ r ∈ rs, Written g r)
    {i : graph.Instance} (hit : i ∈ domain rs) :
    ∃ b, g.bodies.val[i.val]? = some b ∧ ⟨.body i,contents g b,1⟩ ∈ rs := by
  obtain ⟨j,mem,part⟩ := List.mem_flatMap.mp hit
  obtain ⟨r,old,rfl⟩ := List.mem_map.mp mem
  cases source r old with
  | body get =>
    cases List.mem_singleton.mp part
    exact ⟨_,get,old⟩
  | @row n e es =>
    have head : (expression n es e.term).head = .row n := by cases e.term <;> rfl
    rw [head] at part
    cases part

private theorem property_rows (ms : List graph.Member) :
    (ms.map (propJob g)).flatMap nodes = [] := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.map_cons,List.flatMap_cons,ih]
    simp only [propJob]
    split <;> rfl

private theorem rows (ns : List graph.Node) : (ns.map Job.row).flatMap nodes = ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [List.map_cons,List.flatMap_cons,ih]; rfl

theorem saved_rows {i : graph.Instance} {u v : alloc.vec.Vec graph.Node}
    (read : g.bodies.val[i.val]? = some a) (shape : SplitBody g a)
    (opens : g.rows.val[a.opens.val]? = some u) (outputs : g.rows.val[a.output.val]? = some v) :
    roots g i = u.val ++ v.val := by
  simp only [roots,read,contents,rowJobs,opens,outputs,Option.map_some,Option.getD_some,
    List.flatMap_append,rows]
  cases kind : a.kind
  case Family =>
    rw [(shape.1 kind).2 v outputs]
    have empty (arms : List graph.Arm) : (arms.map armJob).flatMap nodes = [] := by
      induction arms with
      | nil => rfl
      | cons a rest ih => rw [List.map_cons,List.flatMap_cons,ih]; rfl
    rw [empty]
  all_goals simp only [List.flatMap_append,property_rows,List.nil_append,rows]

theorem nested (bal : Balance rs xs) {i : graph.Instance}
    (hit : (⟨.body i,contents g a,1⟩ : Record) ∈ rs)
    (shape : SplitBody g a) : nested_bodies g a ⊆ domain rs := by
  intro j part
  apply child_body bal hit
  change Job.body j ∈ contents g a
  apply List.mem_append_right
  rcases List.mem_append.mp part with prop | arm
  · obtain ⟨m,mem,lookup⟩ := List.mem_filterMap.mp prop
    obtain ⟨p,get,rfl⟩ := Option.map_eq_some_iff.mp lookup
    have old := List.mem_map_of_mem (f := propJob g) mem
    rw [propJob,get] at old
    cases kind : a.kind
    case Family => simp [(shape.1 kind).1] at mem
    all_goals exact List.mem_append_left _ old
  by_cases family : a.kind = .Family
  · rw [family]
    exact List.mem_map.mpr (by
      obtain ⟨u,mem,rfl⟩ := List.mem_map.mp arm
      exact ⟨u,mem,rfl⟩)
  simp [shape.2 family] at arm

end RustM4.Clauses.CopyWalk.Pool
