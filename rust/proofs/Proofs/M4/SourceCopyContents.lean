import Proofs.M4.Iteration

/-! Once both row lists of a body are scheduled, its copy asks for the
bodies that it declares. The answer holds the bodies of the properties
and then those of the arms, each in written order, for a body of any
kind. An entry that occurs twice is listed twice. The premise that every
member has a record keeps the filter in the statement from dropping one.
Nothing here says that the bodies differ or that a copy of one exists. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel RustM2

namespace SourceCopyContents

private theorem body_read {g : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
    (read : g.bodies.val[i.val]? = some a) : graph.Graph.body g i = .ok a := by
  unfold graph.Graph.body
  simp only [fetch,deref_val,read,bind_ok]

private theorem property_read {g : graph.Graph} {m : graph.Member} {p : graph.Property}
    (read : g.members.val[m.val]? = some p) : graph.Graph.property g m = .ok p := by
  unfold graph.Graph.property
  simp only [fetch,deref_val,read,bind_ok]

/-- A scan starts with every entry of its vector unread. -/
private theorem scan {α : Type} (v : Vec α) :
    ∃ it, core.slice.Slice.iter (alloc.vec.Vec.deref v) = .ok it ∧ Rest it v.val :=
  ⟨_,rfl,by simpa only [deref_val] using rest_start (alloc.vec.Vec.deref v)⟩

/-- Each member still to be read adds the body of its record. -/
private theorem members_listed {g : graph.Graph} {it : Iter graph.Member}
    {ms : List graph.Member} (tail : Rest it ms)
    (members : ∀ m ∈ ms, ∃ p, g.members.val[m.val]? = some p) (v : Vec graph.Instance)
    (room : v.val.length + ms.length ≤ Usize.max) :
    ∃ w, materialization.copy.contents_loop0 it g v = .ok w ∧
      w.val = v.val ++ ms.filterMap fun m => g.members.val[m.val]?.map (·.body) := by
  induction ms generalizing it v with
  | nil =>
    rw [materialization.copy.contents_loop0,exhausted tail,bind_ok]
    exact ⟨v,rfl,by simp⟩
  | cons m ms ih =>
    obtain ⟨j,step,next⟩ := more tail
    obtain ⟨p,read⟩ := members m List.mem_cons_self
    simp only [List.length_cons] at room
    obtain ⟨v',pushed,grown⟩ := push v p.body (by omega)
    obtain ⟨w,run,eq⟩ := ih next (fun k h => members k (List.mem_cons_of_mem m h)) v'
      (by simp [grown]; omega)
    rw [materialization.copy.contents_loop0,step,bind_ok]
    exact ⟨w,by simpa [property_read read,pushed] using run,by simp [eq,grown,read]⟩

/-- An arm holds its own body, so this scan reads no record. -/
private theorem arms_listed {it : Iter graph.Arm} {us : List graph.Arm} (tail : Rest it us)
    (v : Vec graph.Instance) (room : v.val.length + us.length ≤ Usize.max) :
    ∃ w, materialization.copy.contents_loop1 it v = .ok w ∧
      w.val = v.val ++ us.map (·.body) := by
  induction us generalizing it v with
  | nil =>
    rw [materialization.copy.contents_loop1,exhausted tail,bind_ok]
    exact ⟨v,rfl,by simp⟩
  | cons u us ih =>
    obtain ⟨j,step,next⟩ := more tail
    simp only [List.length_cons] at room
    obtain ⟨v',pushed,grown⟩ := push v u.body (by omega)
    obtain ⟨w,run,eq⟩ := ih next v' (by simp [grown]; omega)
    rw [materialization.copy.contents_loop1,step,bind_ok]
    exact ⟨w,by simpa [pushed] using run,by simp [eq,grown]⟩

end SourceCopyContents

open SourceCopyContents in
theorem source_copy_contents {g : graph.Graph} {i : graph.Instance} {a : graph.Algorithm}
    (read : g.bodies.val[i.val]? = some a)
    (members : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p)
    (space : a.properties.val.length + a.arms.val.length ≤ Usize.max) :
    ∃ children, materialization.copy.contents g i = .ok children ∧
      children.val =
        (a.properties.val.filterMap fun m => g.members.val[m.val]?.map (·.body)) ++
        a.arms.val.map (·.body) := by
  obtain ⟨ps,named,all⟩ := scan a.properties
  obtain ⟨us,branches,rest⟩ := scan a.arms
  obtain ⟨found,first,listed⟩ :=
    members_listed all members (alloc.vec.Vec.new graph.Instance) (by simp)
  have fewer := List.length_filterMap_le
    (fun m => g.members.val[m.val]?.map (·.body)) a.properties.val
  rw [new_val,List.nil_append] at listed
  obtain ⟨children,second,eq⟩ := arms_listed rest found (by rw [listed]; omega)
  refine ⟨children,?_,by rw [eq,listed]⟩
  unfold materialization.copy.contents
  simp only [body_read read,named,first,branches,second,bind_ok]

end RustM4.Clauses
