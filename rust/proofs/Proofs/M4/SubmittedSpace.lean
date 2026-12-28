import Relations.M4.SubmissionSpace
import Proofs.M4.SubmissionSize

namespace RustM4.Host.Input

open Aeneas.Std katlang_kernel Registration

private theorem widths (xs tail : List host.Access) (ds : List host.Declaration)
    (ids : List graph.Member) (atIds : ids.map (·.val) = List.range' xs.length ds.length) :
    ids.map (widthAt (xs ++ ds.map (·.access) ++ tail)) = ds.map keyWidth := by
  let price := fun i : Nat =>
    6 + (Written.Keys.metadata (xs ++ ds.map (·.access) ++ tail)[i]?).length
  change ids.map (price ∘ UScalar.val) = _
  rw [←List.map_map,atIds]
  apply List.ext_getElem
  · simp
  intro i left right
  have lt : i < ds.length := by simpa using right
  simp [price,keyWidth,List.getElem?_append_right (show xs.length ≤ xs.length + i by omega)]
  rw [List.getElem?_append_left (by simpa using lt)]
  simp [lt]

variable {s t : host.Submission} {g u : graph.Graph} {xs : List host.Access}
  {l : host.Level} {id : Usize}

private theorem Arranged.append (ok : Arranged g xs) (cap : FitsLevel l)
    (a : graph.Algorithm) (bodies : u.bodies.val = g.bodies.val ++ [a])
    (members : u.members.val = g.members.val ++ l.declarations.val.map (property id))
    (props : a.properties.val.map (·.val) = List.range' g.members.val.length l.declarations.val.length) :
    Arranged u (xs ++ l.declarations.val.map (·.access)) := by
  refine ⟨by simp [members,ok.aligned],?_⟩
  intro tail b mem
  rw [bodies,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · rw [List.append_assoc]
    exact ok.space _ b old
  rw [ok.aligned] at props
  rw [widths _ _ _ _ props]
  exact cap

private theorem addAlgorithm {x : host.Algorithm} (ok : Arranged s.arena s.access.val)
    (cap : FitsLevel x.scope) (made : Algorithm s t id x) : Arranged t.arena t.access.val := by
  obtain ⟨ids,arms,bodies,order,_⟩ := made.body
  rw [made.access]
  refine ok.append cap _ bodies made.declarations ?_
  rcases x with ⟨key,l,b⟩
  cases b <;> exact order

private def Stored (s : host.Submission) : Prop :=
  Arranged s.arena s.access.val ∧ ∀ p ∈ s.parents.val, FitsLevel p.1

private theorem addParent {ns} (ok : Stored s) (cap : FitsLevel l)
    (made : Parent s t id l ns) : Stored t := by
  obtain ⟨out,_,ps,parents,frame,_⟩ := made
  unfold Stored
  rw [out,frame]
  refine ⟨⟨ok.1.aligned,ok.1.space⟩,?_⟩
  intro p mem
  change p ∈ t.parents.val at mem
  rw [parents,List.mem_append,List.mem_singleton] at mem
  rcases mem with old | rfl
  · exact ok.2 _ old
  exact cap

private theorem Stored.next {q} (ok : Stored s) (cap : FitsRequest q)
    (kept : Preserved s q id t) : Stored t := by
  cases q with
  | word | expression | rows =>
    unfold Stored
    rw [kept.1]
    exact ⟨⟨ok.1.aligned,ok.1.space⟩,ok.2⟩
  | patterns =>
    unfold Stored
    rw [kept.1,kept.2.1]
    exact ⟨⟨ok.1.aligned,ok.1.space⟩,ok.2⟩
  | level | named => exact addParent ok cap kept
  | builtin b =>
    obtain ⟨out,_,_,bodies⟩ := kept
    unfold Stored
    rw [out]
    refine ⟨⟨ok.1.aligned,?_⟩,ok.2⟩
    intro tail a mem
    change a ∈ t.arena.bodies.val at mem
    rw [bodies,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact ok.1.space _ _ old
    simp [native]
  | algorithm x =>
    change Algorithm s t id x at kept
    refine ⟨addAlgorithm ok.1 cap kept,?_⟩
    rw [kept.outer]
    exact ok.2

private theorem stored {qs ids} (record : Record qs ids s) (fits : FitsKeys qs) : Stored s := by
  induction record with
  | initial b =>
    exact ⟨⟨by simp [b.members,b.access],by simp [b.declarations]⟩,by simp [b.parents]⟩
  | @next qs ids s q id t _ kept ih =>
    exact (ih (fun k mem => fits k (List.mem_append_left _ mem))).next (fits q (by simp)) kept

private theorem registered {a b ps} (p : Packed g a ps u b)
    (ok : Arranged g a.val) (cap : ∀ pair ∈ ps, FitsLevel pair.1) :
    Arranged u b.val ∧ u.patterns = g.patterns ∧ u.links = g.links ∧
      ∀ x ∈ u.bodies.val, x ∈ g.bodies.val ∨ x.arms.val = [] := by
  induction p with
  | nil => exact ⟨ok,rfl,rfl,fun _ h => .inl h⟩
  | @more g a l ps v w rest u b added _ ih =>
    obtain ⟨_,i,ids,_,_,_,bodies,props,members⟩ := added.entry
    have grow : Arranged v w.val := by
      rw [added.access]
      exact ok.append (l := l) (cap _ (List.mem_cons_self ..)) _ bodies members props
    obtain ⟨endAt,patterns,links,old⟩ := ih grow (fun pair mem => cap pair (.tail _ mem))
    refine ⟨endAt,by rw [patterns,added.frame],by rw [links,added.frame],?_⟩
    intro x mem
    rcases old x mem with prev | empty
    · rw [bodies,List.mem_append,List.mem_singleton] at prev
      rcases prev with prior | rfl
      · exact .inl prior
      exact .inr rfl
    exact .inr empty

theorem Record.key_space {qs ids a} (record : Record qs ids s) (cap : Room qs)
    (fits : FitsKeys qs) (pack : Packed s.arena s.access s.parents.val g a) :
    Written.Keys.Room g (alloc.vec.Vec.deref a) := by
  have start := stored record fits
  obtain ⟨arranged,patterns,links,bodies⟩ := registered pack start.1 start.2
  have sizes := record.bounded
  unfold Room at cap
  constructor
  · intro x mem
    have h := arranged.space [] x mem
    rw [List.append_nil] at h
    have same : Written.Keys.entryCost (alloc.vec.Vec.deref a) = widthAt a.val := by
      funext i
      have eq : (alloc.vec.Vec.deref a).val = a.val := Slice.from_val _ _
      simp [Written.Keys.entryCost,widthAt,eq]
    rw [same]
    exact h
  · intro x mem
    rcases bodies x mem with old | empty
    · have := (sizes.body x old).2
      omega
    simp [empty]
  · rw [patterns]
    intro p mem
    have := sizes.group p mem
    omega
  · rw [links]
    intro x mem
    have := sizes.comparisons x mem
    omega

end RustM4.Host.Input
