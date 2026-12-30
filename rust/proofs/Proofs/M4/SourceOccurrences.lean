import Proofs.M4.SourceDistinct

/-! A family reads its own branch key. It may have pending arms.
Other written forms use only expression, row and pattern children,
all of which survive the availability filter. -/

namespace RustM4.SourceAdmission.Tracker

open Aeneas.Std katlang_kernel Written Written.Keys Structural Completion ParentGraph Admit.Walk

variable {g : graph.Graph} {s : admission.written.Shapes} {i : graph.Node} {d : Network}
    {xs : List Part} {l : Written.Keys.Labels}

private theorem storedBody {j : graph.Instance} {a : graph.Algorithm}
    (active : Active g i d) (tour : Tour d [] [.Expr i] xs)
    (done : ∀ p ∈ xs, AvailablePart g s p) (mark : Marked s l)
    (mem : preflight.Part.Body j ∈ xs) (read : g.bodies.val[j.val]? = some a)
    (user : ∀ op, a.kind ≠ .Native op) :
    Known s 1#usize a.opens ∧ Reading s j a (format l j a) := by
  have within := tour.expand _ mem (by simp)
  have ready : Scheduled g s (d.children (.Body j)) :=
    fun e he => done _ (within (List.mem_map_of_mem he))
  have here := Labels.included active tour mem
  obtain ⟨es,children,same⟩ := active.direct _ here
  have useEdge (e) (member : e ∈ es) (live : available g e.part) : AvailablePart g s e.part :=
    ready e (by rw [same]; exact List.mem_filter.mpr ⟨member,live⟩)
  have haveIt := done _ mem
  cases children with
  | body other _ _ =>
    cases Option.some.inj (other.symm.trans read)
    constructor
    · exact useEdge (bare (.Rows _ false)) (by simp [bodyEdges,contents]) rfl
    by_cases family : a.kind = .Family
    · simp only [format,family]
      exact .family family (labelValue mark (haveIt.2 _ read family))
    apply formValue mark user read haveIt
    intro e he
    apply useEdge e (by simp [bodyEdges,contents,he])
    cases kind : a.kind <;> simp [kind] at family <;> simp [payload,kind] at he
    all_goals grind [available,bare,rowEdge]

theorem occurrences {ys : List Part} (active : Active g i d)
    (tour : Tour d [] [.Expr i] xs) (done : ∀ p ∈ xs, AvailablePart g s p)
    (mark : Marked s l) (inside : ys ⊆ xs) :
    ∃ os, List.Forall₂ (Item g l) (ys.filterMap (written g)) os ∧
      List.Forall₂ (Stored g s) ((ys.filterMap (written g)).map Prod.fst) os := by
  induction ys with
  | nil => exact ⟨[],.nil,.nil⟩
  | cons p ys ih =>
    obtain ⟨os,data,kept⟩ := ih (fun {_} h => inside (List.mem_cons_of_mem _ h))
    cases get : written g p with
    | none => exact ⟨os,by simpa [get] using data,by simpa [get] using kept⟩
    | some pair =>
      obtain ⟨j,key⟩ := pair
      obtain ⟨rfl,b,read,same,user⟩ := writtenBody get
      have mem : preflight.Part.Body j ∈ xs := inside (by simp)
      obtain ⟨opens,form⟩ := storedBody active tour done mark mem read user
      let o : Occurrence := ⟨j,key,l 3#usize j,l 1#usize b.opens,format l j b⟩
      have item : Item g l (j,key) o := ⟨b,read,same,rfl⟩
      have haveIt : Stored g s j o :=
        ⟨rfl,b,read,same,labelValue mark (done _ mem).1,labelValue mark opens,form⟩
      exact ⟨o::os,by simpa [get] using List.Forall₂.cons item data,
        by simpa [get] using List.Forall₂.cons haveIt kept⟩

end RustM4.SourceAdmission.Tracker
