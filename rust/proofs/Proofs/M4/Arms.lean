import Relations.M4.Families
import Proofs.M4.Edits
import Proofs.M4.RebasedNodes

/-! The loop has one write to the branch's kind and one append to
the container. An arm may recur in this calculation. No distinctness
of the incoming branches is needed to show that all are marked. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

variable {r : lower.Region} {g : graph.Graph} {id : graph.Instance}
  {a : graph.Algorithm} {cs : List raw.Clause}

def mark (r : lower.Region) (cs : List raw.Clause) (i : graph.Instance)
    (a : graph.Algorithm) : graph.Algorithm :=
  if i.val ∈ targets r cs then {a with kind := .Branch} else a

private theorem next_mark {c : raw.Clause} {b : graph.Arm} (old : WrittenArm r c b)
    (i : graph.Instance) (a : graph.Algorithm) (cs : List raw.Clause) :
    mark r (c::cs) i a = mark r cs i (if i = b.body then {a with kind := .Branch} else a) := by
  by_cases hit : i = b.body
  · subst i
    simp [targets,mark,old.1]
  · have ne : i.val ≠ r.bodies.val + c.body.val :=
      fun h => hit (UScalar.eq_of_val_eq (h.trans old.1.symm))
    simp [mark,targets,ne,hit]

private theorem earlier {c : raw.Clause} {b : graph.Arm} (old : WrittenArm r c b)
    (lt : r.bodies.val + c.body.val < id.val) : b.body ≠ id := by
  intro eq
  rw [←eq,old.1] at lt
  omega

structure Assembled (r : lower.Region) (g : graph.Graph) (id : graph.Instance)
    (a : graph.Algorithm) (cs : List raw.Clause) (u : graph.Graph) : Prop where
  frame : u = {g with bodies := u.bodies}
  size : u.bodies.val.length = g.bodies.val.length
  root : ∃ v bs, u.bodies.val[id.val]? = some {a with arms := v} ∧
    v.val = a.arms.val ++ bs ∧ List.Forall₂ (WrittenArm r) cs bs
  prior : ∀ (i : graph.Instance) x, g.bodies.val[i.val]? = some x → i ≠ id →
    u.bodies.val[i.val]? = some (mark r cs i x)

theorem assemble {it : Iter raw.Clause} (tail : Rest it cs)
    (read : g.bodies.val[id.val]? = some a) (ok : Addresses r id.val cs)
    (room : a.arms.val.length + cs.length ≤ Usize.max) :
    ∃ u, lower.Region.family_loop it r g id = .ok u ∧ Assembled r g id a cs u := by
  induction cs generalizing it g a with
  | nil =>
    rw [lower.Region.family_loop,exhausted tail,bind_ok]
    exact ⟨g,rfl,rfl,rfl,⟨a.arms,[],read,by simp,.nil⟩,by simp [mark,targets];intros;assumption⟩
  | cons c cs ih =>
    obtain ⟨j,get,rest⟩ := RustM2.more tail
    have fit := ok c (by simp)
    have bound := (List.getElem?_eq_some_iff.mp read).choose
    have upper := bound.trans_le g.bodies.property
    obtain ⟨b,step,record⟩ := arm_total r c ⟨fit.1.le.trans upper.le,fit.2⟩
    have low : b.body.val < g.bodies.val.length := by rw [record.1];exact fit.1.trans bound
    let x := g.bodies.val[b.body.val]
    have xAt : g.bodies.val[b.body.val]? = some x := List.getElem?_eq_getElem low
    let branch := {x with kind := graph.Definition.Branch}
    let h := put g b.body branch
    have ne := earlier record fit.1
    have old : h.bodies.val[id.val]? = some a := (put_other _ ne.symm _).trans read
    rw [List.length_cons] at room
    obtain ⟨v,push,eq⟩ := RustM2.push a.arms b (by omega)
    let added := {a with arms := v}
    let k := put h id added
    have held : k.bodies.val[id.val]? = some added := put_self old added
    obtain ⟨u,run,final⟩ := ih rest held (fun _ m => ok _ (List.mem_cons_of_mem _ m))
      (by simp [added,eq];omega)
    refine ⟨u,?_,?_,?_,?_,?_⟩
    · rw [lower.Region.family_loop,get,bind_ok]
      simp [step,edit xAt]
      rw [edit old,bind_ok]
      simpa [push] using run
    · rw [final.frame]
      rfl
    · exact final.size.trans ((put_length _ _ _).trans (put_length _ _ _))
    · obtain ⟨w,bs,seen,same,agree⟩ := final.root
      exact ⟨w,b::bs,seen,by simp [same,added,eq],.cons record agree⟩
    · intro i z atI distinct
      have atH : h.bodies.val[i.val]? =
          some (if i = b.body then {z with kind := .Branch} else z) := by
        by_cases hit : i = b.body
        · subst i
          cases Option.some.inj (atI.symm.trans xAt)
          exact (put_self xAt branch).trans (by simp [branch])
        · rw [ite_eq_right hit]
          exact (put_other g hit branch).trans atI
      have atK := (put_other h distinct added).trans atH
      rw [next_mark record]
      exact final.prior _ _ atK distinct

theorem outside (ok : Addresses r id.val cs) {bs} (pairs : List.Forall₂ (WrittenArm r) cs bs) :
    ∀ b ∈ bs, b.body ≠ id := by
  induction pairs with
  | nil => simp
  | cons first _ ih =>
    intro b mem
    rcases List.mem_cons.mp mem with rfl|prior
    · exact earlier first (ok _ (by simp)).1
    exact ih (fun _ m => ok _ (List.mem_cons_of_mem _ m)) b prior

end RustM4.Lowering
