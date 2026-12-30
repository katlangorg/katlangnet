import Proofs.M4.ImportPostpone
import Proofs.M4.ScanBody

/-! A callback for a clause can be scheduled before its body has
been read. An encounter in a row always follows the successful
body read. The outer waiting clause keeps its original address. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel

def Address (g : graph.Graph) (o : Option modules.discover.Waiting) : Prop :=
  ∀ b, o = some b → b.body.val < g.bodies.val.length

namespace Location

open modules.discover RustM2 Loading.ScanProof

def valid (g : graph.Graph) : Task → Prop
  | .Body i c => i.val < g.bodies.val.length → Address g c.branch
  | .Row _ c | .Children _ c _ => Address g c.branch

structure Located (g : graph.Graph) (s : Scan) : Prop where
  sites : ∀ x ∈ s.sites.val, Address g x.branch
  work : HoldsCells (valid g) s.work

variable {g : graph.Graph} {s t : Scan} {i : graph.Instance} {c : modules.discover.Context}

theorem Located.add {w x} (ok : Located g s) (next : valid g x)
    (push : walk.Pending.push s.work x = .ok w) : Located g {s with work := w} :=
  ⟨ok.sites,ok.work.push next push⟩

private theorem rows {r : graph.Rows} (safe : Located g s) (atRow : Address g c.branch)
    (run : Scan.rows s g r c = .ok t) : Located g t := by
  rw [Scan.rows] at run
  obtain ⟨_,_,run⟩ := returned run
  refine row_frame (P := Located g) ?_ _ _ _ run safe
  intro n _ x w ok push
  exact ok.add (x := .Row n c) atRow push

theorem body (safe : Located g s) (atBody : valid g (.Body i c))
    (run : Scan.body s g i c = .ok t) : Located g t := by
  rw [Scan.body] at run
  obtain ⟨a,get,run⟩ := returned run
  have found := (Admit.body_iff ..).mp get
  have known := atBody (List.getElem?_eq_some_iff.mp found).choose
  obtain ⟨b,_,run⟩ := returned run
  obtain ⟨y,edit,run⟩ := returned run
  obtain ⟨d,next,run⟩ := returned run
  have after : Located g y := by
    cases b
    · rw [ite_eq_right Bool.false_ne_true] at edit
      obtain ⟨u,inner,edit⟩ := returned edit
      obtain ⟨w,outputs,properties⟩ := returned edit
      have since : c.branch = u.branch := by
        simp [modules.discover.Context.below,lift] at inner
        subst u
        rfl
      have seen := rows safe (c := u) (since ▸ known) outputs
      rw [Scan.properties,get,bind_ok] at properties
      refine member_frame (P := Located g) ?_ _ _ _ properties seen
      intro m p _ _ ctx same x w ok push
      exact ok.add (x := .Body p.body ctx) (fun _ => same ▸ known) push
    rw [ite_eq_left rfl,Scan.clauses,get,bind_ok] at edit
    refine arm_frame (P := Located g) c a.arms ?_ _ _ _ edit safe
    rintro id ctx ⟨q,branch,own⟩ x w ok push
    apply ok.add (x := .Body id ctx) _ push
    intro low b hit
    cases Option.some.inj (hit.symm.trans branch)
    exact own.elim (fun eq => by rw [eq];exact low) (fun h => known _ h)
  exact rows after (c := d) (by rw [← sibling next];exact known) run

end Location
end RustM4.SourceImage.Imported
