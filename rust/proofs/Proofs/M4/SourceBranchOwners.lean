import Proofs.M4.SourceBranchFamilies
import Proofs.M4.SourceAssignmentBranches
import Proofs.M4.AbsentMembers

/-! Follow the two physical declaration loops. The suffix of the
document's write list includes later owners, so completing a scope
does not discard the separation needed for the next scope. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel Lowering RustM2
open Configured.Absent (Growth Routed)

variable {r : lower.Region} {g h : graph.Graph} {text : Slice U16}
  {tree : raw.Tree} {first bound : Nat}

set_option maxHeartbeats 1300000 in
private theorem members {owner later} {it : Iter raw.Declaration} {ds}
    (rest : Rest it ds) (valid : ∀ p ∈ ds, ValidMember r text tree bound p)
    (inside : bound ≤ g.bodies.val.length)
    (ok : Tracked g first (edits r tree ds ++ later))
    (separate : (edits r tree ds ++ later).Nodup)
    (call : lower.Region.members_loop it r owner text tree g = .ok h) :
    g.bodies.val.length ≤ h.bodies.val.length ∧ Tracked h first later := by
  induction ds generalizing it g with
  | nil =>
    rw [lower.Region.members_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨le_rfl,by simpa [edits] using ok⟩
  | cons d ds ih =>
    obtain ⟨j,get,more⟩ := RustM2.more rest
    rw [lower.Region.members_loop,get,bind_ok] at call
    have split' : edits r tree (d::ds) ++ later =
        writes r tree d ++ (edits r tree ds ++ later) := by simp [edits]
    rw [split'] at ok separate
    have tail := List.nodup_append.mp separate
    have tailValid : ∀ p ∈ ds, ValidMember r text tree bound p :=
      fun _ m => valid _ (List.mem_cons_of_mem _ m)
    have current := valid d (List.mem_cons_self ..)
    cases d with
    | Property =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      have growth := ((Routed.names g names).trans (Growth.declared store)).adds.bodies
      simp only [writes,List.nil_append] at ok
      obtain ⟨le,after⟩ := ih more tailValid (inside.trans growth) ((ok.names names).declare store) tail.2.1 call
      exact ⟨growth.trans le,after⟩
    | Assignment serial row id b =>
      obtain ⟨⟨_,names⟩,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨⟨a,_⟩,edit,call⟩ := returned call
      obtain ⟨⟨_,_⟩,store,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,enter,call⟩ := returned call
      let holder := {a with assignment := some (.Holder row)}
      have hold := Growth.fields (k := 0) edit holder rfl rfl le_rfl
      have start := ((Routed.names g names).trans hold).trans (Growth.declared store)
      have growth := (start.trans (Growth.assignment enter)).adds.bodies
      simp only [writes,List.nil_append] at ok
      have declared := ((ok.names names).edit edit holder rfl rfl).declare store
      obtain ⟨kept,new⟩ := source_assignment_branches enter
      obtain ⟨le,after⟩ := ih more tailValid (inside.trans growth) (declared.move kept new) tail.2.1 call
      exact ⟨growth.trans le,after⟩
    | Clauses id =>
      cases current with
      | @family _ group head cs lookup front _ _ fit =>
        simp only [writes,lookup] at ok tail
        obtain ⟨o,read,call⟩ := returned call
        have selected : some group = o := by
          simpa only [fetch,deref_val,lookup,Result.ok.injEq] using read
        subst o
        obtain ⟨_,start,call⟩ := returned call
        have growth := (Growth.family start).adds.bodies
        have done := ok.clause_group front (fun c m => ⟨(fit c m).1.trans_le inside,(fit c m).2⟩)
          (fun k atK later => tail.2.2 k atK k later rfl) start
        obtain ⟨le,after⟩ := ih more tailValid (inside.trans growth) done tail.2.1 call
        exact ⟨growth.trans le,after⟩

private theorem trackedOwners {it : Cursor raw.Scope} {ss}
    (rest : Rest it.iter ss) (limit : it.count.val + ss.length ≤ Usize.max)
    (valid : ∀ s ∈ ss, ∀ p ∈ s.declarations.val, ValidMember r text tree bound p)
    (inside : bound ≤ g.bodies.val.length)
    (ok : Tracked g first (touched r tree ss))
    (separate : (touched r tree ss).Nodup)
    (call : declareAt r text tree it g = .ok h) : Tracked h first [] := by
  induction ss generalizing it g with
  | nil =>
    rw [declareAt,lower.append_loop5,last rest,bind_ok] at call
    cases Result.ok_injective call
    simpa [touched] using ok
  | cons s ss ih =>
    obtain ⟨j,read,tail,inc⟩ := RustM4.advance (it := it) rest limit
    rw [declareAt,lower.append_loop5,read,bind_ok] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,step,call⟩ := returned call
    simp only [lower.Region.members,core.slice.Slice.iter,bind_ok] at step
    have split' : touched r tree (s::ss) =
        edits r tree s.declarations.val ++ touched r tree ss := by simp [touched]
    rw [split'] at ok separate
    have head := valid s (List.mem_cons_self ..)
    obtain ⟨le,after⟩ := members (iterates s.declarations) head inside ok separate step
    rw [List.length_cons] at limit
    exact ih (it := j) tail (by omega) (fun _ m => valid _ (List.mem_cons_of_mem _ m))
      (inside.trans le) after (List.nodup_append.mp separate).2.1 call

theorem new_families {unit d}
    (index : Words.Indexed g.names) (fit : Budget unit g text d)
    (call : lower.append unit text d g = .ok (r,h)) :
    ∀ k a, g.bodies.val.length ≤ k → h.bodies.val[k]? = some a → PointsToBranches h a := by
  obtain ⟨u,_,_,_,_,_,len,_,_,_,empty,_,_,run⟩ := initial_keep index fit.tables fit.slots
  rw [run] at call
  obtain ⟨out,loop,call⟩ := returned call
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective call)
  have init : Tracked u g.bodies.val.length
      (touched (baseOf unit g) d.tree d.tree.bodies.val) := by
    intro i a low get kind
    have lt := (List.getElem?_eq_some_iff.mp get).choose
    have valid : i.val - g.bodies.val.length < d.tree.bodies.val.length := by omega
    obtain ⟨b,read,blank⟩ := empty _ _ (List.getElem?_eq_getElem valid)
    rw [Nat.add_sub_of_le low] at read
    cases Option.some.inj (get.symm.trans read)
    cases kind.symm.trans blank.1
  have rest : Rest (enumerated d.tree.bodies).iter d.tree.bodies.val := iterates _
  have final := trackedOwners rest (by simp [enumerated])
    fit.members len.ge init fit.separate loop
  intro k a low get family arm hit
  obtain ⟨i,rfl⟩ := address ((List.getElem?_eq_some_iff.mp get).choose.trans_le out.bodies.property)
  exact (final i a low get family arm hit).2

end RustM4.SourceAdmission.SourceBranches
