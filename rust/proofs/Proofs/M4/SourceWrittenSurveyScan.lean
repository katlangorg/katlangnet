import Proofs.M4.SourceWrittenSurveySteps
import Proofs.M4.RowRole

/-! Each successful references call on a closed body has a trace of
semantic visits. A projected body is skipped. All other bodies run the
row loop even when the list is empty. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel RustM2 Ownership SourceChoosing
open SourceScheduledRewriting (Inside)

variable {c d : signature.Selection} {g : graph.Graph} {r : Roles.References}
  {R : graph.Node → Prop} {W : graph.Instance → Nat}
  {i : graph.Instance} {l : scope.Level} {a : graph.Algorithm}
  {m u : budget.Meter} {f : Roles.Inputs} {ids : List graph.Instance}

private theorem readings {written xs} (path : Roles.Uses g r f i l (output g i) written xs)
    (level : r.scopes.levels.val[i.val]? = some l) (stored : g.bodies.val[i.val]? = some a)
    (body : containsRows g a.output (output g i)) (clean : u.failure = none) :
    ∀ (j : Usize) (c : signature.Selection) (m : budget.Meter)
      (base vec : alloc.vec.Vec graph.Node), l.written.val.drop j.val = written →
      Roles.Answers c g r f → Valid g r.scopes c.gates → c.system.uses.val.length = g.nodes.val.length →
      signature.equations.Selection.references_loop0 c g r.scopes r.facts r.map i m base j =
        .ok (d,u,vec) → Kin c d ∧ Stamps g r c d xs := by
  have get : scope.Scopes.level r.scopes i = .ok l := (SourceScheduledTables.level_iff _).mpr level
  induction path with
  | none =>
    intro j c m base vec rest _ _ _ run
    have away : l.written.val[j.val]? = none := List.getElem?_eq_none (List.drop_eq_nil_iff.mp rest)
    rw [signature.equations.Selection.references_loop0.eq_def,get,bind_ok] at run
    simp only [deref_val,fetch,away,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨.refl _,.refl _⟩
  | @next x xs ys zs p e place ready read walk _ ih =>
    intro j c m base vec rest ans valid size run
    have at_j : l.written.val[j.val]? = some x := by
      have eq := congrArg (fun ys => ys[0]?) rest
      simpa using eq
    have next := follows j (List.getElem?_eq_some_iff.mp at_j).choose l.written.property
    have spot : overlay.Map.at r.map x.value = .ok p := by simp [overlay.Map.at,deref_val,fetch,place]
    rw [signature.equations.Selection.references_loop0.eq_def,get,bind_ok] at run
    simp only [deref_val,fetch,at_j,bind_ok,lift,spot,Roles.row_role ready read level stored body] at run
    obtain ⟨⟨d1,l1,m1⟩,call,run⟩ := returned run
    have paid : m1.failure = none := (Gates.rows _ _ _ _ _ _ _ _ _ _ run clean).1
    have ok : Valid g r.scopes d1.gates := (Gates.walk _ _ _ _ _ _ _ call paid).2 valid
    obtain ⟨k,one⟩ := Consumers.walk walk ans valid size call paid
    obtain ⟨k',two⟩ := ih (core.num.Usize.saturating_add j 1#usize) d1 m1 l1 vec
      (by rw [next,←List.tail_drop,rest]; rfl) (Consumers.reset ans k) ok (one.size.trans size) run
    exact ⟨k.trans k',one.append two⟩

private theorem scan (ok : Inside g) (view : View g r g r)
    (planted : Planted g r.scopes r.map R W)
    (start : Entered r.scopes g c.system) (read : g.bodies.val[i.val]? = some a)
    (shut : Roles.closed a.kind = true) (level : r.scopes.levels.val[i.val]? = some l)
    (ans : Roles.Answers c g r f) (valid : Valid g r.scopes c.gates)
    (run : signature.equations.Selection.references c g r.scopes r.facts r.map i m = .ok (d,u))
    (clean : u.failure = none) :
    (c = d ∧ a.assignment ≠ none) ∨ ∃ xs,
      Roles.Uses g r f i l (output g i) l.written.val xs ∧ Stamps g r c d xs := by
  unfold signature.equations.Selection.references at run
  obtain ⟨skip,project,run⟩ := returned run
  cases skip with
  | true =>
    cases Result.ok_injective run
    refine .inl ⟨rfl,fun absent => ?_⟩
    simp [signature.equations.projected,(Admit.body_iff ..).mpr read,absent] at project
  | false =>
    obtain ⟨⟨d1,m1,vec⟩,loop,run⟩ := returned run
    obtain ⟨w,trees,sum⟩ := planted.rows i l level
    have small : W i ≤ 134217728 := by simpa using planted.total [i] (by simp)
    have large : 4294967295 ≤ Usize.max := RustM3.spaceForSource
    obtain ⟨kin,zs,_,steps,_⟩ := rows (R := R) view (.refl _) f (output g i) level (by
      intro x mem
      obtain ⟨p,hit,tree⟩ := trees x mem
      have le : w x ≤ (l.written.val.map w).sum := List.single_le_sum (fun _ _ => Nat.zero_le _)
        _ (List.mem_map_of_mem (f := w) mem)
      refine ⟨p,w x,hit,tree,?_⟩
      omega) l.written.val 0#usize c m _ (by simp) start.uses loop
    have key : signature.System.key d1.system i = .ok none := by
      have original := no_key (r := r) (c := c) start read shut
      unfold signature.System.key signature.System.signature at original ⊢
      rw [kin]
      exact original
    simp only [uncurry_apply_pair,key,bind_ok] at run
    obtain ⟨_,_,run⟩ := returned run
    have stored := List.getElem?_eq_getElem (ok.bodies _ (List.mem_of_getElem? read)).2.1
    have body : containsRows g a.output (output g i) := ⟨_,stored,by simp [output,read,stored]⟩
    obtain ⟨⟨o,_⟩,_,run⟩ := returned run
    have same : u = m1 ∧ d.system.uses = d1.system.uses := by
      cases o <;> cases Result.ok_injective run <;> exact ⟨rfl,rfl⟩
    rw [same.1] at clean
    obtain ⟨_,marks⟩ := readings steps level read body clean 0#usize c m _ _
      (by simp) ans valid start.uses loop
    refine .inr ⟨zs,steps,?_,marks.low,?_,?_⟩ <;> rw [same.2]
    · exact marks.size
    · exact marks.mark
    · exact marks.kept

def InBody (g : graph.Graph) (r : Roles.References) (f : Roles.Inputs) (p : Roles.Read) : Prop :=
  ∃ (i : graph.Instance) (l : scope.Level) (xs : List Roles.Read),
    r.scopes.levels.val[i.val]? = some l ∧
    Roles.Uses g r f i l (output g i) l.written.val xs ∧ p ∈ xs

structure Scanned (g : graph.Graph) (r : Roles.References) (f : Roles.Inputs)
    (c d : signature.Selection) (ids : List graph.Instance) (ys : List Roles.Read) : Prop where
  changes : Stamps g r c d ys
  origin : ∀ p ∈ ys, InBody g r f p
  covers : ∀ i ∈ ids, ∀ l, Live g r c i l →
    ∃ xs, Roles.Uses g r f i l (output g i) l.written.val xs ∧ xs ⊆ ys

private theorem Change.answers (h : Change c d i) (ans : Roles.Answers c g r f) : Roles.Answers d g r f := by
  obtain ⟨tbl,spell,inj,q⟩ := ans
  rw [h.frame]
  exact Roles.answers tbl inj ⟨q.marker,fun p => (q.head p).resetRecords _ _ _,
    fun p => (q.guard p).resetRecords _ _⟩

theorem History.scan_all (h : History g r c d ids) (ok : Inside g) (view : View g r g r)
    (planted : Planted g r.scopes r.map R W)
    (ans : Roles.Answers c g r f) (valid : Valid g r.scopes c.gates) :
    ∃ ys, Scanned g r f c d ids ys := by
  induction h with
  | done => exact ⟨[],.refl _,by simp,by simp⟩
  | skip off _ ih =>
    obtain ⟨ys,marks,origin,covers⟩ := ih ans valid
    refine ⟨ys,marks,origin,?_⟩
    intro i hit l live
    rcases List.mem_cons.mp hit with rfl | mem
    · exact (off l live).elim
    exact covers i mem l live
  | @visit c d e i ids l a m u start read shut level run clean change _ ih =>
    have next : Valid g r.scopes d.gates := (Gates.references _ _ _ _ _ _ _ _ run clean).2 valid
    obtain ⟨ys,marks,origin,covers⟩ := ih (change.answers ans) next
    rcases scan ok view planted start read shut level ans valid run clean with ⟨rfl,proj⟩ | ⟨xs,path,one⟩
    · refine ⟨ys,marks,origin,?_⟩
      intro j hit l' live
      rcases List.mem_cons.mp hit with rfl | mem
      · obtain ⟨_,_,_,found,_,none⟩ := live
        cases Option.some.inj (read.symm.trans found)
        exact (proj none).elim
      exact covers j mem l' live
    refine ⟨_,one.append marks,?_,?_⟩
    · intro p hit
      rcases List.mem_append.mp hit with mem | mem
      · exact ⟨i,l,xs,level,path,mem⟩
      exact origin p mem
    · intro j hit l' live
      rcases List.mem_cons.mp hit with rfl | mem
      · cases Option.some.inj (level.symm.trans live.1)
        exact ⟨xs,path,List.subset_append_left ..⟩
      have moved : Live g r d j l' := by rw [change.frame]; exact live
      obtain ⟨zs,steps,sub⟩ := covers j mem l' moved
      exact ⟨zs,steps,fun _ mem => List.mem_append_right _ (sub mem)⟩

end RustM4.Configured.SourceWrittenSurvey
