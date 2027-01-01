import Proofs.M4.SourceWrittenSurveyPath
import Proofs.M4.LinkStep

/-! The row loop of a closed consumer. Even an empty loop is followed by
a write. Its owner has no equation, so there is no equation read loop. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel RustM2 SourceChoosing
open SourceScheduledRewriting (Holds)
open SourceRecording (prefix_read)

variable {g h : graph.Graph} {r t : Roles.References} {i : graph.Instance}
  {l : scope.Level} {R : graph.Node → Prop} {W : graph.Instance → Nat}
  {c d : signature.Selection} {m u : budget.Meter}

/-- The entries in one saved row, starting with the empty vector. -/
def Row (h : graph.Graph) (t : Roles.References) (f : Roles.Inputs) (i : graph.Instance)
    (l : scope.Level) (out : List graph.Node) (d : signature.Selection) : Prop :=
  ∃ zs recorded, Roles.Uses h t f i l out l.written.val zs ∧
    d.system.rows.val[i.val]? = some recorded ∧ recorded.val = zs.map Prod.fst

theorem rows (v : View g r h t) (keep : Holds r.map t.map)
    (f : Roles.Inputs) (out : List graph.Node) (level : r.scopes.levels.val[i.val]? = some l)
    (trees : ∀ x ∈ l.written.val, ∃ p k, r.map.places.val[x.value.val]? = some p ∧
      Tree g r.map R k p.detected ∧ 4*k+3 ≤ Usize.max) :
    ∀ (xs : List scope.Row) (j : Usize) (c : signature.Selection) (m : budget.Meter)
      (base : alloc.vec.Vec graph.Node) {d u o},
      l.written.val.drop j.val = xs → c.system.uses.val.length = g.nodes.val.length →
      signature.equations.Selection.references_loop0 c g r.scopes r.facts r.map i m base j =
        .ok (d,u,o) →
      Kin c d ∧ ∃ zs ys, Roles.Uses h t f i l out xs zs ∧ Stamps g r c d ys ∧
        ys.map Prod.fst = zs.map Prod.fst ∧ o.val = base.val ++ zs.map Prod.fst := by
  have get : scope.Scopes.level r.scopes i = .ok l := (SourceScheduledTables.level_iff _).mpr level
  intro xs
  induction xs with
  | nil =>
    intro j c m base d u o rest size run
    rw [signature.equations.Selection.references_loop0.eq_def,get,bind_ok] at run
    have away : l.written.val[j.val]? = none := List.getElem?_eq_none (List.drop_eq_nil_iff.mp rest)
    simp only [deref_val,fetch,away,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨.refl _,[],[],.none,.refl _,rfl,by simp⟩
  | cons x xs ih =>
    intro j c m base d u o rest size run
    have at_j : l.written.val[j.val]? = some x := by
      have eq := congrArg (fun ys => ys[0]?) rest
      simpa using eq
    have next := follows j (List.getElem?_eq_some_iff.mp at_j).choose l.written.property
    obtain ⟨p,k,place,tree,small⟩ := trees x (List.mem_of_getElem? at_j)
    have spot : overlay.Map.at r.map x.value = .ok p := by simp [overlay.Map.at,deref_val,fetch,place]
    rw [signature.equations.Selection.references_loop0.eq_def,get,bind_ok] at run
    simp only [deref_val,fetch,at_j,bind_ok,lift,spot] at run
    obtain ⟨a,_,run⟩ := returned run
    obtain ⟨⟨d1,l1,m1⟩,walk,run⟩ := returned run
    obtain ⟨e,read,_⟩ := tree.known
    obtain ⟨kin,us,vs,path,marks,order,one⟩ :=
      walk_row v f (Roles.row h t i l out p.detected e.term) tree small size walk
    obtain ⟨kin',ys,zs,steps,marks',order',two⟩ :=
      ih (core.num.Usize.saturating_add j 1#usize) d1 m1 l1
        (by rw [next,←List.tail_drop,rest]; rfl) (marks.size.trans size) run
    obtain ⟨q,source,_,same⟩ := keep _ _ place
    refine ⟨kin.trans kin',us ++ ys,vs ++ zs,
      .next source (by rw [same]; exact v.after tree.kept.1)
        (by rw [same]; exact prefix_read v.more.nodes read) (by rw [same]; exact path) steps,
      marks.append marks',?_,?_⟩
    · simp [order,order']
    · simp [two,one]

theorem no_key (start : Entered r.scopes g c.system) {a : graph.Algorithm}
    (read : g.bodies.val[i.val]? = some a) (shut : Roles.closed a.kind = true) :
    signature.System.key c.system i = .ok none := by
  have low : i.val < c.system.signatures.val.length := by
    rw [start.keys]
    exact (List.getElem?_eq_some_iff.mp read).choose
  obtain ⟨s,hit⟩ : ∃ s, c.system.signatures.val[i.val]? = some s := ⟨_,List.getElem?_eq_getElem low⟩
  rw [Roles.key_read hit]
  cases s with
  | Known target =>
    cases target with
    | External => rfl
    | Equation k =>
      obtain ⟨_,body,kind⟩ := start.sole i ⟨k,hit⟩
      cases Option.some.inj (body.symm.trans read)
      rw [kind] at shut
      cases shut
  | _ => rfl

/-- Only use records, gates and the one row change. -/
structure Change (c d : signature.Selection) (i : graph.Instance) : Prop where
  frame : d = {c with system := {c.system with uses := d.system.uses, rows := d.system.rows}, gates := d.gates}
  size : d.system.rows.val.length = c.system.rows.val.length
  rest : ∀ j : graph.Instance, i ≠ j → d.system.rows.val[j.val]? = c.system.rows.val[j.val]?

theorem references (v : View g r h t) (keep : Holds r.map t.map) (f : Roles.Inputs)
    (planted : Planted g r.scopes r.map R W) (out : List graph.Node)
    (start : Entered r.scopes g c.system) {a : graph.Algorithm}
    (read : g.bodies.val[i.val]? = some a) (shut : Roles.closed a.kind = true)
    (level : r.scopes.levels.val[i.val]? = some l)
    (run : signature.equations.Selection.references c g r.scopes r.facts r.map i m = .ok (d,u)) :
    Change c d i ∧ ∃ ys, Stamps g r c d ys ∧
      (∀ o, d.system.rows.val[i.val]? = some o → o.val = ys.map Prod.fst ∨
        c.system.rows.val[i.val]? = some o) ∧
      (a.assignment = none → Row h t f i l out d) := by
  unfold signature.equations.Selection.references at run
  obtain ⟨skip,project,run⟩ := returned run
  cases skip with
  | true =>
    cases Result.ok_injective run
    refine ⟨⟨rfl,rfl,fun _ _ => rfl⟩,[],.refl _,fun _ hit => .inr hit,fun absent => ?_⟩
    simp [signature.equations.projected,(Admit.body_iff ..).mpr read,absent] at project
  | false =>
    obtain ⟨⟨d1,m1,vec⟩,loop,run⟩ := returned run
    obtain ⟨w,trees,sum⟩ := planted.rows i l level
    have small : W i ≤ 134217728 := by simpa using planted.total [i] (by simp)
    have large : 4294967295 ≤ Usize.max := RustM3.spaceForSource
    obtain ⟨kin,zs,ys,steps,marks,order,stored⟩ :=
      rows (R := R) v keep f out level (by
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
    have low : i.val < d1.system.rows.val.length := by
      have same : d1.system.rows = c.system.rows := by rw [kin]
      rw [same,start.rows]
      exact (List.getElem?_eq_some_iff.mp read).choose
    have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec graph.Node)) d1.system.rows.slice i =
        .ok (d1.system.rows.val[i.val]?,d1.system.rows.slice.set_opt i) := RustM3.update _ _
    simp only [uncurry_apply_pair,key,bind_ok,lift,alloc.vec.Vec.deref_mut,edit,
      List.getElem?_eq_getElem low] at run
    cases Result.ok_injective run
    have written : (RustM3.write d1.system.rows i vec).val[i.val]? = some vec := by
      simp [RustM3.write_val,low]
    have eq : vec.val = zs.map Prod.fst := by simpa using stored
    have here : ∀ o, (RustM3.write d1.system.rows i vec).val[i.val]? = some o →
        o.val = ys.map Prod.fst := by
      intro o hit
      cases Option.some.inj (hit.symm.trans written)
      exact eq.trans order.symm
    refine ⟨⟨?_,?_,?_⟩,ys,⟨marks.size,marks.low,marks.mark,marks.kept⟩,
      fun o hit => .inl (here o hit),fun _ => ⟨zs,vec,steps,written,eq⟩⟩
    · rw [kin]
    · change (RustM3.write d1.system.rows i vec).val.length = _
      rw [RustM3.write_val,List.length_set,kin]
    · intro j miss
      change (RustM3.write d1.system.rows i vec).val[j.val]? = _
      rw [RustM3.write_val,List.getElem?_set_ne (show i.val ≠ j.val from
        fun e => miss (UScalar.eq_of_val_eq e)),kin]

end RustM4.Configured.SourceWrittenSurvey
