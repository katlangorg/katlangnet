import Proofs.M4.SourceWrittenSurveyKinds

/-! Publishing a body copies the output one item at a time. Follow the
length as well as the kind at a particular slot. This includes publication
of a holder which can occur while another body is being rewritten. -/

namespace RustM4.Configured.SourceWrittenSurvey.Publication

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceRecording

variable {S : graph.Node → Prop} {N : Nat} {g g0 h : graph.Graph} {m u : overlay.Map}
  {i j : graph.Instance} {e f : rewrite.Rewrites} {x y : budget.Meter} {sc : scope.Scopes}
  {s : signature.Selection} {k : graph.Definition} {n : Nat}

private def Slot (i : graph.Instance) (k : graph.Definition) (n : Nat) (g : graph.Graph) : Prop :=
  ∃ a v, g.bodies.val[i.val]? = some a ∧ a.kind = k ∧ g.rows.val[a.output.val]? = some v ∧
    v.val.length = n

private theorem Slot.grow (hit : Slot i k n g) (step : Step S N Shut g h u) : Slot i k n h := by
  obtain ⟨a,v,read,kind,atV,count⟩ := hit
  exact ⟨a,v,by rw [step.bodies]; exact read,kind,step.longer.rows _ _ not_false atV,count⟩

private theorem bundle_loop (xs : List graph.Node) :
    ∀ it c list d out, Rest it xs → overlay.Map.bundle_loop it m c list = .ok (d,out) →
      out.val.length = list.val.length + xs.length := by
  induction xs with
  | nil =>
    intro it c list d out rest call
    rw [overlay.Map.bundle_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    simp
  | cons y ys ih =>
    intro it c list d out rest call
    obtain ⟨next,step,rest⟩ := more rest
    rw [overlay.Map.bundle_loop,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨c1,_,call⟩ := returned call
    obtain ⟨list1,push,call⟩ := returned call
    rw [ih _ _ _ _ _ rest call,Host.pushedAny push,List.length_append,List.length_cons]
    simp
    omega

private theorem bundle {r q : graph.Rows} {v} (P : Sited S N Shut g m)
    (call : overlay.Map.bundle m g r = .ok (q,h)) (hit : g.rows.val[r.val]? = some v) :
    ∃ w, h.rows.val[q.val]? = some w ∧ w.val.length = v.val.length := by
  unfold overlay.Map.bundle at call
  obtain ⟨s,read,call⟩ := returned call
  obtain ⟨_,at_,items⟩ := items_read read
  cases Option.some.inj (at_.symm.trans hit)
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok] at call
  obtain ⟨⟨c,list⟩,walk,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨_,index,rows,_⟩ := made_row P call
    refine ⟨list,by simp [index,rows],?_⟩
    simpa [items] using bundle_loop _ _ _ _ _ _ (rest_start s) walk
  cases Result.ok_injective call
  exact ⟨_,hit,rfl⟩

private theorem Slot.publish (atI : Slot i k n g) (P : Sited S N Shut g m)
    (call : overlay.Map.publish m g j = .ok h) : Slot i k n h := by
  unfold overlay.Map.publish at call
  obtain ⟨a,get,call⟩ := returned call
  have read := (Admit.body_iff ..).mp get
  obtain ⟨⟨targets,g1⟩,one,call⟩ := returned call
  obtain ⟨⟨rows,g2⟩,two,call⟩ := returned call
  obtain ⟨⟨a1,back⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨T1,_⟩ := copied_row P one
  obtain ⟨T2,_⟩ := copied_row T1.placed two
  obtain ⟨found,write⟩ := edited edit
  rw [T2.bodies,T1.bodies,read] at found
  cases Option.some.inj found
  obtain ⟨b,eq,vec⟩ := write {a with opens := targets, output := rows}
  change Slot i k n (back _)
  rw [eq]
  by_cases same : i = j
  · subst j
    obtain ⟨a',v,hit,kind,atV,count⟩ := atI.grow T1
    rw [T1.bodies,read] at hit
    cases Option.some.inj hit
    obtain ⟨w,here,num⟩ := bundle T1.placed two atV
    have low := (List.getElem?_eq_some_iff.mp read).choose
    exact ⟨{a with opens := targets, output := rows},w,by simp [vec,T2.bodies,T1.bodies,low],
      kind,here,num.trans count⟩
  obtain ⟨a',v,hit,kind,atV,count⟩ := (atI.grow T1).grow T2
  refine ⟨a',v,?_,kind,atV,count⟩
  simp only [vec,List.getElem?_set_ne (show j.val ≠ i.val from
    fun h => same (UScalar.eq_of_val_eq h.symm)),hit]

private theorem Slot.install {before after} (hit : Slot i k n g)
    (call : rewrite.Rewrites.install e g s j before = .ok (f,h,after)) : Slot i k n h := by
  unfold rewrite.Rewrites.install at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact hit
  | some =>
    simp only [fetch,bind_ok] at call
    split at call
    · cases Result.ok_injective call; exact hit
    rename_i plan _
    obtain ⟨⟨a,back⟩,edit,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    have changed : Slot i k n (back {a with parameters := plan.parameters}) := by
      obtain ⟨read,write⟩ := edited edit
      obtain ⟨b,eq,vec⟩ := write {a with parameters := plan.parameters}
      rw [eq]
      obtain ⟨a',v,stored,kind,row,num⟩ := hit
      by_cases same : i = j
      · subst j
        cases Option.some.inj (read.symm.trans stored)
        have low := (List.getElem?_eq_some_iff.mp read).choose
        exact ⟨{a with parameters := plan.parameters},v,by simp [vec,low],kind,row,num⟩
      exact ⟨a',v,by simp [vec,List.getElem?_set_ne (show j.val ≠ i.val from
        fun h => same (UScalar.eq_of_val_eq h.symm)),stored],kind,row,num⟩
    split at call
    · obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call; exact changed
    cases Result.ok_injective call; exact changed

private theorem Slot.alias {fs : «structure».Facts}
    (summary : ∀ y, fs.summary i = .ok y → y.row = none ∧ y.link = .Calculation)
    (hit : Slot i k n g) (call : rewrite.alias g m fs s j = .ok h) : Slot i k n h := by
  have stored : ∃ a, g.bodies.val[j.val]? = some a := by
    rw [rewrite.alias] at call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨a,lookup,_⟩ := returned call
    exact ⟨a,(Admit.body_iff ..).mp lookup⟩
  obtain ⟨a,read⟩ := stored
  rcases Transport.publish read call with rfl | ⟨_,_,_,transport,change⟩
  · exact hit
  by_cases same : i = j
  · subst j
    obtain ⟨link,ep,_,formed,allowed,_⟩ := transport.answers
    rw [«structure».queries.Facts.formation] at formed
    obtain ⟨y,read,formed⟩ := returned formed
    obtain ⟨row,kind⟩ := summary y read
    have eq : link = .Calculation := by
      cases how : y.hoisted <;> simp [how,row,kind] at formed <;> exact formed.1.symm
    subst link
    exact False.elim allowed
  obtain ⟨a',v,stored,kind,row,num⟩ := hit
  have rows := congrArg graph.Graph.rows change.arena
  change h.rows = g.rows at rows
  exact ⟨a',v,(change.others i same).trans stored,kind,by rw [rows]; exact row,num⟩

open Lean Elab Term Meta in
/-- Reach the installation and alias lemmas used by applied_pass. -/
local elab "record_step% " path:ident+ : term => do
  let mut owner := ``SourceRecording.applied_pass
  for part in #[mkIdent `prepared_loop] ++ path do
    let some proof := (← getConstInfo owner).value? true
      | throwError "expected a proof for {owner}"
    let #[decl] := proof.getUsedConstants.filter (fun n => isPrivateName n &&
        n.getPrefix ++ part.getId == n) | throwError "expected one {part} in {owner}"
    owner := decl
  mkConstWithFreshMVarLevels owner

variable {Q : graph.Patterns → Prop}

private theorem published0 {c : Usize} (xs : List scope.Row) : ∀ it g d h, Rest it xs →
    Pass S N Q g0 g m → Slot j k n g → rewrite.Rewrites.body_loop0 it g m c d = .ok h →
      Pass S N Q g0 h m ∧ Longer g h ∧ Slot j k n h := by
  induction xs with
  | nil =>
    intro it g d h rest T spot call
    rw [rewrite.Rewrites.body_loop0,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨T,.refl g,spot⟩
  | cons r rs ih =>
    intro it g d h rest T spot call
    obtain ⟨j,step,rest⟩ := more rest
    rw [rewrite.Rewrites.body_loop0,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    split at call
    · split at call
      · obtain ⟨g1,publish,call⟩ := returned call
        obtain ⟨T1,G⟩ := T.publish publish
        obtain ⟨T2,G2,spot'⟩ := ih _ _ _ _ rest T1 (spot.publish T.placed publish) call
        exact ⟨T2,G.trans G2,spot'⟩
      · exact ih _ _ _ _ rest T spot call
    · exact ih _ _ _ _ rest T spot call

private theorem published2 {c : Usize} (xs : List scope.Row) : ∀ it g d h, Rest it xs →
    Pass S N Q g0 g m → Slot j k n g → rewrite.Rewrites.body_loop2 it g m c d = .ok h →
      Pass S N Q g0 h m ∧ Longer g h ∧ Slot j k n h := by
  induction xs with
  | nil =>
    intro it g d h rest T spot call
    rw [rewrite.Rewrites.body_loop2,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨T,.refl g,spot⟩
  | cons r rs ih =>
    intro it g d h rest T spot call
    obtain ⟨j,step,rest⟩ := more rest
    rw [rewrite.Rewrites.body_loop2,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    split at call
    · split at call
      · obtain ⟨g1,publish,call⟩ := returned call
        obtain ⟨T1,G⟩ := T.publish publish
        obtain ⟨T2,G2,spot'⟩ := ih _ _ _ _ rest T1 (spot.publish T.placed publish) call
        exact ⟨T2,G.trans G2,spot'⟩
      · exact ih _ _ _ _ rest T spot call
    · exact ih _ _ _ _ rest T spot call

/-- The result of a pass over occurrences. -/
private abbrev Went (j : graph.Instance) (k : graph.Definition) (n : Nat) (S : graph.Node → Prop) (N : Nat)
    (Q : graph.Patterns → Prop) (g0 : graph.Graph)
    (q : rewrite.Rewrites × graph.Graph × overlay.Map × budget.Meter) : Prop :=
  Pass S N Q g0 q.2.1 q.2.2.1 ∧ Kept S N Shut q.2.1 q.1 ∧ Slot j k n q.2.1

set_option maxHeartbeats 1000000 in
private theorem occurrences (low : ∀ n ∈ (v : alloc.vec.Vec graph.Node).val, n.val < N)
    (c v0 v1 i0 v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o) :
    ∀ e g m x ix, Pass S N Q g0 g m → Kept S N Shut g e → Slot j k n g → Returns (Went j k n S N Q g0)
      (rewrite.Rewrites.body_loop1 e g m sc c v0 v1 i0 v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4
        o i x v ix) := by
  apply rewrite.Rewrites.body_loop1.fixpoint_induct sc c v0 v1 i0 v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9
    v10 v11 i3 i4 o i v
    (motive := fun loop => ∀ e g m x ix, Pass S N Q g0 g m → Kept S N Shut g e →
      Slot j k n g → Returns (Went j k n S N Q g0) (loop e g m x ix))
  · frame_admissible
  intro loop ih e g m x ix T K spot q call
  dsimp only at call
  split at call
  swap
  · cases Result.ok_injective call
    exact ⟨T,K,spot⟩
  split at call
  swap
  · cases Result.ok_injective call
    exact ⟨T,K,spot⟩
  obtain ⟨j1,_,call⟩ := returned call
  simp only [fetch,bind_ok,deref_val] at call
  split at call
  · exact ih _ _ _ _ _ T K spot q call
  · rename_i n here
    obtain ⟨⟨e1,g1,m1,x1⟩,occurrence,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨T1,K1⟩ := made_occurrence T.placed K (low n (List.mem_of_getElem? here)) occurrence
    split at call
    · exact ih { e1 with stopped := some (i,some j1) } _ _ _ _ (T.step T1) (K1.same rfl rfl) (spot.grow T1) q call
    · exact ih _ _ _ _ _ (T.step T1) K1 (spot.grow T1) q call

/-- One rewritten body. -/
private theorem body (T : Pass S N Q g0 g m) (K : Kept S N Shut g e)
    (plans : ∀ x ∈ s.plans.val, Q x.parameters)
    (low : ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, n.val < N)
    (spot : Slot j k n g) (call : rewrite.Rewrites.body e g m sc s i x = .ok (f,h,u,y)) :
    Pass S N Q g0 h u ∧ Kept S N Shut h f ∧ Slot j k n h := by
  unfold rewrite.Rewrites.body at call
  obtain ⟨⟨e1,g1,_⟩,install,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨T1,K1⟩ := (record_step% body install) T K plans install
  have at1 := spot.install install
  simp only [fetch,bind_ok,deref_val] at call
  split at call
  · obtain ⟨l,_,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨g2,loop,call⟩ := returned call
    obtain ⟨g3,publish,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨T2,G2,at2⟩ := published0 _ _ _ _ _ (rest_start _) T1 at1 loop
    obtain ⟨T3,G3⟩ := T2.publish publish
    exact ⟨T3,K1.grow (G2.trans G3).any,at2.publish T2.placed publish⟩
  · rename_i v here
    obtain ⟨⟨e2,g2,m2,x2⟩,walk,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨T2,K2,at2⟩ := occurrences (low v (List.mem_of_getElem? here)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _ T1 K1 at1 _ walk
    obtain ⟨l,_,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨g3,loop,call⟩ := returned call
    obtain ⟨g4,publish,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨T3,G3,at3⟩ := published2 _ _ _ _ _ (rest_start _) T2 at2 loop
    obtain ⟨T4,G4⟩ := T3.publish publish
    exact ⟨T4,K2.grow (G3.trans G4).any,at3.publish T3.placed publish⟩

private theorem process {fs : «structure».Facts} {a z ids}
    (summary : ∀ y, fs.summary j = .ok y → y.row = none ∧ y.link = .Calculation)
    (low : ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, n.val < N)
    (steps : Applied.Process sc fs s a ids z)
    (T : Pass S N (fun _ => True) g0 a.program a.map)
    (K : Kept S N Shut a.program a.log) (spot : Slot j k n a.program) : Slot j k n z.program := by
  induction steps with
  | nil => exact spot
  | skipped _ _ _ ih => exact ih T K spot
  | cons _ _ _ call publish _ ih =>
    obtain ⟨T1,K1,spot1⟩ := body T K (fun _ _ => trivial) low spot call
    obtain ⟨T2,more⟩ := (record_step% «alias») T1 publish
    exact ih T2 (K1.grow more.any) (spot1.alias summary publish)

open SourceFinalSurvey

theorem protected_body {b : Analysis} (x : Run b) (f : Roles.Inputs)
    (unique : b.facts.recovered.entries.val = []) {a : graph.Algorithm}
    (read : x.picked.bodies.val[j.val]? = some a) (observed : Observed a.kind) :
    ∃ z, b.program.bodies.val[j.val]? = some z ∧ z.kind = a.kind ∧
      (output b.program j).length = (output x.picked j).length := by
  obtain ⟨_,_,_,_,r,_,empty,steps,_⟩ := Applied.all x.rewrite x.complete
  have K : Kept (Here x.picked) x.picked.nodes.val.length Shut x.picked r := by
    unfold rewrite.Rewrites.empty at empty
    obtain ⟨_,_,empty⟩ := returned empty
    obtain ⟨_,_,empty⟩ := returned empty
    obtain ⟨t,table,empty⟩ := returned empty
    obtain ⟨_,_,empty⟩ := returned empty
    cases Result.ok_injective empty
    unfold catalog.Table.new at table
    obtain ⟨_,_,table⟩ := returned table
    cases Result.ok_injective table
    exact ⟨by simp,by simp⟩
  obtain ⟨P,blank⟩ := rewrite_start x
  have row := List.getElem?_eq_getElem ((inside x).bodies _ (List.mem_of_getElem? read)).2.1
  obtain ⟨z,w,hit,kind,atW,num⟩ := process (calculated x j a read observed) (row_bounds x f unique)
    steps (.start P blank) K (k := a.kind) ⟨_,_,read,rfl,row,rfl⟩
  exact ⟨z,hit,kind,by simpa [output,read,row,hit,atW] using num⟩

end RustM4.Configured.SourceWrittenSurvey.Publication
