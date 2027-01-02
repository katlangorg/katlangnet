import Proofs.M4.SourceRecordingForward
import Proofs.M4.PlacementFrame

/-! The bodies of a rewrite. A body gets new row lists for its opens and its
output, its selected parameters and maybe the form of an alias. -/

namespace RustM4.Configured.SourceRecording

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open Access.Root

/-- No row list is open between two steps of a pass. -/
abbrev Shut (_ : Nat) : Prop := False

variable {S : graph.Node → Prop} {N : Nat} {g g0 h : graph.Graph}
  {m u : overlay.Map} {n z w : graph.Node} {r : graph.Rows} {i : graph.Instance}
  {e f : rewrite.Rewrites} {x y : budget.Meter} {sc : scope.Scopes}
  {s : signature.Selection} {a b : graph.Algorithm} {Q : graph.Patterns → Prop}

/-- The opens, the rows and the alias target of a body are good. -/
structure Sound (S : graph.Node → Prop) (N : Nat) (g : graph.Graph) (a : graph.Algorithm) :
    Prop where
  opens : Row S N Shut g a.opens
  output : Row S N Shut g a.output
  target : ∀ n p q, a.kind = .Alias n p q → Good S N Shut g n

theorem Sound.grow (T : Sound S N g a) (G : Longer g h) : Sound S N h a :=
  ⟨T.opens.grow G,T.output.grow G,fun n p q eq => (T.target n p q eq).grow G⟩

/-- The state of a pass that started from the program `g0`. -/
structure Pass (S : graph.Node → Prop) (N : Nat) (Q : graph.Patterns → Prop)
    (g0 g : graph.Graph) (m : overlay.Map) : Prop where
  longer : Longer g0 g
  placed : Sited S N Shut g m
  blank : Row S N Shut g 0#usize
  opens : ∀ (i : Nat) a b, g0.bodies.val[i]? = some a → g.bodies.val[i]? = some b →
    Row S N Shut g0 a.opens → Row S N Shut g b.opens
  sound : ∀ (i : Nat) a b, g0.bodies.val[i]? = some a → g.bodies.val[i]? = some b →
    Sound S N g0 a → Sound S N g b
  lists : ∀ (i : Nat) a b, g0.bodies.val[i]? = some a → g.bodies.val[i]? = some b →
    b.parameters = a.parameters ∨ Q b.parameters
  kinds : ∀ (i : Nat) a b, g0.bodies.val[i]? = some a → g.bodies.val[i]? = some b →
    b.kind = a.kind ∨ ∃ n p q, b.kind = .Alias n p q

theorem Pass.start (P : Sited S N Shut g m) (blank : Row S N Shut g 0#usize) :
    Pass S N Q g g m :=
  ⟨.refl g,P,blank,fun i a b one two T => by
    cases Option.some.inj (one.symm.trans two)
    exact T,fun i a b one two T => by
    cases Option.some.inj (one.symm.trans two)
    exact T,fun i a b one two => by
    cases Option.some.inj (one.symm.trans two)
    exact .inl rfl,fun i a b one two => by
    cases Option.some.inj (one.symm.trans two)
    exact .inl rfl⟩

theorem Pass.step (T : Pass S N Q g0 g m) (one : Step S N Shut g h u) : Pass S N Q g0 h u :=
  ⟨T.longer.trans one.longer,one.placed,T.blank.grow one.grows,
    fun i a b first last ok => (T.opens i a b first (one.bodies ▸ last) ok).grow one.grows,
    fun i a b first last ok => (T.sound i a b first (one.bodies ▸ last) ok).grow one.longer,
    fun i a b first last => T.lists i a b first (one.bodies ▸ last),
    fun i a b first last => T.kinds i a b first (one.bodies ▸ last)⟩

theorem edited {back} (call : graph.Graph.edit g i = .ok (a,back)) :
    g.bodies.val[i.val]? = some a ∧
      ∀ x, ∃ v, back x = {g with bodies := v} ∧ v.val = g.bodies.val.set i.val x := by
  cases get : g.bodies.val[i.val]? with
  | none =>
    have getAt : core.slice.Slice.get_mut
        (core.slice.index.SliceIndexUsizeSlice graph.Algorithm) g.bodies.slice i =
        .ok (g.bodies.val[i.val]?,g.bodies.slice.set_opt i) := RustM3.update _ _
    simp [graph.Graph.edit,lift,alloc.vec.Vec.deref_mut,getAt,get] at call
  | some b =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (call.symm.trans (Lowering.edit get)))
    exact ⟨rfl,fun x => ⟨_,rfl,RustM3.write_val ..⟩⟩

private theorem longer_bodies (g : graph.Graph) (v : alloc.vec.Vec graph.Algorithm) :
    Longer g {g with bodies := v} := ⟨List.prefix_rfl,List.prefix_rfl,fun _ _ _ read => read,le_rfl⟩

/-- A changed body. -/
theorem Pass.edit {back} (T : Pass S N Q g0 g m) (call : graph.Graph.edit g i = .ok (a,back))
    (front : ∀ c, g0.bodies.val[i.val]? = some c →
      Row S N Shut g0 c.opens → Row S N Shut g b.opens)
    (ok : ∀ c, g0.bodies.val[i.val]? = some c → Sound S N g0 c → Sound S N g b)
    (list : b.parameters = a.parameters ∨ Q b.parameters)
    (kind : b.kind = a.kind ∨ ∃ n p q, b.kind = .Alias n p q) :
    Pass S N Q g0 (back b) m := by
  obtain ⟨read,write⟩ := edited call
  obtain ⟨v,eq,bodies⟩ := write b
  rw [eq]
  have G := longer_bodies g v
  refine ⟨T.longer.trans G,T.placed.grow G,T.blank.grow G,fun j c d first last fine => ?_,
    fun j c d first last fine => ?_,fun j c d first last => ?_,fun j c d first last => ?_⟩
  · change v.val[j]? = some d at last
    rw [bodies,List.getElem?_set] at last
    split at last
    · next same =>
      subst same
      split at last
      · cases last
        exact (front c first fine).grow G.any
      · cases last
    · exact (T.opens j c d first last fine).grow G.any
  · change v.val[j]? = some d at last
    rw [bodies,List.getElem?_set] at last
    split at last
    · next same =>
      subst same
      split at last
      · cases last
        exact (ok c first fine).grow G
      · cases last
    · exact (T.sound j c d first last fine).grow G
  · change v.val[j]? = some d at last
    rw [bodies,List.getElem?_set] at last
    split at last
    · next same =>
      subst same
      split at last
      · cases last
        rcases list with list | list
        · rw [list]
          exact T.lists _ c a first read
        · exact .inr list
      · cases last
    · exact T.lists j c d first last
  · change v.val[j]? = some d at last
    rw [bodies,List.getElem?_set] at last
    split at last
    · next same =>
      subst same
      split at last
      · cases last
        rcases kind with kind | kind
        · rw [kind]
          exact T.kinds _ c a first read
        · exact .inr kind
      · cases last
    · exact T.kinds j c d first last

private theorem body_read (call : graph.Graph.body g i = .ok a) : g.bodies.val[i.val]? = some a :=
  (Admit.body_iff ..).mp call

/-- A body gets copies of its opens and its rows. -/
theorem Pass.publish (T : Pass S N Q g0 g m) (call : overlay.Map.publish m g i = .ok h) :
    Pass S N Q g0 h m ∧ Longer g h := by
  unfold overlay.Map.publish at call
  obtain ⟨a,read,call⟩ := returned call
  have read := body_read read
  obtain ⟨⟨targets,g1⟩,one,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨rows,g2⟩,two,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨⟨a1,back⟩,edit,call⟩ := returned call
  cases Result.ok_injective call
  obtain ⟨T1,opens⟩ := copied_row T.placed one
  obtain ⟨T2,output⟩ := copied_row T1.placed two
  have same : a1 = a := by
    have at_ := (edited edit).1
    rw [T2.bodies,T1.bodies,read] at at_
    exact (Option.some.inj at_).symm
  subst same
  refine ⟨((T.step T1).step T2).edit edit
    (fun c first fine => (opens (T.opens _ c a1 first read fine)).grow T2.grows)
    (fun c first fine => ?_) (.inl rfl) (.inl rfl),?_⟩
  · have ok := T.sound _ c a1 first read fine
    exact ⟨(opens ok.opens).grow T2.grows,output (ok.output.grow T1.grows),
      fun n p q eq => ((ok.target n p q eq).grow T1.grows).grow T2.grows⟩
  · obtain ⟨v,eq,_⟩ := (edited edit).2 { a1 with opens := targets, output := rows }
    rw [eq]
    exact (T1.longer.trans T2.longer).trans (longer_bodies g2 v)

/-- The selected parameters of a body. -/
private theorem installed_same : ∀ (e : rewrite.Rewrites) x c,
    Returns (fun q => q.1.bundles = e.bundles ∧ q.1.arranged = e.arranged)
      (rewrite.Rewrites.install_loop g e i x c) := by
  apply rewrite.Rewrites.install_loop.fixpoint_induct g i
    (motive := fun loop => ∀ (e : rewrite.Rewrites) x c,
      Returns (fun q => q.1.bundles = e.bundles ∧ q.1.arranged = e.arranged) (loop e x c))
  · frame_admissible
  intro loop ih e x c q call
  dsimp only at call
  obtain ⟨⟨o,c1⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  cases o with
  | none =>
    cases Result.ok_injective call
    exact ⟨rfl,rfl⟩
  | some p =>
    cases kind : p.kind with
    | Bind a =>
      simp only [kind] at call
      obtain ⟨o,_,call⟩ := returned call
      split at call
      · obtain ⟨⟨paid,x1⟩,_,call⟩ := returned call
        simp only [uncurry_apply_pair] at call
        split at call
        · obtain ⟨⟨_,i1⟩,_,call⟩ := returned call
          simp only [uncurry_apply_pair] at call
          exact ih { e with lifted := i1 } x1 c1 q call
        · exact ih e x1 c1 q call
      · exact ih e x c1 q call
    | _ =>
      simp only [kind] at call
      exact ih e x c1 q call

private theorem Pass.install (T : Pass S N Q g0 g m) (K : Kept S N Shut g e)
    (plans : ∀ x ∈ s.plans.val, Q x.parameters)
    (call : rewrite.Rewrites.install e g s i x = .ok (f,h,y)) :
    Pass S N Q g0 h m ∧ Kept S N Shut h f := by
  unfold rewrite.Rewrites.install at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none =>
    cases Result.ok_injective call
    exact ⟨T,K⟩
  | some k =>
    simp only [fetch,bind_ok] at call
    split at call
    · cases Result.ok_injective call
      exact ⟨T,K⟩
    rename_i plan stored
    have listed := plans plan (List.mem_of_getElem? (deref_val s.plans ▸ stored))
    obtain ⟨⟨a,back⟩,edit,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    have next : Pass S N Q g0 (back {a with parameters := plan.parameters}) m ∧
        Longer g (back {a with parameters := plan.parameters}) := by
      obtain ⟨read,write⟩ := edited edit
      refine ⟨T.edit edit (fun c first fine => T.opens _ c a first read fine)
        (fun c first fine => ?_) (.inr listed) (.inl rfl),?_⟩
      · obtain ⟨x,y,z⟩ := T.sound _ c a first read fine
        exact ⟨x,y,z⟩
      · obtain ⟨v,eq,_⟩ := write {a with parameters := plan.parameters}
        rw [eq]
        exact longer_bodies g v
    split at call
    · obtain ⟨c,_,call⟩ := returned call
      obtain ⟨⟨e1,x1⟩,walk,call⟩ := returned call
      cases Result.ok_injective call
      obtain ⟨one,two⟩ := installed_same _ _ _ _ walk
      exact ⟨next.1,(K.grow next.2.any).same one two⟩
    · cases Result.ok_injective call
      exact ⟨next.1,K.grow next.2.any⟩

/-- A body becomes an alias of its only row. -/
private theorem Pass.alias {fs : «structure».Facts} (T : Pass S N Q g0 g m)
    (call : rewrite.alias g m fs s i = .ok h) : Pass S N Q g0 h m ∧ Longer g h := by
  have stay (call : (.ok g : Result graph.Graph) = .ok h) : Pass S N Q g0 h m ∧ Longer g h := by
    cases Result.ok_injective call
    exact ⟨T,.refl g⟩
  unfold rewrite.alias at call
  obtain ⟨⟨link,last⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨a,read,call⟩ := returned call
  have read := body_read read
  obtain ⟨o,lone,call⟩ := returned call
  cases o with
  | none => exact stay call
  | some n =>
    have change {b2 rt} (call : (do
        let (a1,edit_back) ← graph.Graph.edit g i
        let arena1 := edit_back { a1 with kind := .Alias n b2 rt }
        let (a2,edit_back1) ← graph.Graph.edit arena1 i
        ok (edit_back1 { a2 with output := 0#usize })) = .ok h) :
        Pass S N Q g0 h m ∧ Longer g h := by
      obtain ⟨⟨a1,back⟩,one,call⟩ := returned call
      dsimp only at call
      obtain ⟨⟨a2,back1⟩,two,call⟩ := returned call
      cases Result.ok_injective call
      obtain ⟨at_,write⟩ := edited one
      cases Option.some.inj (at_.symm.trans read)
      obtain ⟨v,eq,bodies⟩ := write { a with kind := .Alias n b2 rt }
      obtain ⟨xs,rows,mem⟩ := only_read lone
      have target (c) (first : g0.bodies.val[i.val]? = some c) (fine : Sound S N g0 c) :
          Good S N Shut g n := by
        obtain ⟨_,ys,same,good⟩ := (T.sound _ c a first read fine).output
        cases Option.some.inj (rows.symm.trans same)
        exact good n mem
      have T1 := T.edit (b := { a with kind := .Alias n b2 rt }) one
        (fun c first fine => T.opens _ c a first read fine) (fun c first fine =>
        ⟨(T.sound _ c a first read fine).opens,(T.sound _ c a first read fine).output,
          fun n' p q eq => by cases eq; exact target c first fine⟩) (.inl rfl) (.inr ⟨_,_,_,rfl⟩)
      have G1 : Longer g (back { a with kind := .Alias n b2 rt }) := by
        rw [eq]
        exact longer_bodies g v
      obtain ⟨at2,write2⟩ := edited two
      obtain ⟨v2,eq2,_⟩ := write2 { a2 with output := 0#usize }
      refine ⟨T1.edit two (fun c first fine => T1.opens _ c a2 first at2 fine)
        (fun c first fine => ?_) (.inl rfl) (.inl rfl),G1.trans ?_⟩
      · have ok := T1.sound _ c a2 first at2 fine
        exact ⟨ok.opens,T1.blank,ok.target⟩
      · change Longer _ (back1 { a2 with output := 0#usize })
        rw [eq2]
        exact longer_bodies _ v2
    dsimp only at call
    obtain ⟨open_,_,call⟩ := returned call
    split at call
    swap
    · exact stay call
    obtain ⟨ps,_,call⟩ := returned call
    obtain ⟨b1,_,call⟩ := returned call
    split at call
    swap
    · exact stay call
    obtain ⟨e1,_,call⟩ := returned call
    obtain ⟨rt,_,call⟩ := returned call
    split at call
    · obtain ⟨b2,_,call⟩ := returned call
      split at call
      · exact stay call
      obtain ⟨b3,_,call⟩ := returned call
      exact change call
    · obtain ⟨b2,_,call⟩ := returned call
      split at call
      · exact stay call
      obtain ⟨b3,_,call⟩ := returned call
      split at call
      · exact stay call
      obtain ⟨b4,_,call⟩ := returned call
      exact change call

private theorem published0 {c : Usize} (xs : List scope.Row) : ∀ it g d h, Rest it xs →
    Pass S N Q g0 g m → rewrite.Rewrites.body_loop0 it g m c d = .ok h →
      Pass S N Q g0 h m ∧ Longer g h := by
  induction xs with
  | nil =>
    intro it g d h rest T call
    rw [rewrite.Rewrites.body_loop0,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨T,.refl g⟩
  | cons r rs ih =>
    intro it g d h rest T call
    obtain ⟨j,step,rest⟩ := more rest
    rw [rewrite.Rewrites.body_loop0,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    split at call
    · split at call
      · obtain ⟨g1,publish,call⟩ := returned call
        obtain ⟨T1,G⟩ := T.publish publish
        obtain ⟨T2,G2⟩ := ih _ _ _ _ rest T1 call
        exact ⟨T2,G.trans G2⟩
      · exact ih _ _ _ _ rest T call
    · exact ih _ _ _ _ rest T call

private theorem published2 {c : Usize} (xs : List scope.Row) : ∀ it g d h, Rest it xs →
    Pass S N Q g0 g m → rewrite.Rewrites.body_loop2 it g m c d = .ok h →
      Pass S N Q g0 h m ∧ Longer g h := by
  induction xs with
  | nil =>
    intro it g d h rest T call
    rw [rewrite.Rewrites.body_loop2,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact ⟨T,.refl g⟩
  | cons r rs ih =>
    intro it g d h rest T call
    obtain ⟨j,step,rest⟩ := more rest
    rw [rewrite.Rewrites.body_loop2,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    split at call
    · split at call
      · obtain ⟨g1,publish,call⟩ := returned call
        obtain ⟨T1,G⟩ := T.publish publish
        obtain ⟨T2,G2⟩ := ih _ _ _ _ rest T1 call
        exact ⟨T2,G.trans G2⟩
      · exact ih _ _ _ _ rest T call
    · exact ih _ _ _ _ rest T call

/-- The result of a pass over occurrences. -/
private abbrev Went {α : Type} (S : graph.Node → Prop) (N : Nat) (Q : graph.Patterns → Prop) (g0 : graph.Graph)
    (q : rewrite.Rewrites × graph.Graph × overlay.Map × α) : Prop :=
  Pass S N Q g0 q.2.1 q.2.2.1 ∧ Kept S N Shut q.2.1 q.1

-- The curried loop now takes all ten fields of the meter separately.
set_option synthInstance.maxSize 32768 in
set_option maxHeartbeats 1000000 in
private theorem occurrences (low : ∀ n ∈ (v : alloc.vec.Vec graph.Node).val, n.val < N)
    (c v0 v1 i0 v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o) :
    ∀ e g m work reads entries storage maxWork maxReads maxEntries maxStorage failure cancel j,
      Pass S N Q g0 g m → Kept S N Shut g e → Returns (Went S N Q g0)
      (rewrite.Rewrites.body_loop1 e g m sc c v0 v1 i0 v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4
        o i work reads entries storage maxWork maxReads maxEntries maxStorage failure cancel v j) := by
  apply rewrite.Rewrites.body_loop1.fixpoint_induct sc c v0 v1 i0 v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9
    v10 v11 i3 i4 o i v
    (motive := fun loop => ∀ e g m work reads entries storage maxWork maxReads maxEntries maxStorage
      failure cancel j, Pass S N Q g0 g m → Kept S N Shut g e →
      Returns (Went S N Q g0) (loop e g m work reads entries storage maxWork maxReads maxEntries
        maxStorage failure cancel j))
  · frame_admissible
  intro loop ih e g m work reads entries storage maxWork maxReads maxEntries maxStorage failure
    cancel j T K q call
  dsimp only at call
  split at call
  swap
  · cases Result.ok_injective call
    exact ⟨T,K⟩
  split at call
  swap
  · cases Result.ok_injective call
    exact ⟨T,K⟩
  obtain ⟨j1,_,call⟩ := returned call
  simp only [fetch,bind_ok,deref_val] at call
  split at call
  · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ T K q call
  · rename_i n here
    obtain ⟨⟨e1,g1,m1,x1⟩,occurrence,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨T1,K1⟩ := made_occurrence T.placed K (low n (List.mem_of_getElem? here)) occurrence
    split at call
    · exact ih { e1 with stopped := some (i,some j1) } _ _ _ _ _ _ _ _ _ _ _ _ _
        (T.step T1) (K1.same rfl rfl) q call
    · exact ih _ _ _ _ _ _ _ _ _ _ _ _ _ _ (T.step T1) K1 q call

/-- One rewritten body. -/
private theorem Pass.body (T : Pass S N Q g0 g m) (K : Kept S N Shut g e)
    (plans : ∀ x ∈ s.plans.val, Q x.parameters)
    (low : ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, n.val < N)
    (call : rewrite.Rewrites.body e g m sc s i x = .ok (f,h,u,y)) :
    Pass S N Q g0 h u ∧ Kept S N Shut h f := by
  unfold rewrite.Rewrites.body at call
  obtain ⟨⟨e1,g1,x1⟩,install,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨T1,K1⟩ := T.install K plans install
  simp only [fetch,bind_ok,deref_val] at call
  split at call
  · obtain ⟨l,_,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨g2,loop,call⟩ := returned call
    obtain ⟨g3,publish,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨T2,G2⟩ := published0 _ _ _ _ _ (rest_start _) T1 loop
    obtain ⟨T3,G3⟩ := T2.publish publish
    exact ⟨T3,K1.grow (G2.trans G3).any⟩
  · rename_i v here
    obtain ⟨e0,mark,call⟩ := returned call
    have K0 : Kept S N Shut g1 e0 := by
      split at mark
      · cases Result.ok_injective mark
        exact K1.same rfl rfl
      · cases Result.ok_injective mark
        exact K1
    obtain ⟨⟨e2,g2,m2,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10⟩,walk,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨T2,K2⟩ := occurrences (low v (List.mem_of_getElem? here))
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      e0 g1 m x1.work x1.reads x1.entries x1.storage x1.max_work x1.max_reads x1.max_entries
      x1.max_storage x1.failure x1.cancel_at _ T1 K0 _ walk
    obtain ⟨l,_,call⟩ := returned call
    simp only [core.slice.Slice.iter,bind_ok] at call
    obtain ⟨g3,loop,call⟩ := returned call
    obtain ⟨g4,publish,call⟩ := returned call
    cases Result.ok_injective call
    obtain ⟨T3,G3⟩ := published2 _ _ _ _ _ (rest_start _) T2 loop
    obtain ⟨T4,G4⟩ := T3.publish publish
    exact ⟨T4,K2.grow (G3.trans G4).any⟩

private theorem prepared_loop {fs : «structure».Facts}
    (plans : ∀ x ∈ s.plans.val, Q x.parameters)
    (low : ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, n.val < N) (xs : List graph.Instance) :
    ∀ it g m x e q, Rest it xs → Pass S N Q g0 g m → Kept S N Shut g e →
      rewrite.prepared_loop it g m sc fs s.finished s.system.units s.system.equations
        s.system.earlier s.system.uses s.system.signatures s.system.conflicts s.system.order
        s.system.rows s.plans s.forms s.bundles s.gates s.cycles s.answers s.refusals s.ranges
        s.rounds s.classifications s.interrupted x e = .ok q → Pass S N Q g0 q.1 q.2.1 := by
  induction xs with
  | nil =>
    intro it g m x e q rest T K call
    rw [rewrite.prepared_loop,exhausted rest,bind_ok] at call
    cases Result.ok_injective call
    exact T
  | cons i is ih =>
    intro it g m x e q rest T K call
    obtain ⟨j,step,rest⟩ := more rest
    rw [rewrite.prepared_loop,step,bind_ok] at call
    simp only [uncurry_apply_pair] at call
    obtain ⟨l,_,call⟩ := returned call
    obtain ⟨b1,_,call⟩ := returned call
    split at call
    · exact ih _ _ _ _ _ _ rest T K call
    obtain ⟨⟨b2,x1⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    swap
    · cases Result.ok_injective call
      exact T
    obtain ⟨⟨e1,g1,m1,x2⟩,body,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    obtain ⟨T1,K1⟩ := T.body K plans low body
    obtain ⟨g2,alias_,call⟩ := returned call
    obtain ⟨T2,G2⟩ := T1.alias alias_
    split at call
    · cases Result.ok_injective call
      exact T2
    · exact ih _ _ _ _ _ _ rest T2 (K1.grow G2.any) call

/-- The program of a rewrite. -/
theorem applied_pass {fs : «structure».Facts} (P : Sited S N Shut g m)
    (blank : Row S N Shut g 0#usize)
    (low : s.finished = true → signature.Selection.refused s 0#usize = .ok false →
      ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, n.val < N)
    (plans : s.finished = true → ∀ x ∈ s.plans.val, Q x.parameters)
    (call : rewrite.apply g m sc fs s x = .ok (e,h,u,y)) : Pass S N Q g h u := by
  have T : Pass S N Q g g m := .start P blank
  unfold rewrite.apply at call
  obtain ⟨e0,empty,call⟩ := returned call
  split at call
  swap
  · cases Result.ok_injective call
    exact T
  rename_i finished
  obtain ⟨b1,ask,call⟩ := returned call
  cases b1 with
  | true =>
    cases Result.ok_injective call
    exact T
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at call
    obtain ⟨⟨g1,m1,x1,e1⟩,prepare,call⟩ := returned call
    cases Result.ok_injective call
    unfold rewrite.prepared at prepare
    simp only [core.slice.Slice.iter,bind_ok] at prepare
    refine prepared_loop (plans finished) (low finished ask) _ _ _ _ _ _ _ (rest_start _) T ?_ prepare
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

end RustM4.Configured.SourceRecording
