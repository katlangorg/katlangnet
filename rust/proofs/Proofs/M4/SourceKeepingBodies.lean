import Proofs.M4.SourceKeepingForward
import Proofs.M4.SourceKeepingSteps
import Proofs.M4.SourceKeepingFrames
import Proofs.M4.SourceRecordingBodies
import Proofs.M4.SourceLocatingFinal

/-! The bodies of a metered rewrite. A body gets new row lists for its opens and its output, its
selected parameters and maybe the form of an alias. The entries of the open rows stay as they are. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open Access.Root
open SourceRecording (Shut Sound Pass edited Longer Sited Kept Row Good only_read Step)

variable {S : graph.Node → Prop} {N : Nat} {g g0 h : graph.Graph}
  {m u : overlay.Map} {n : graph.Node} {r : graph.Rows} {i : graph.Instance}
  {e f : rewrite.Rewrites} {x y : budget.Meter} {sc : scope.Scopes}
  {s : signature.Selection} {a b : graph.Algorithm} {Q : graph.Patterns → Prop}

private theorem longer_bodies (g : graph.Graph) (v : alloc.vec.Vec graph.Algorithm) :
    Longer g {g with bodies := v} := ⟨List.prefix_rfl,List.prefix_rfl,fun _ _ _ read => read,le_rfl⟩

private theorem body_read (call : graph.Graph.body g i = .ok a) : g.bodies.val[i.val]? = some a :=
  (Admit.body_iff ..).mp call

/-- The names of a new list change no row list that the rewrite keeps. -/
private theorem installed_same : ∀ (e : rewrite.Rewrites) x c,
    Returns (fun q => q.1.bundles = e.bundles ∧ q.1.arranged = e.arranged)
      (katlang_kernel.rewrite.Rewrites.install_loop g e i x c) := by
  apply katlang_kernel.rewrite.Rewrites.install_loop.fixpoint_induct g i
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
      obtain ⟨o1,_,call⟩ := returned call
      split at call
      · obtain ⟨⟨b2,x1⟩,_,call⟩ := returned call
        simp only [uncurry_apply_pair] at call
        split at call
        · obtain ⟨⟨_,i1⟩,_,call⟩ := returned call
          simp only [uncurry_apply_pair] at call
          exact ih {e with lifted := i1} _ _ q call
        · exact ih _ _ _ q call
      · exact ih _ _ _ q call
    | _ =>
      simp only [kind] at call
      exact ih _ _ _ q call

/-- The selected parameters of a body. -/
theorem pass_install (T : Pass S N Q g0 g m) (K : Kept S N Shut g e)
    (plans : ∀ x ∈ s.plans.val, Q x.parameters)
    (call : katlang_kernel.rewrite.Rewrites.install e g s i x = .ok (f,h,y)) :
    (Pass S N Q g0 h m ∧ Kept S N Shut h f) ∧ Longer g h := by
  unfold katlang_kernel.rewrite.Rewrites.install at call
  obtain ⟨o,_,call⟩ := returned call
  cases o with
  | none =>
    cases Result.ok_injective call
    exact ⟨⟨T,K⟩,.refl g⟩
  | some k =>
    simp only [fetch,bind_ok] at call
    split at call
    · cases Result.ok_injective call
      exact ⟨⟨T,K⟩,.refl g⟩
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
      exact ⟨⟨next.1,(K.grow next.2.any).same one two⟩,next.2⟩
    · cases Result.ok_injective call
      exact ⟨⟨next.1,K.grow next.2.any⟩,next.2⟩

/-- A body becomes an alias of its only row. -/
theorem pass_alias {fs : «structure».Facts} (T : Pass S N Q g0 g m)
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

/-- The pass over good expressions, together with the row lists that the rewrite keeps. -/
abbrev Passing (S : graph.Node → Prop) (N : Nat) (Q : graph.Patterns → Prop) (g0 : graph.Graph)
    (e : rewrite.Rewrites) (g : graph.Graph) (m : overlay.Map) : Prop :=
  Pass S N Q g0 g m ∧ Kept S N Shut g e

/-- Every step of a metered rewrite keeps the pass over good expressions. -/
theorem passes {fs : «structure».Facts} (plans : ∀ x ∈ s.plans.val, Q x.parameters) :
    Carries (fun n => n.val < N) sc fs s (fun e g m _ => Passing S N Q g0 e g m) where
  occurrence := fun ⟨T,K⟩ low call => by
    obtain ⟨T1,K1⟩ := made_occurrence T.placed K low call
    exact ⟨T.step T1,K1⟩
  stopped := fun _ ⟨T,K⟩ => ⟨T,K.same rfl rfl⟩
  spend := fun state _ => state
  install := fun ⟨T,K⟩ call => (pass_install T K plans call).1
  publish := fun ⟨T,K⟩ call => by
    obtain ⟨T1,G⟩ := T.publish call
    exact ⟨T1,K.grow G.any⟩
  turn := fun ⟨T,K⟩ call => by
    obtain ⟨T1,G⟩ := pass_alias T call
    exact ⟨T1,K.grow G.any⟩

/-- A new rewrite keeps no row list. -/
theorem blank_kept (new : rewrite.Rewrites.empty = .ok e) : Kept S N Shut g e := by
  unfold rewrite.Rewrites.empty at new
  obtain ⟨_,_,new⟩ := returned new
  obtain ⟨_,_,new⟩ := returned new
  obtain ⟨t,table,new⟩ := returned new
  obtain ⟨_,_,new⟩ := returned new
  cases Result.ok_injective new
  unfold catalog.Table.new at table
  obtain ⟨_,_,table⟩ := returned table
  cases Result.ok_injective table
  exact ⟨by simp,by simp⟩

/-- **The program of a metered rewrite.** -/
theorem applied_pass {fs : «structure».Facts} (P : Sited S N Shut g m)
    (blank : Row S N Shut g 0#usize)
    (low : s.finished = true → ∀ v ∈ s.system.rows.val, ∀ n ∈ v.val, n.val < N)
    (plans : s.finished = true → ∀ x ∈ s.plans.val, Q x.parameters)
    (call : katlang_kernel.rewrite.apply g m sc fs s x = .ok (e,h,u,y)) : Pass S N Q g h u := by
  by_cases done : s.finished = true
  · exact ((passes (plans done)).applied (fun _ ⟨T,K⟩ => ⟨T,K.same rfl rfl⟩) low
      (fun _ new => ⟨.start P blank,blank_kept new⟩) call).1
  · unfold katlang_kernel.rewrite.apply at call
    obtain ⟨_,_,call⟩ := returned call
    rw [ite_eq_right done] at call
    cases Result.ok_injective call
    exact .start P blank

end RustM4.Configured.SourceKeeping
