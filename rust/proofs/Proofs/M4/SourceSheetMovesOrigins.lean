import Proofs.M4.SourceSheetMovesPublished
import Proofs.M4.SourceLocatingKeeping

/-! Name retention on the entire arena. As in NoticeBody and
NoticePrepared, include the interrupted branches of both loops.
Only occurrence replaces a place. Neither publication nor the
final alias check writes the overlay. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

open Access.Root

private theorem replace_origins {w s c owner t p}
    (run : rewrite.Rewrites.occurrence w g m s c (owner,n) t = .ok p) :
    Origins m p.2.2.1 := by
  obtain ⟨v,j,keep,put⟩ := Configured.SourceLocating.Keeping.occurrence run
  obtain ⟨q,old,write⟩ := replaced_entry put
  refine origins_trans keep.origins ?_
  intro i x read
  by_cases eq : n.val = i
  · subst i
    cases Option.some.inj (read.symm.trans old)
    rw [write,List.getElem?_set_self (List.getElem?_eq_some_iff.mp old).choose]
    exact ⟨_,rfl,rfl⟩
  exact ⟨_,by rw [write,List.getElem?_set_ne eq]; exact read,rfl⟩

private abbrev Leaves (m : overlay.Map)
    (call : Result (rewrite.Rewrites × graph.Graph × overlay.Map × budget.Meter)) :=
  Returns (fun p => Origins m p.2.2.1) call

set_option maxHeartbeats 850000 in
private theorem bodyLoop (s b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o i5 order) :
    ∀ self arena map meter j,
      Leaves map (rewrite.Rewrites.body_loop1 self arena map s b v v1 i v2 v3 v4 v5 v6 v7 i1 t
        i2 v8 v9 v10 v11 i3 i4 o i5 meter order j) := by
  apply rewrite.Rewrites.body_loop1.fixpoint_induct s b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10
    v11 i3 i4 o i5 order
    (motive := fun loop => ∀ self arena map meter j,
      Leaves map (loop self arena map meter j))
  · frame_admissible
  intro loop ih self arena map meter j
  dsimp only
  intro out run
  split at run
  case' isTrue =>
    split at run
    case' isTrue =>
      obtain ⟨j',_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · exact ih _ _ _ _ _ out run
      obtain ⟨⟨mid,g,r,u⟩,write,run⟩ := returned run
      have moved : Origins map r := replace_origins write
      simp only [uncurry_apply_pair] at run
      split at run
      · exact origins_trans moved (ih {mid with stopped := some (i5,some j')} g r u j' out run)
      exact origins_trans moved (ih mid g r u j' out run)
  all_goals
    cases Result.ok_injective run
    exact (Steady.refl _).origins

private theorem body {self arena map s choices id meter out g map' meter'}
    (call : rewrite.Rewrites.body self arena map s choices id meter = .ok (out,g,map',meter')) :
    Origins map map' := by
  rw [rewrite.Rewrites.body] at call
  obtain ⟨⟨mid,prog⟩,start,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact (Steady.refl _).origins
  obtain ⟨⟨r,_,_,_⟩,loop,call⟩ := returned call
  have valid : Origins map _ :=
    bodyLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact valid

private abbrev Prepared (m : overlay.Map)
    (call : Result (graph.Graph × overlay.Map × budget.Meter × rewrite.Rewrites)) :=
  Returns (fun p => Origins m p.2.1) call

set_option maxHeartbeats 850000 in
private theorem preparedLoop (s f b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2 v8 v9 v10 v11 i3 i4 o) :
    ∀ iter g map meter result,
      Prepared map (rewrite.prepared_loop iter g map s f b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2
        v8 v9 v10 v11 i3 i4 o meter result) := by
  apply rewrite.prepared_loop.fixpoint_induct s f b v v1 i v2 v3 v4 v5 v6 v7 i1 t i2
    v8 v9 v10 v11 i3 i4 o
    (motive := fun loop => ∀ iter g map meter result,
      Prepared map (loop iter g map meter result))
  · frame_admissible
  intro loop ih iter g map meter result
  dsimp only
  intro out run
  obtain ⟨⟨_,it⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  · cases Result.ok_injective run
    exact (Steady.refl _).origins
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · exact ih it g map meter result out run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact (Steady.refl _).origins
  obtain ⟨⟨r,h,u,m⟩,write,run⟩ := returned run
  have valid := body write
  obtain ⟨k,convert,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact valid
  exact origins_trans valid (ih it k u m r out run)

private theorem prepared {g map s f choices meter result g' map' meter' result'}
    (call : rewrite.prepared g map s f choices meter result = .ok (g',map',meter',result')) :
    Origins map map' := by
  rw [rewrite.prepared] at call
  obtain ⟨_,_,call⟩ := returned call
  exact preparedLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ call

theorem rewrite_origins {g map s f choices meter result g' map' meter'}
    (call : rewrite.apply g map s f choices meter = .ok (result,g',map',meter')) :
    Origins map map' := by
  rw [rewrite.apply] at call
  obtain ⟨_,init,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    split at call
    · cases Result.ok_injective call
      exact (Steady.refl _).origins
    obtain ⟨⟨_,_,_,_⟩,step,call⟩ := returned call
    cases Result.ok_injective call
    exact prepared step
  cases Result.ok_injective call
  exact (Steady.refl _).origins

variable {o : Opening}

/-- Name obligations can be discharged without having to classify the
addresses as detected, demanded or left over from source lowering. -/
theorem rewrite_names (q : Edited o) (v : Move)
    (fixed : ∀ (n : graph.Node) x k, q.k.nodes.val[n.val]? = some x →
      (x.term = .Read k ∨ x.term = .Parameter k) → v.node n = n) : Names q v := by
  rintro i n x k ⟨p,hit,written⟩ get spell
  rw [fixed n x k get spell]
  obtain ⟨y,read,same⟩ := rewrite_origins q.applyStep _ _ hit
  exact ⟨⟨y,read,same.trans written⟩,x,q.kept.tables.1 _ _ get,rfl⟩

end RustM4.Sheet.SourceSheetMoves
