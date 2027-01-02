import Proofs.M4.SourceClauseArrivalMerge

/-! Composition pays for the copied groups with newly allocated pattern entries. -/

namespace RustM4.Configured.SourceClauseArrival.Nesting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Access.Root SourceChoosing
open Ownership (total)
open Ownership.HeadLists

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a : graph.Graph} {w u : Nat → Nat} {O : List Nat} {i j : Nat}
  {p q : graph.Pattern} {v z : alloc.vec.Vec graph.Pattern} {ps qs : List graph.Pattern}
  {k l : graph.Patterns} {s : scope.Scopes}

open signature.shapes
variable {debt : Nat} {f : Nat → Nat} {c d : Composition}

def Advances (g : graph.Graph) (w : Nat → Nat) (h : graph.Graph) : Prop :=
  ∃ u, Rates h u [] ∧ More g w h u

theorem Rates.refl (r : Rates g w []) : Advances g w g := ⟨_,r,.refl _ _⟩

private theorem Advances.then_ (first : More a u g w) (last : Advances g w h) : Advances a u h := by
  obtain ⟨_,r,m⟩ := last
  exact ⟨_,r,first.trans m⟩

theorem copied (r : Rates g w []) (run : copy_own g k = .ok v) :
    (∃ z, g.patterns.val[k.val]? = some z) ∧ Links g w [] v.val := by
  have act := run
  unfold copy_own at act
  obtain ⟨_,get,_⟩ := returned act
  obtain ⟨z,read,_⟩ := items get
  obtain ⟨_,call,eq⟩ := SourceScheduledSettlement.finishes (copy_runs (c := k) read)
  cases Result.ok_injective (call.symm.trans run)
  exact ⟨⟨z,read⟩,by rw [eq]; exact r.links _ (List.mem_of_getElem? read)⟩

theorem index (sig : graph.Graph.signature g v = .ok (k,h)) :
    ∃ z, h.patterns.val[k.val]? = some z := by
  obtain ⟨z,rows,eq,_⟩ := grown sig
  exact ⟨_,by rw [rows,eq,List.getElem?_append_right le_rfl,Nat.sub_self]; rfl⟩

theorem moved (r : Rates g w []) (get : ∃ z, g.patterns.val[k.val]? = some z)
    (call : recover g k = .ok h ∨ vote g k = .ok h) : Advances g w h := by
  obtain ⟨_,read⟩ := get
  rcases call with one | two
  · obtain ⟨_,run,e⟩ := SourceScheduledSettlement.finishes (recover_runs (l := k) read)
    cases Result.ok_injective (run.symm.trans one)
    exact ⟨_,r.eased read e⟩
  obtain ⟨_,run,e⟩ := SourceScheduledSettlement.finishes (SourceReplaying.vote_runs (l := k) read)
  cases Result.ok_injective (run.symm.trans two)
  exact ⟨_,r.eased read e⟩

private theorem compose_many (a f s) : ∀ it g c, Free a f debt c g →
    Returns (fun r => Free a f debt r.2 r.1) (compose_loop it g s c) := by
  apply compose_loop.fixpoint_induct s (motive := fun loop =>
    ∀ it g c, Free a f debt c g → Returns (fun r => Free a f debt r.2 r.1) (loop it g c))
  · frame_admissible
  intro loop ih it g c free result call
  dsimp only at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => cases Result.ok_injective call; exact free
  | some =>
    obtain ⟨⟨_,_⟩,merge,call⟩ := returned call
    exact ih _ _ _ (free.merge merge) _ call

private theorem answered {ans} (run : answer g k = .ok ans) : ans.patterns = k := by
  unfold answer at run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  rfl

theorem Rates.priceAnswer {eq ls ans} (r : Rates g w []) (call : signature.shapes.compose g s eq ls = .ok (ans,h)) :
    ∃ u, Rates h u [] ∧ More g w h u ∧
      (∀ v, g.patterns.val[eq.own.val]? = some v → children v.val = [] →
        ans.patterns = eq.own ∨ (ans.patterns.val < h.patterns.val.length ∧ u ans.patterns.val + mass g ≤ mass h)) := by
  unfold signature.shapes.compose at call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,make,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨_,r,.refl _ _,fun _ _ _ => .inl (answered make)⟩
  obtain ⟨⟨c,b⟩,start,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨g',d⟩,many,call⟩ := returned call
  obtain ⟨debt,free,flat⟩ : ∃ t, Free g w t c b ∧
      (∀ v, g.patterns.val[eq.own.val]? = some v → children v.val = [] → t = 0) := by
    unfold Composition.new at start
    obtain ⟨_,copy,start⟩ := returned start
    obtain ⟨_,_,start⟩ := returned start
    obtain ⟨_,_,start⟩ := returned start
    obtain ⟨⟨_,_⟩,sig,start⟩ := returned start
    obtain ⟨_,init,start⟩ := returned start
    cases Result.ok_injective start
    obtain ⟨_,empty,st⟩ := Stack.fresh Step
    cases Result.ok_injective (empty.symm.trans init)
    refine ⟨_,⟨Open.start r (copied r copy).2 sig,st⟩,?_⟩
    intro v read nil
    obtain ⟨_,again,eq⟩ := SourceScheduledSettlement.finishes (copy_runs (c := eq.own) read)
    cases Result.ok_injective (again.symm.trans copy)
    simp [eq,nil,total]
  obtain ⟨⟨price,ok⟩,_⟩ := compose_many g w s _ _ _ free _ many
  have next := ok.rated.relax (List.nil_subset _)
  have step := ok.move
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  simp only at call
  split at call
  · obtain ⟨_,make,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨_,next,step,fun _ _ _ => .inl (answered make)⟩
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,issue,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  suffices later : Advances g' price h by
    obtain ⟨u,last,move⟩ := later
    refine ⟨u,last,step.trans move,fun v read none => .inr ⟨?_,?_⟩⟩
    · exact (ok.inside _ List.mem_cons_self).2.trans_le move.length
    have low := (ok.inside _ List.mem_cons_self).2
    have spent := ok.spent
    simp only [total,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero,
      flat v read none] at spent
    exact (by rw [move.prior _ low]; exact spent.trans move.mass : u d.output.val + mass g ≤ mass h)
  split at issue
  · obtain ⟨_,copy,issue⟩ := returned issue
    obtain ⟨⟨_,_⟩,sig,issue⟩ := returned issue
    obtain ⟨_,repair,issue⟩ := returned issue
    cases Result.ok_injective issue
    obtain ⟨⟨z,read⟩,good⟩ := copied next copy
    obtain ⟨_,last,keep,_⟩ := next.add good sig
    obtain ⟨_,rows,_⟩ := grown sig
    refine Advances.then_ keep (moved last ⟨z,?_⟩ (.inl repair))
    rw [rows,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose,read]
  cases Result.ok_injective issue
  exact next.refl

end RustM4.Configured.SourceClauseArrival.Nesting
