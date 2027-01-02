import Proofs.M4.SourceKeepingCalls

/-! The metered rewrite of one occurrence. Forwarding reads a caller and its callee, and only the
builder of the forwarded arguments and the new call touch the program. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open Access.Root
open SourceRecording hiding supplied_work new_work made_demanded made_part made_build made_occurrence

variable {S : graph.Node → Prop} {N : Nat} {O : Nat → Prop} {g h : graph.Graph}
  {m u : overlay.Map} {n z w : graph.Node} {r : graph.Rows} {i : graph.Instance}
  {e f : rewrite.Rewrites} {b out : katlang_kernel.rewrite.Builder} {x y : budget.Meter} {sc : scope.Scopes}
  {s : signature.Selection} {d : signature.seal.Demand}

private theorem passed {α β : Type} {P : β → Prop} {t : Result α} {k : α → Result β}
    (tail : ∀ a, Returns P (k a)) : Returns P (Aeneas.Std.bind t k) := by
  intro v get
  obtain ⟨a,_,step⟩ := returned get
  exact tail a v step

private theorem ended {α : Type} {P : α → Prop} {a : α} (done : P a) : Returns P (.ok a) := by
  intro b get
  cases Result.ok_injective get
  exact done

/-- The kept row lists of two rewrites are the same. -/
private def Alike (e f : rewrite.Rewrites) : Prop :=
  f.bundles = e.bundles ∧ f.arranged = e.arranged

private theorem ordinary_same {ps : graph.Patterns} :
    Returns (fun q => Alike e q.1) (rewrite.forward.Rewrites.ordinary e g sc i ps x) := by
  unfold rewrite.forward.Rewrites.ordinary
  refine passed fun items => passed fun ⟨x1,plain⟩ => ?_
  simp only [uncurry_apply_pair]
  split
  · refine passed fun ⟨b1,x2⟩ => ?_
    simp only [uncurry_apply_pair]
    split
    · refine passed fun names => passed fun q => ?_
      simp only [Access.Placement.Pass.uncurryPair]
      split
      · exact ended ⟨rfl,rfl⟩
      · refine passed fun q => ?_
        simp only [Access.Placement.Pass.uncurryPair]
        exact ended ⟨rfl,rfl⟩
    · exact ended ⟨rfl,rfl⟩
  · exact ended ⟨rfl,rfl⟩

private theorem refused_same :
    Returns (fun q => Alike e q.2.1)
      (rewrite.forward.Rewrites.refused_ordinary e g sc i d x) := by
  unfold rewrite.forward.Rewrites.refused_ordinary
  refine passed fun level => ?_
  split
  · exact ended ⟨rfl,rfl⟩
  refine passed fun row => passed fun b1 => ?_
  split
  swap
  · exact ended ⟨rfl,rfl⟩
  refine passed fun b2 => ?_
  split
  swap
  · exact ended ⟨rfl,rfl⟩
  dsimp only
  split
  · exact ended ⟨rfl,rfl⟩
  refine passed fun items => passed fun flat => ?_
  split
  swap
  · exact ended ⟨rfl,rfl⟩
  refine passed fun o => ?_
  intro q call
  obtain ⟨⟨e1,x1⟩,make,call⟩ := returned call
  have same : Alike e e1 := by
    split at make
    · exact ordinary_same _ make
    · cases Result.ok_injective make
      exact ⟨rfl,rfl⟩
  simp only [uncurry_apply_pair] at call
  suffices all : Returns (fun q : Bool × rewrite.Rewrites × budget.Meter => Alike e1 q.2.1) _ from
    ⟨(all q call).1.trans same.1,(all q call).2.trans same.2⟩
  refine passed fun o1 => ?_
  split
  · exact ended ⟨rfl,rfl⟩
  refine passed fun ⟨count,x2⟩ => ?_
  simp only [uncurry_apply_pair]
  split
  · exact ended ⟨rfl,rfl⟩
  split
  · exact ended ⟨rfl,rfl⟩
  refine passed fun ⟨b4,x3⟩ => ?_
  simp only [uncurry_apply_pair]
  split
  · exact passed fun v => ended ⟨rfl,rfl⟩
  · exact ended ⟨rfl,rfl⟩

private theorem grouped_work : ∀ (b : katlang_kernel.rewrite.Builder) c,
    Returns (fun q => q.work = b.work) (katlang_kernel.rewrite.forward.Builder.group_loop g b i c) := by
  apply katlang_kernel.rewrite.forward.Builder.group_loop.fixpoint_induct g i
    (motive := fun loop => ∀ (b : katlang_kernel.rewrite.Builder) c, Returns (fun q => q.work = b.work) (loop b c))
  · frame_admissible
  intro loop ih b c q call
  dsimp only at call
  obtain ⟨⟨o,c1⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  cases o with
  | none =>
    cases Result.ok_injective call
    rfl
  | some p =>
    cases kind : p.kind with
    | Bind a =>
      simp only [kind] at call
      obtain ⟨b1,supply,call⟩ := returned call
      exact (ih b1 c1 q call).trans (supplied_work supply)
    | _ =>
      simp only [kind] at call
      exact ih b c1 q call

set_option maxHeartbeats 1000000 in
private theorem arguments_work (v l o v1 i1 i2 t c v3 own first) (items : Slice graph.Pattern) :
    ∀ v2 x missing (b : katlang_kernel.rewrite.Builder) supplied j,
      Returns (fun q => q.2.2.1.work = b.work)
        (katlang_kernel.rewrite.forward.Rewrites.arguments_loop v l o v1 v2 i1 i2 t c v3 g sc i x own missing b
          supplied first items j) := by
  apply katlang_kernel.rewrite.forward.Rewrites.arguments_loop.fixpoint_induct v l o v1 i1 i2 t c v3 g sc i own
    first items
    (motive := fun loop => ∀ v2 x missing (b : katlang_kernel.rewrite.Builder) supplied j,
      Returns (fun q => q.2.2.1.work = b.work) (loop v2 x missing b supplied j))
  · frame_admissible
  intro loop ih v2 x missing b supplied j
  dsimp only
  split
  swap
  · exact ended rfl
  split
  swap
  · exact ended rfl
  refine passed fun ⟨b3,x1⟩ => ?_
  simp only [uncurry_apply_pair]
  intro q call
  obtain ⟨⟨v4,x2,missing1,b4,supplied1⟩,make,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨j1,_,call⟩ := returned call
  refine (ih _ _ _ _ _ _ q call).trans ?_
  suffices all : Returns (fun q : alloc.vec.Vec rewrite.forward.Omission × budget.Meter ×
    catalog.Catalog × katlang_kernel.rewrite.Builder × Bool => q.2.2.2.1.work = b.work) _ from all _ make
  split
  swap
  · exact ended rfl
  refine passed fun o1 => ?_
  cases o1 with
  | none => exact ended rfl
  | some p =>
    refine passed fun verdict => ?_
    cases verdict with
    | Reuse src =>
      intro q call
      obtain ⟨b5,make,call⟩ := returned call
      cases Result.ok_injective call
      cases kind : p.kind with
      | Bind a =>
        simp only [kind] at make
        exact supplied_work make
      | _ =>
        simp only [kind] at make
        cases Result.ok_injective make
        rfl
    | Structure =>
      intro q call
      obtain ⟨o2,_,call⟩ := returned call
      obtain ⟨b5,make,call⟩ := returned call
      cases Result.ok_injective call
      cases o2 with
      | none =>
        cases Result.ok_injective make
        rfl
      | some ps =>
        dsimp only at make
        unfold katlang_kernel.rewrite.forward.Builder.group at make
        obtain ⟨c,_,make⟩ := returned make
        exact grouped_work _ _ _ make
    | Omit => exact ended rfl
    | Missing bound =>
      refine passed fun k => passed fun ⟨⟨_,b5⟩,c1⟩ => ?_
      simp only [uncurry_apply_pair]
      refine passed fun ⟨_,_,_⟩ => ?_
      simp only [uncurry_apply_pair]
      exact ended rfl

private theorem made_arguments {o : Option katlang_kernel.rewrite.Builder}
    (call : katlang_kernel.rewrite.forward.Rewrites.arguments e g sc i d x = .ok (o,f,y)) :
    Alike e f ∧ ∀ b, o = some b → Stack b.work [] := by
  unfold katlang_kernel.rewrite.forward.Rewrites.arguments at call
  obtain ⟨⟨b1,e1,x1⟩,refuse,call⟩ := returned call
  have same := refused_same _ refuse
  simp only [uncurry_apply_pair] at call
  split at call
  · cases Result.ok_injective call
    exact ⟨same,nofun⟩
  split at call
  · cases Result.ok_injective call
    exact ⟨same,nofun⟩
  obtain ⟨own,_,call⟩ := returned call
  obtain ⟨missing,_,call⟩ := returned call
  obtain ⟨b2,new,call⟩ := returned call
  obtain ⟨items,_,call⟩ := returned call
  obtain ⟨⟨v,x2,b3,supplied⟩,loop,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  have work : b3.work = b2.work := arguments_work _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ loop
  split at call
  · obtain ⟨k,_,call⟩ := returned call
    obtain ⟨v1,_,call⟩ := returned call
    cases Result.ok_injective call
    exact ⟨same,nofun⟩
  split at call
  · split at call
    · cases Result.ok_injective call
      exact ⟨same,nofun⟩
    · cases Result.ok_injective call
      refine ⟨same,fun b eq => ?_⟩
      cases eq
      exact work ▸ new_work new
  · cases Result.ok_injective call
    exact ⟨same,nofun⟩

private theorem made_forward (P : Sited S N O g m) (K : Kept S N O g e)
    (call : katlang_kernel.rewrite.forward.Rewrites.forward e g m sc s (i,n) x = .ok (z,f,h,u,y)) :
    Step S N O g h u ∧ Kept S N O h f ∧ (Good S N O g n → Good S N O h z) := by
  have stay {e1 : rewrite.Rewrites} {y1 : budget.Meter} (same : Alike e e1)
      (call : (.ok (n,e1,g,m,y1) :
        Result (graph.Node × rewrite.Rewrites × graph.Graph × overlay.Map × budget.Meter)) =
        .ok (z,f,h,u,y)) :
      Step S N O g h u ∧ Kept S N O h f ∧ (Good S N O g n → Good S N O h z) := by
    cases Result.ok_injective call
    exact ⟨.refl P,K.same same.1 same.2,id⟩
  unfold katlang_kernel.rewrite.forward.Rewrites.forward at call
  dsimp only at call
  obtain ⟨usage,_,call⟩ := returned call
  cases role : usage.callee with
  | none =>
    simp only [role] at call
    exact stay ⟨rfl,rfl⟩ call
  | some callee =>
    simp only [role] at call
    obtain ⟨closed,_,call⟩ := returned call
    obtain ⟨⟨n1,lone⟩,pick,rest⟩ := returned call
    clear call
    simp only [uncurry_apply_pair] at rest
    have same : n1 = n := by
      suffices all : Returns (fun q : graph.Node × Bool => q.1 = n) _ from all _ pick
      split
      swap
      · exact ended rfl
      refine passed fun l => ?_
      split
      swap
      · exact ended rfl
      refine passed fun a => passed fun o => ?_
      cases o with
      | none => exact ended rfl
      | some row => exact passed fun b1 => ended rfl
    subst same
    have calls (call : (do
        let o ← signature.seal.Selection.contract s callee
        match o with
        | none => ok (n1,e,g,m,x)
        | some patterns =>
          let s1 ← graph.Graph.items g patterns
          let b ← core.slice.Slice.is_empty s1
          if b
          then ok (n1,e,g,m,x)
          else
            let (o1,self1,meter1) ←
              katlang_kernel.rewrite.forward.Rewrites.arguments e g sc i
                { reference := n1, callee, patterns } x
            match o1 with
            | none => ok (n1,self1,g,m,meter1)
            | some builder =>
              let (args,_,arena1,map1) ← katlang_kernel.rewrite.Builder.build builder g m patterns
              let (call,arena2,map2) ← rewrite.invoke arena1 map1 n1 args
              let v ←
                alloc.vec.Vec.push self1.applications
                  ({ owner := i, demand := { reference := n1, callee, patterns }, call,
                     arguments := args, forwarding := true } : rewrite.Application)
              ok (call,{ self1 with applications := v },arena2,map2,meter1)) = .ok (z,f,h,u,y)) :
        Step S N O g h u ∧ Kept S N O h f ∧ (Good S N O g n1 → Good S N O h z) := by
      obtain ⟨o,_,call⟩ := returned call
      cases o with
      | none => exact stay ⟨rfl,rfl⟩ call
      | some ps =>
        dsimp only at call
        obtain ⟨s1,_,call⟩ := returned call
        obtain ⟨b1,_,call⟩ := returned call
        split at call
        · exact stay ⟨rfl,rfl⟩ call
        obtain ⟨⟨o1,e1,x1⟩,arguments,call⟩ := returned call
        dsimp only at call
        obtain ⟨same,work⟩ := made_arguments arguments
        cases o1 with
        | none => exact stay same call
        | some b2 =>
          dsimp only at call
          obtain ⟨⟨args,b3,g1,m1⟩,build,call⟩ := returned call
          dsimp only at call
          obtain ⟨⟨c,g2,m2⟩,invoke,call⟩ := returned call
          dsimp only at call
          obtain ⟨v,_,call⟩ := returned call
          cases Result.ok_injective call
          obtain ⟨one,row⟩ := made_build P (work _ rfl) build
          obtain ⟨two,good⟩ := made_invoke one.placed invoke
          exact ⟨one.trans two,((K.same same.1 same.2).grow (one.trans two).grows).same rfl rfl,
            fun fine => good (fine.grow one.grows) row⟩
    obtain ⟨sig,_,call⟩ := returned rest
    cases sig with
    | Known k =>
      dsimp only at call
      split at call
      · exact calls call
      · exact stay ⟨rfl,rfl⟩ call
    | Absent =>
      dsimp only at call
      split at call
      · exact calls call
      · exact stay ⟨rfl,rfl⟩ call
    | Family why =>
      dsimp only at call
      split at call
      · obtain ⟨⟨b1,x1⟩,_,call⟩ := returned call
        simp only [uncurry_apply_pair] at call
        split at call
        · obtain ⟨v,_,call⟩ := returned call
          exact stay (e1 := { e with issues := v }) ⟨rfl,rfl⟩ call
        · exact stay ⟨rfl,rfl⟩ call
      split at call
      · exact stay ⟨rfl,rfl⟩ call
      obtain ⟨b1,_,call⟩ := returned call
      split at call
      · obtain ⟨⟨b1,x1⟩,_,call⟩ := returned call
        simp only [uncurry_apply_pair] at call
        split at call
        · obtain ⟨v,_,call⟩ := returned call
          exact stay (e1 := { e with issues := v }) ⟨rfl,rfl⟩ call
        · exact stay ⟨rfl,rfl⟩ call
      · exact stay ⟨rfl,rfl⟩ call

/-- One occurrence of a rewrite. -/
theorem made_occurrence (P : Sited S N O g m) (K : Kept S N O g e) (low : n.val < N)
    (call : katlang_kernel.rewrite.Rewrites.occurrence e g m sc s (i,n) x = .ok (f,h,u,y)) :
    Step S N O g h u ∧ Kept S N O h f := by
  unfold katlang_kernel.rewrite.Rewrites.occurrence at call
  obtain ⟨first,_,call⟩ := returned call
  obtain ⟨usage,_,call⟩ := returned call
  obtain ⟨⟨m1,certain⟩,guard,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  have P1 : Sited S N O g m1 := by
    cases miss : usage.miss_guard with
    | none =>
      simp only [miss] at guard
      cases Result.ok_injective guard
      exact P
    | some k =>
      simp only [miss] at guard
      obtain ⟨b1,_,guard⟩ := returned guard
      split at guard
      · obtain ⟨m2,confirm,guard⟩ := returned guard
        cases Result.ok_injective guard
        exact P.confirm confirm
      · cases Result.ok_injective guard
        exact P
  obtain ⟨⟨o1,e1,g1,m2,x1⟩,forward,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨T1,K1,good1⟩ := made_forward P1 K forward
  obtain ⟨⟨g2,m3,o2⟩,copy,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  have next : Step S N O g g2 m3 ∧ (Good S N O g n → Good S N O g2 o2) := by
    split at copy
    · obtain ⟨⟨o3,m4,g3⟩,children,copy⟩ := returned copy
      cases Result.ok_injective copy
      obtain ⟨T2,good2⟩ := copied T1.placed children
      exact ⟨T1.trans T2,fun fine => good2 (fine.grow T1.grows)⟩
    · cases Result.ok_injective copy
      exact ⟨T1,good1⟩
  obtain ⟨T2,good2⟩ := next
  have K2 : Kept S N O g2 e1 := by
    split at copy
    · obtain ⟨⟨o3,m4,g3⟩,children,copy⟩ := returned copy
      cases Result.ok_injective copy
      exact K1.grow (copied T1.placed children).1.grows
    · cases Result.ok_injective copy
      exact K1
  obtain ⟨m4,mark,call⟩ := returned call
  have P4 : Sited S N O g2 m4 := by
    split at mark
    · obtain ⟨p,_,mark⟩ := returned mark
      obtain ⟨q,_,mark⟩ := returned mark
      exact T2.placed.stamp mark
    · cases Result.ok_injective mark
      exact T2.placed
  obtain ⟨⟨o3,e2,g3,m5,x2⟩,demanded,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨T3,K3,row⟩ := made_demanded P4 K2 demanded
  obtain ⟨⟨e3,g4,m6,o4⟩,insert,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  have next : Step S N O g3 g4 m6 ∧ Kept S N O g4 e3 ∧ (Good S N O g n → Good S N O g4 o4) := by
    cases o3 with
    | none =>
      cases Result.ok_injective insert
      exact ⟨.refl T3.placed,K3,fun fine => (good2 fine).grow T3.grows⟩
    | some q =>
      obtain ⟨d,args⟩ := q
      dsimp only at insert
      obtain ⟨⟨o5,e4,g5,m7⟩,add,insert⟩ := returned insert
      cases Result.ok_injective insert
      obtain ⟨T4,K4,good4⟩ := made_insert T3.placed K3 add
      exact ⟨T4,K4,fun fine => good4 ((good2 fine).grow T3.grows) (row _ _ rfl)⟩
  obtain ⟨T4,K4,good4⟩ := next
  obtain ⟨⟨o5,g5,m7⟩,lift_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  obtain ⟨T5,good5⟩ := made_lifted T4.placed lift_
  obtain ⟨⟨g6,m8,o6⟩,marker,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  have next : Step S N O g5 g6 m8 ∧ (Good S N O g n → Good S N O g6 o6) := by
    have stay (marker : (.ok (g5,m7,o5) : Result (graph.Graph × overlay.Map × graph.Node)) =
        .ok (g6,m8,o6)) : Step S N O g5 g6 m8 ∧ (Good S N O g n → Good S N O g6 o6) := by
      cases Result.ok_injective marker
      exact ⟨.refl T5.placed,fun fine => good5 (good4 fine)⟩
    cases mark : usage.marker with
    | none =>
      simp only [mark] at marker
      exact stay marker
    | some k =>
      simp only [mark] at marker
      obtain ⟨b1,_,marker⟩ := returned marker
      split at marker
      · obtain ⟨o7,_,marker⟩ := returned marker
        cases o7 with
        | none => exact stay marker
        | some raw =>
          dsimp only at marker
          obtain ⟨o8,_,marker⟩ := returned marker
          obtain ⟨b2,_,marker⟩ := returned marker
          split at marker
          · obtain ⟨⟨o9,m9,g7⟩,spread,marker⟩ := returned marker
            cases Result.ok_injective marker
            have made := made_spread T5.placed spread
            exact ⟨made.toStep,fun fine => made.good nofun (fine_one rfl rfl (good5 (good4 fine)))⟩
          · exact stay marker
      · exact stay marker
  obtain ⟨T6,good6⟩ := next
  obtain ⟨m9,replace,call⟩ := returned call
  obtain ⟨last,_,call⟩ := returned call
  obtain ⟨cost,_,call⟩ := returned call
  obtain ⟨⟨_,x3⟩,_,call⟩ := returned call
  cases Result.ok_injective call
  have all : Step S N O g h m8 := (((T2.trans ⟨T3.longer,T3.bodies,T3.placed⟩).trans T4).trans
    T5).trans T6
  have back : Good S N O h n → Good S N O g n := by
    intro fine
    cases fine with
    | old mem => exact .old mem
    | new late => exact absurd low (by omega)
  exact ⟨⟨all.longer,all.bodies,T6.placed.replace low (fun fine => good6 (back fine)) replace⟩,
    K4.grow (T5.trans T6).grows⟩

end RustM4.Configured.SourceKeeping
