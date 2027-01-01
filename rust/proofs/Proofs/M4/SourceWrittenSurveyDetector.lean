import Proofs.M4.SourceWrittenSurveyCopy

/-! Follow the actual detector. Each copy uses the current outputs of
its children. For retained addresses the child positions agree, including
the indices of the arguments after the receiver and fallback. -/

namespace RustM4.Configured.SourceWrittenSurvey.Detection

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership
open SourceScheduledRewriting (place_edit)
open SourceScheduledResolution (Whole)
open SourceScheduledSettlement (iter_runs finishes)
open SourceSettling (Placed Grows Ready)
open SourceScheduledChecks (Deep)
open SourceLocating (Steady Out Origins before stamped replaced_entry)
open Access.Root (appended)

variable {b g h c : graph.Graph} {m u v : overlay.Map} {s : scope.Scopes}
  {n o : graph.Node} {k : Nat} {f : «structure».Facts} {d : Forest b}

open Lean Elab Term Meta in
/-- Use the individual table operations in the existing detection proof. -/
local elab "copy_step% " path:ident+ : term => do
  let mut owner := ``SourceLocating.detection_holds
  for part in #[mkIdent `levels_of,mkIdent `level_of,mkIdent `occurrences_of,mkIdent `detected] ++ path do
    let some proof := (← getConstInfo owner).value? true
      | throwError "expected a proof for {owner}"
    let #[decl] := proof.getUsedConstants.filter (fun n => isPrivateName n &&
        n.getPrefix ++ part.getId == n) | throwError "expected one {part} in {owner}"
    owner := decl
  mkConstWithFreshMVarLevels owner

structure Copies (d : Forest b) (m : overlay.Map) (g : graph.Graph) : Prop where
  grow : Grows b g
  own : ∀ n : graph.Node, n.val < b.nodes.val.length →
    ∃ p, m.places.val[n.val]? = some p ∧ p.origin = .Written n ∧ p.rewritten = p.detected
  outputs : ∀ n z k, Deep b k n → Out m n z → Copy d m g n z

structure Next (d : Forest b) (m : overlay.Map) (g : graph.Graph) (n o : graph.Node)
    (u : overlay.Map) (h : graph.Graph) : Prop where
  grow : Grows g h
  kept : Steady m u
  copy : ∀ k, Deep b k n → Copy d u h n o

private def Pair (m : overlay.Map) (x y : Address) : Prop :=
  Out m x.1 y.1 ∧ x.2 = y.2

private theorem tagged_pairs {p} {xs ys : List graph.Node} (pairs : List.Forall₂ (Out m) xs ys) :
    List.Forall₂ (Pair m) (xs.map (tagged p)) (ys.map (tagged p)) := by
  induction pairs with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h,rfl⟩ ih

private theorem arguments_pairs {xs ys : List graph.Node} (pairs : List.Forall₂ (Out m) xs ys) :
    List.Forall₂ (Pair m) (arguments xs) (arguments ys) := by
  have all : ∀ j, List.Forall₂ (Pair m)
      ((xs.zipIdx j).map fun x => (x.1,.inl x.2)) ((ys.zipIdx j).map fun y => (y.1,.inl y.2)) := by
    induction pairs with
    | nil => intro j; exact .nil
    | cons h _ ih => intro j; exact .cons ⟨h,rfl⟩ (ih (j+1))
  exact all 0

private theorem child_pairs {es ds} (fit : Copies d m g) (kept : Steady m u) (grow : Grows g h)
    (pairs : List.Forall₂ (Pair m) es ds) (deep : ∀ x ∈ es, Deep b k x.1) :
    List.Forall₂ (fun x y : Address => Copy d u h x.1 y.1 ∧ x.2 = y.2) es ds := by
  induction pairs with
  | nil => exact .nil
  | cons one _ ih =>
    exact .cons ⟨(fit.outputs _ _ k (deep _ List.mem_cons_self) one.1).later kept.origins grow,one.2⟩
      (ih fun _ mem => deep _ (List.mem_cons_of_mem _ mem))

private theorem rebuilt {t : graph.Term} {e es ds}
    (fit : Copies d m g) (row : Grows g c)
    (read : b.nodes.val[n.val]? = some e) (parts : children b e.term = some es)
    (run : overlay.Map.from m c n t = .ok (o,u,h))
    (new : children c t = some ds) (pairs : List.Forall₂ (Pair m) es ds) :
    Next d m g n o u h := by
  obtain ⟨x,_,place,nodes,grow,_,_,kept,p,q,old,now,_,source⟩ :=
    (copy_step% rebuilt grafted) run
  obtain ⟨_,hit,origin,_⟩ := fit.own n (List.getElem?_eq_some_iff.mp read).choose
  cases Option.some.inj (hit.symm.trans old)
  refine ⟨row.trans grow,kept,fun k deep => ?_⟩
  obtain ⟨k,rfl,xs,list,below⟩ := deep.parts read
  cases Option.some.inj (parts.symm.trans list)
  exact Copy.node (a := {x with term := t}) read parts (.source now (source.trans origin))
    (by rw [nodes,place]; simp) (grow.parts new) (child_pairs fit kept (row.trans grow) pairs below)

private theorem remained {e} (fit : Copies d m g)
    (read : b.nodes.val[n.val]? = some e) (leaf : children b e.term = some []) :
    Next d m g n n m g := by
  obtain ⟨_,hit,origin,_⟩ := fit.own n (List.getElem?_eq_some_iff.mp read).choose
  exact ⟨.refl _,.refl _,fun _ _ => Copy.node read leaf (.source hit origin)
    (before fit.grow.nodes read) (fit.grow.parts leaf) .nil⟩

set_option maxHeartbeats 400000 in
private theorem copied (fit : Copies d m g)
    (whole : Whole b n) (run : overlay.Map.children m g n = .ok (o,u,h)) :
    Next d m g n o u h := by
  cases whole.written with
  | @intro _ _ e read _ _ _ _ _ =>
    obtain ⟨es,parts⟩ := whole.parts read
    unfold overlay.Map.children at run
    rw [(Admit.expr_iff ..).mpr (before fit.grow.nodes read),bind_ok] at run
    have ordered := parts
    cases form : e.term with
    | Number | Text | Boolean | Empty | Read | Parameter | Hole | Block =>
      rw [form] at run
      dsimp only at run
      obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
      exact remained fit read (by rw [form]; rfl)
    | Grace inner left right =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
      cases Option.some.inj parts
      refine ⟨.refl _,.refl _,fun k deep => ?_⟩
      obtain ⟨k,rfl,xs,list,below⟩ := deep.parts read
      rw [form] at list
      cases Option.some.inj list
      exact Copy.grace read form (fit.outputs _ _ k (below _ List.mem_cons_self)
        ((copy_step% copied output_of) out))
    | Capture r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨v',w,now,new,pairs,grow,_,_⟩ := (copy_step% copied bundled) row
      cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
      exact rebuilt fit grow read ordered run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩) (tagged_pairs pairs)
    | List r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨v',w,now,new,pairs,grow,_,_⟩ := (copy_step% copied bundled) row
      cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
      exact rebuilt fit grow read ordered run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩) (tagged_pairs pairs)
    | Call x r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨v',w,now,new,pairs,grow,_,_⟩ := (copy_step% copied bundled) row
      cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
      exact rebuilt fit grow read ordered run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩)
        (.cons ⟨(copy_step% copied output_of) out,rfl⟩ (arguments_pairs pairs))
    | Select x r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨v',w,now,new,pairs,grow,_,_⟩ := (copy_step% copied bundled) row
      cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
      exact rebuilt fit grow read ordered run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩)
        (.cons ⟨(copy_step% copied output_of) out,rfl⟩ (tagged_pairs pairs))
    | Comparison x r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨⟨q,c⟩,row,run⟩ := returned run
      obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
      obtain ⟨w,new,pairs,grow,_,_⟩ := (copy_step% copied compared) (before fit.grow.links old) row
      exact rebuilt fit grow read ordered run
        (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩)
        (.cons ⟨(copy_step% copied output_of) out,rfl⟩ (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
            (pairs.imp fun _ _ h => ⟨h,rfl⟩))))
    | Spread x r =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      cases Option.some.inj parts
      exact rebuilt fit (.refl g) read ordered run rfl
        (.cons ⟨(copy_step% copied output_of) out,rfl⟩ .nil)
    | Unary op x =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      cases Option.some.inj parts
      exact rebuilt fit (.refl g) read ordered run rfl
        (.cons ⟨(copy_step% copied output_of) out,rfl⟩ .nil)
    | Binary op x y =>
      rw [form] at run parts
      dsimp only at run
      obtain ⟨z,out,run⟩ := returned run
      obtain ⟨z',out',run⟩ := returned run
      cases Option.some.inj parts
      exact rebuilt fit (.refl g) read ordered run rfl
        (.cons ⟨(copy_step% copied output_of) out,rfl⟩ (.cons ⟨(copy_step% copied output_of) out',rfl⟩ .nil))
    | Dot x word site args fall =>
      rw [form] at run parts
      dsimp only at run
      cases args with
      | none =>
        dsimp only at run
        rw [bind_ok] at run
        simp only [uncurry_apply_pair] at run
        obtain ⟨z,out,run⟩ := returned run
        obtain ⟨z',out',run⟩ := returned run
        cases Option.some.inj parts
        exact rebuilt fit (.refl g) read ordered run rfl
          (.cons ⟨(copy_step% copied output_of) out,rfl⟩ (.cons ⟨(copy_step% copied output_of) out',rfl⟩ .nil))
      | some r =>
        dsimp only at run
        obtain ⟨⟨c,slots⟩,pick,run⟩ := returned run
        obtain ⟨⟨q,c'⟩,row,pick⟩ := returned pick
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective pick)
        simp only [uncurry_apply_pair] at run
        obtain ⟨z,out,run⟩ := returned run
        obtain ⟨z',out',run⟩ := returned run
        obtain ⟨v,old,rfl⟩ := Option.map_eq_some_iff.mp parts
        obtain ⟨v',w,now,new,pairs,grow,_,_⟩ := (copy_step% copied bundled) row
        cases Option.some.inj ((before fit.grow.rows old).symm.trans now)
        exact rebuilt fit grow read ordered run
          (Option.map_eq_some_iff.mpr ⟨w,new,rfl⟩)
          (.cons ⟨(copy_step% copied output_of) out,rfl⟩
            (.cons ⟨(copy_step% copied output_of) out',rfl⟩ (arguments_pairs pairs)))

private theorem list_copies {xs ys} (fit : Copies d m g) (kept : Steady m u)
    (grow : Grows g h) (pairs : List.Forall₂ (Out m) xs ys)
    (deep : ∀ x ∈ xs, Deep b k x) : List.Forall₂ (Copy d u h) xs ys := by
  induction pairs with
  | nil => exact .nil
  | cons one _ ih =>
    exact .cons ((fit.outputs _ _ k (deep _ List.mem_cons_self) one).later kept.origins grow)
      (ih fun _ mem => deep _ (List.mem_cons_of_mem _ mem))

/-- The two nodes introduced when lowering a dot are consecutive.
The new argument row preserves the order after that spread. -/
private theorem lowered_of {e recv word site args fall l} (fit : Copies d m g)
    (read : b.nodes.val[n.val]? = some e) (form : e.term = .Dot recv word site args fall)
    {es} (parts : children b e.term = some es)
    (run : overlay.Map.lowered m g n l recv fall args = .ok (o,u,h)) :
    Next d m g n o u h := by
  unfold overlay.Map.lowered at run
  obtain ⟨callee,calleeOut,run⟩ := returned run
  obtain ⟨target,targetOut,run⟩ := returned run
  obtain ⟨⟨z,u1,g1⟩,spread,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨slots,push,run⟩ := returned run
  have slots' : slots.val = [z] := by rw [appended push]; simp
  obtain ⟨place,⟨x1,x2,nodes⟩,grow,flat,size,kept,pz,hereZ,sourceZ⟩ :=
    (copy_step% edged lowered_of spread_of) spread
  have low := (List.getElem?_eq_some_iff.mp read).choose
  have finish : ∀ (list : alloc.vec.Vec graph.Node) (xs ys : List graph.Node),
      list.val = z :: ys → List.Forall₂ (Out u1) xs ys →
      es = tagged .Receiver recv :: tagged .Fallback fall :: arguments xs → (do
        let (a,c) ← graph.Graph.bundle g1 list
        overlay.Map.from u1 c n (.Call callee a)) = .ok (o,u,h) → Next d m g n o u h := by
    intro list xs ys value pairs shape run
    obtain ⟨⟨a,c⟩,row,run⟩ := returned run
    unfold graph.Graph.bundle at row
    obtain ⟨rs,put,row⟩ := returned row
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective row)
    have rows := appended put
    obtain ⟨y0,_,at_,more,grow2,flat2,size2,kept2,p,q,old,now,self,source⟩ :=
      (copy_step% rebuilt grafted) run
    have mid : Grows g1 {g1 with rows := rs} :=
      ⟨List.prefix_refl _,⟨[list],rows.symm⟩,List.prefix_refl _,rfl,rfl⟩
    have tail := mid.trans grow2
    obtain ⟨p0,old0,origin,_⟩ := fit.own n low
    obtain ⟨p1,old1,_,_,same1⟩ := kept _ _ old0
    cases Option.some.inj (old1.symm.trans old)
    have origin := source.trans (same1.trans origin)
    have all := kept.trans kept2
    have whole := grow.trans tail
    refine ⟨whole,all,fun k deep => ?_⟩
    obtain ⟨k,rfl,xs',list',below⟩ := deep.parts read
    cases Option.some.inj (parts.symm.trans list')
    subst shape
    have memF : tagged .Fallback fall ∈
        tagged .Receiver recv :: tagged .Fallback fall :: arguments xs :=
      List.mem_cons_of_mem _ List.mem_cons_self
    have first := (fit.outputs _ _ k (below _ memF) ((copy_step% copied output_of) calleeOut)).later all.origins whole
    have second := (fit.outputs _ _ k (below _ List.mem_cons_self)
      ((copy_step% copied output_of) targetOut)).later all.origins whole
    obtain ⟨qz,nowZ,_,_,sameZ⟩ := kept2 _ _ hereZ
    have index : o.val = z.val + 1 := by
      rw [at_,place]
      change g1.nodes.val.length = _
      simp [nodes]
    have extra : Ticket u z (n,true) :=
      .inserted nowZ (fun y eq => sourceZ y (sameZ.symm.trans eq)) (by rw [←index]; exact now) origin
    have complete : ∀ x ∈ xs, Deep b k x := by
      intro x mem
      rw [←SourceChoosing.arguments_fst xs] at mem
      obtain ⟨_,inner,rfl⟩ := List.mem_map.mp mem
      exact below _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inner))
    have pairs := (copy_step% edged lowered_of earlier) kept (fun x mem => by
      obtain ⟨p,hit,_⟩ := fit.own x (complete x mem).low
      exact ⟨p,hit⟩) pairs
    have copied : List.Forall₂ (Copy d u h) xs ys := by
      clear parts below
      exact list_copies fit all whole pairs complete
    have row : h.rows.val[(alloc.vec.Vec.len g1.rows).val]? = some list :=
      before grow2.rows (by change rs.val[_]? = _; rw [rows]; simp)
    exact Copy.lower (a := {y0 with term := .Call callee (alloc.vec.Vec.len g1.rows)})
      (s := ⟨.Spread target none,x1,x2⟩) read form parts (.source now origin)
      (by rw [more,at_]; simp) rfl row value extra (before tail.nodes (by rw [nodes,place]; simp))
      rfl first second copied
  rw [form] at parts
  cases args with
  | none =>
    cases Option.some.inj parts
    exact finish slots [] [] slots' .nil rfl run
  | some r =>
    obtain ⟨v,old,shape⟩ := Option.map_eq_some_iff.mp parts
    dsimp only at run
    unfold graph.Graph.bundle_items at run
    simp only [fetch,deref_val,bind_ok,before (fit.grow.trans grow).rows old] at run
    obtain ⟨it,start,run⟩ := returned run
    obtain ⟨it',again,pending⟩ := finishes (iter_runs v)
    cases Result.ok_injective (again.symm.trans start)
    obtain ⟨list,loop,run⟩ := returned run
    obtain ⟨ys,value,pairs⟩ := (copy_step% edged lowered_of lowered_loop_of) v.val it slots _ pending loop
    exact finish list v.val ys (by rw [value,slots']; rfl) pairs shape.symm run

private theorem Next.stamp {i : graph.Node} {r x} (done : Next d m g n o u h)
    (run : overlay.Map.stamp u i r x = .ok v) : Next d m g n o v h := by
  obtain ⟨_,kept⟩ := stamped run
  exact ⟨done.grow,done.kept.trans kept,
    fun k deep => (done.copy k deep).later kept.origins (.refl _)⟩

private theorem edged {e recv word site args fall}
    (fit : Copies d m g) (whole : Whole b n) (read : b.nodes.val[n.val]? = some e)
    (form : e.term = .Dot recv word site args fall)
    (run : overlay.Map.detect_edge m g f s n = .ok (o,u,h)) : Next d m g n o u h := by
  unfold overlay.Map.detect_edge at run
  rw [(Admit.expr_iff ..).mpr (before fit.grow.nodes read),bind_ok,form] at run
  dsimp only at run
  obtain ⟨sel,_,run⟩ := returned run
  obtain ⟨es,parts⟩ := whole.parts read
  cases way : sel.lowered with
  | some l =>
    rw [way] at run
    exact lowered_of fit read form parts run
  | none =>
    rw [way] at run
    dsimp only at run
    obtain ⟨⟨z,u1,g1⟩,copy,run⟩ := returned run
    have done := copied fit whole copy
    simp only [uncurry_apply_pair] at run
    obtain ⟨w,_,run⟩ := returned run
    cases w with
    | none =>
      obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
      exact done
    | some w =>
      dsimp only at run
      split at run
      · obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
        exact done
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      simp only [uncurry_apply_pair] at run
      obtain ⟨u2,stamp,run⟩ := returned run
      obtain ⟨rfl,rest⟩ := Prod.mk.inj (Result.ok_injective run)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
      exact done.stamp stamp

/-- One recorded expression is replaced by a finished copy. -/
theorem detected (fit : Copies d m g)
    (whole : Whole b n) (run : overlay.Map.detector m g f s n = .ok (o,u,h)) :
    Next d m g n o u h := by
  have copy : overlay.Map.children m g n = .ok (o,u,h) → Next d m g n o u h :=
    copied fit whole
  cases whole.written with
  | @intro _ _ e read _ _ _ _ _ =>
    unfold overlay.Map.detector at run
    rw [(Admit.expr_iff ..).mpr (before fit.grow.nodes read),bind_ok] at run
    cases form : e.term with
    | Dot => exact edged fit whole read form (by rw [form] at run; exact run)
    | Read word =>
      have bound : overlay.Map.from m g n (.Parameter word) = .ok (o,u,h) →
          Next d m g n o u h := fun run =>
        rebuilt fit (.refl g) read (by rw [form]; rfl) run rfl .nil
      rw [form] at run
      dsimp only at run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        split at run
        · obtain ⟨_,_,run⟩ := returned run
          split at run
          · exact bound run
          exact copy run
        exact bound run
      exact copy run
    | _ =>
      rw [form] at run
      exact copy run

end RustM4.Configured.SourceWrittenSurvey.Detection
