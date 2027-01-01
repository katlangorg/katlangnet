import Proofs.M4.SourceSheetResolutionRoute

/-! Even the interrupted path may call the rewriter a second time for
a diagnostic prefix. It still preserves node addresses and body identities. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

variable {t : Text} {p : Parsed} {g : graph.Graph} {l : Loaded}
  {x : graph.Algorithm} {row : graph.Node} {c : Option Cast}
  {m : budget.Meter} {s r : Analysis}

variable {h j : graph.Graph}

structure Spine (g h : graph.Graph) : Prop where
  stable : Access.Placement.Stable g h
  nodes : g.nodes.val <+: h.nodes.val
  stamps : h.bodies.val.map graph.Algorithm.identity = g.bodies.val.map graph.Algorithm.identity

theorem Kept.spine (k : Kept g h) : Spine g h := ⟨k.stable,k.nodes,k.stamps⟩

theorem Lists.spine (k : Lists g h) : Spine g h := by
  rw [k.eq]
  exact ⟨⟨rfl,rfl,rfl,rfl⟩,List.prefix_rfl,rfl⟩

theorem Spine.trans (one : Spine g h) (two : Spine h j) : Spine g j :=
  ⟨one.stable.trans two.stable,one.nodes.trans two.nodes,two.stamps.trans one.stamps⟩

private theorem diagnostic (run : report_prefix s = .ok r) : Spine s.program r.program ∧
    r.meter = s.meter := by
  rw [report_prefix] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_⟩,prepare,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  have one := ((Selecting.signature_prepare_rewrite ..).run _ prepare).spine
  split at run
  · obtain ⟨⟨_,_,_,_⟩,edit,run⟩ := returned run
    have both := one.trans (((Editing.rewrite_prepared ..).run _ edit).spine)
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨both,rfl⟩
    cases Result.ok_injective run
    exact ⟨both,rfl⟩
  cases Result.ok_injective run
  exact ⟨one,rfl⟩

open SourceSheetExposure

set_option maxHeartbeats 2000000 in
/-- No hypothesis about the outcome of any of the passes. -/
theorem spine (start : Started l m s) (run : resolve s l.root = .ok r) :
    Spine l.program r.program ∧ History m r.meter := by
  rw [resolve] at run
  obtain ⟨⟨u,f,k,b⟩,settle,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨h,map⟩,det,run⟩ := returned run
  have first : Kept s.program h := by
    split at det
    · obtain ⟨⟨_,_⟩,detect,det⟩ := returned det
      cases Result.ok_injective det
      exact (SourceSheetResolution.Editing.overlay_Map_detect ..).run _ detect
    cases Result.ok_injective det
    exact .refl _
  obtain ⟨⟨picked,charged,sel⟩,ch,run⟩ := returned run
  simp only [start.fields.check,core.option.Option.is_none,Option.isNone_none,↓reduceIte] at ch
  obtain ⟨⟨_,_,_⟩,choose,ch⟩ := returned ch
  cases Result.ok_injective ch
  obtain ⟨⟨ed,z,overlay,clock⟩,applyStep,run⟩ := returned run
  have second : Lists h picked := (Selecting.signature_complete ..).run _ choose
  have last : Kept picked z := (SourceSheetResolution.Editing.rewrite_apply ..).run _ applyStep
  have all := first.spine.trans (second.spine.trans last.spine)
  have cost : History s.meter clock := ((Through.structure_settle ..).run _ settle).trans
    (((Through.signature_complete ..).run _ choose).trans ((Finish.rewrite_apply ..).run _ applyStep).path)
  rw [start.fields.table] at all
  rw [start.fields.clock] at cost
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨g',t',_,_,_⟩,report,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_,_,run⟩ := returned run
  have eq : g' = z ∧ t' = clock := by
    split at report
    · obtain ⟨_,_,report⟩ := returned report
      obtain ⟨⟨_,_⟩,_,report⟩ := returned report
      cases Result.ok_injective report
      exact ⟨rfl,rfl⟩
    cases Result.ok_injective report
    exact ⟨rfl,rfl⟩
  obtain ⟨left,right⟩ := eq
  subst g' t'
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨all,cost⟩
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
      exact ⟨all,cost⟩
    split at run
    · obtain ⟨_,again,run⟩ := returned run
      cases Result.ok_injective run
      obtain ⟨same,clockEq⟩ := diagnostic again
      exact ⟨all.trans same,clockEq.symm ▸ cost⟩
    cases Result.ok_injective run
    exact ⟨all,cost⟩
  split at run
  · obtain ⟨_,again,run⟩ := returned run
    cases Result.ok_injective run
    obtain ⟨same,clockEq⟩ := diagnostic again
    exact ⟨all.trans same,clockEq.symm ▸ cost⟩
  cases Result.ok_injective run
  exact ⟨all,cost⟩

private theorem live (stable : Access.Placement.Stable g h) {i} (hit : Lives h i) : Lives g i := by
  cases hit with
  | root => exact .root
  | clause get mem read =>
    obtain ⟨_,at_,props,_⟩ := same_shell stable get
    rw [props] at mem
    rw [stable.members] at read
    exact .clause at_ mem read

theorem Spine.apart (k : Spine g h) (old : Separate g) : Separate h := by
  have stable := k.stable
  have stamp : ∀ (i : Nat) (x y : graph.Algorithm), h.bodies.val[i]? = some x → g.bodies.val[i]? = some y →
      x.identity = y.identity := by
    intro i x y atX atY
    have eq := congrArg (fun xs : List _ => xs[i]?) k.stamps
    simpa [List.getElem?_map,atX,atY] using eq
  intro i j x y one two atX atY eq
  obtain ⟨x',atX',_⟩ := same_shell stable atX
  obtain ⟨y',atY',_⟩ := same_shell stable atY
  exact old i j x' y' (live stable one) (live stable two) atX' atY'
    ((stamp _ _ _ atX atX').symm.trans (eq.trans (stamp _ _ _ atY atY')))

/-- Declaration identity separation for the returned program, even
on the interruption and diagnostic branches. -/
theorem apart (entry : Entered t p g l x row c) (start : Started l m s)
    (run : resolve s l.root = .ok r) : Separate r.program :=
  (spine start run).1.apart (numbered entry)

end RustM4.Sheet.SourceSheetResolution
