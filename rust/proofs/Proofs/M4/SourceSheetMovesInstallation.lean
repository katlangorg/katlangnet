import Proofs.M4.SourceSheetMovesOccurrences

/-! Inspect the plan at the key actually returned for this owner.
An empty inferred head may be replaced by another empty vector.
The closed head must retain its identity. -/

namespace RustM4.Sheet.SourceSheetMoves.Pages

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution
open Configured.SourceLocating (Origins Steady before associated stamped replaced_entry)
open Configured.SourceScheduledRewriting (Under)
open Host.Storage (TermAddress cells)
open HostRules (nodeUnits linkUnits)

variable {b g h z : graph.Graph} {m u v : overlay.Map} {n j : graph.Node} {r t : graph.Rows}
  {xs ys : List graph.Node} {a c i k : Nat}

open signature (Selection)
open rewrite (Rewrites)

variable {s : scope.Scopes} {sel : Selection} {w w' : Rewrites} {id : graph.Instance}
  {meter clock : budget.Meter} {l : scope.Level} {x : graph.Algorithm}
variable {f : «structure».Facts} {vs : alloc.vec.Vec graph.Node} {p : graph.Patterns}
  {ids : List graph.Instance}

/-- Conditions on one selection slot. The last two conditions concern
the formation query at the end of the body and the pattern vector it
can inspect. -/
structure Head (b : graph.Graph) (sel : Selection) (f : «structure».Facts)
    (id : graph.Instance) (x : graph.Algorithm) (p : graph.Patterns) : Prop where
  plan : ∀ key, signature.System.key sel.system id = .ok key →
    match key with
    | none => p = x.parameters
    | some k => match sel.plans.val[k.val]? with
      | none => p = x.parameters
      | some a => a.parameters = p ∧ a.own = p
  stable : x.kind = .Written ∨ x.kind = .Native .Namespace → p = x.parameters
  root : id = 0#usize → Vacant b {x with parameters := p}
  low : p.val < b.patterns.val.length
  link : (∃ ps, b.patterns.val[p.val]? = some ps ∧ ps.val ≠ []) ∨
    ∀ g, Under b g → ∀ link ep, «structure».queries.Facts.formation f g id = .ok (link,ep) →
      link = .Calculation ∨ link = .Pending

private theorem update {back : graph.Algorithm → graph.Graph}
    (own : g.bodies.val[id.val]? = some x) (ok : Host.Bounds.Body g g.bodies.val.length x)
    (edit : graph.Graph.edit g id = .ok (x,back))
    (low : p.val < g.patterns.val.length) :
    let y := {x with parameters := p}
    Growth g (back y) 0 0 ∧ (back y).bodies.val[id.val]? = some y ∧
      ∀ j : graph.Instance, id ≠ j → (back y).bodies.val[j.val]? = g.bodies.val[j.val]? := by
  have stable := Access.Placement.Stable.edit edit {x with parameters := p} rfl
  obtain ⟨_,rfl⟩ := SourceImage.PropertyOwners.slotOf edit
  obtain ⟨lt,atA⟩ := List.getElem?_eq_some_iff.mp own
  refine ⟨⟨⟨stable,List.prefix_rfl,List.prefix_rfl,?_⟩,List.prefix_rfl,rfl,rfl,
    by simp [nodeUnits,Lowering.put,RustM3.write_val],
    by simp [linkUnits,Lowering.put],
    by simp [cells,Lowering.put,RustM3.write_val],?_⟩,?_,?_⟩
  · simp only [Lowering.put,RustM3.write_val,List.map_set]
    rw [show ({x with parameters := p} : graph.Algorithm).identity = x.identity from rfl,← atA]
    have bound : id.val < (g.bodies.val.map graph.Algorithm.identity).length := by simpa using lt
    rw [← List.getElem_map graph.Algorithm.identity (h := bound),List.set_getElem_self]
  · constructor
    · intro a hit new
      simp only [Lowering.put,RustM3.write_val] at hit
      cases (List.mem_or_eq_of_mem_set hit).resolve_left new
      simp only [Lowering.put,RustM3.write_val,List.length_set]
      exact ⟨ok.1,ok.2.1,low,ok.2.2.2⟩
    all_goals intros; contradiction
  · simp only [Lowering.put,RustM3.write_val,List.getElem?_set_self lt]
  intro j ne
  simp only [Lowering.put,RustM3.write_val,List.getElem?_set_ne
    (show id.val ≠ j.val from fun e => ne (UScalar.eq_of_val_eq e))]

theorem install (head : Head b sel f id x p) (old : Single b id x n)
    (now : g.bodies.val[id.val]? = some x) (same : Under b g)
    (run : Rewrites.install w g sel id = .ok (w',h)) :
    w = w' ∧ Growth g h 0 0 ∧ h.bodies.val[id.val]? = some {x with parameters := p} ∧
      ∀ j : graph.Instance, id ≠ j → h.bodies.val[j.val]? = g.bodies.val[j.val]? := by
  rw [Rewrites.install] at run
  obtain ⟨key,get,run⟩ := returned run
  have choose := head.plan _ get
  cases key with
  | none =>
    cases Result.ok_injective run
    exact ⟨rfl,.refl _,by rw [show p = _ from choose]; exact now,fun _ _ => rfl⟩
  | some k =>
    simp only [fetch,deref_val,bind_ok] at run
    cases hit : sel.plans.val[k.val]? with
    | none =>
      rw [hit] at run
      cases Result.ok_injective run
      simp only [hit] at choose
      exact ⟨rfl,.refl _,by rw [choose]; exact now,fun _ _ => rfl⟩
    | some plan =>
      simp only [hit] at choose run
      obtain ⟨params,own⟩ := choose
      obtain ⟨⟨a,back⟩,edit,run⟩ := returned run
      cases Option.some.inj ((SourceImage.PropertyOwners.slotOf edit).1.symm.trans now)
      simp only [uncurry_apply_pair,params,own,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at run
      cases Result.ok_injective run
      exact ⟨rfl,update now (same.body old.valid) edit (head.low.trans_le same.patterns.length_le)⟩

theorem alias_fixed (head : Head b sel f id x p) (same : Under b g)
    (now : g.bodies.val[id.val]? = some {x with parameters := p,output := t})
    (run : rewrite.alias g m f sel id = .ok h) : g = h := by
  rw [rewrite.alias] at run
  obtain ⟨⟨link,ep⟩,form,run⟩ := returned run
  simp only [uncurry_apply_pair,(Admit.body_iff ..).mpr now,bind_ok] at run
  obtain ⟨target,_,run⟩ := returned run
  cases target with
  | none => exact Result.ok_injective run
  | some n =>
    obtain ⟨yes,check,run⟩ := returned run
    rcases head.link with ⟨ps,read,nonempty⟩ | fixed
    · cases yes
      · exact Result.ok_injective run
      simpa [graph.Graph.items,fetch,before same.patterns read,nonempty] using run
    rcases fixed _ same _ _ form with rfl|rfl <;> cases Result.ok_injective check <;>
      exact Result.ok_injective run

end RustM4.Sheet.SourceSheetMoves.Pages
