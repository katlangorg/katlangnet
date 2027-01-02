import Proofs.M4.SourceSheetProgramsChecked

/-! The route of an accepted worksheet through the extracted passes. The
contracts below speak about the returns of single stages on the states
that these stages reach. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 RustM3.Projection

variable {t : Text} {p : Parsed} {a : Analysis} {d : raw.Document} {b g v : graph.Graph}
  {q : prelude.Prelude} {l : Loaded} {z : Analysis} {w : syntax.Worksheet} {m : budget.Meter}
  {s r : Analysis}

/-- What the exposure reports on the result of `resolve`. -/
def Exposed (r : Analysis) : Prop :=
  ∀ u n e k, scope.Scopes.complete r.scopes r.program = .ok u →
    reports.validation.Reports.validate r.reports r.program u r.facts true = .ok n →
    exposure.derive r.program u r.facts r.map (some 0#usize) true r.meter = .ok (e,k) →
      e.complete = true ∧ ∀ c, check_reads {r with scopes := u, reports := n, meter := k, exposure := e}
        0#usize = .ok c → c.meter.failure = none ∧ c.reports.errors.val = 0

private theorem fresh_history {ops inputs profile policy}
    (call : acquire t d profile ops policy inputs = .ok l) :
    admission.history.History.new = .ok l.deferred.history := by
  rw [acquire] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,made,call⟩ := returned call
  cases Result.ok_injective call
  rw [materialization.Deferred.new] at made
  obtain ⟨_,_,made⟩ := returned made
  obtain ⟨_,fresh,made⟩ := returned made
  obtain ⟨_,_,made⟩ := returned made
  cases Result.ok_injective made
  exact fresh

/-- Without waiting clauses the loader's empty history is in place. -/
private theorem unchanged (d : materialization.Deferred) (g : graph.Graph) (s : scope.Scopes) (xs)
    (fresh : admission.history.History.new = .ok d.history) :
    materialization.Deferred.identify d g s xs = .ok (d,g) := by
  have empty : scope.Index.len d.history.original = .ok 0#usize := by
    unfold admission.history.History.new at fresh
    obtain ⟨_,_,fresh⟩ := returned fresh
    obtain ⟨t,make,fresh⟩ := returned fresh
    obtain ⟨_,_,fresh⟩ := returned fresh
    obtain ⟨_,_,fresh⟩ := returned fresh
    rw [← Result.ok_injective fresh]
    obtain ⟨u,made,_,none_,_⟩ := Ownership.empty Usize
    cases Result.ok_injective (make.symm.trans made)
    unfold scope.Index.len
    exact congrArg Result.ok (UScalar.eq_of_val_eq (by simp [none_]))
  rw [materialization.Deferred.identify,admission.history.History.identify,empty,bind_ok,
    ite_eq_left rfl,bind_ok]
  rfl

/-- The clause store keeps its history when no region waits. -/
private theorem retained {d e : materialization.Deferred} {g s q}
    (call : materialization.Deferred.retain d g s q = .ok e) (eager : s.regions.val = []) :
    e.history = d.history := by
  have none_ : alloc.vec.Vec.is_empty s.regions = .ok true := by
    simp [alloc.vec.Vec.is_empty,eager]
  rw [materialization.Deferred.retain,none_,bind_ok,ite_eq_left rfl] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

private theorem fresh_selection {c} (call : signature.Selection.empty = .ok c) :
    c.finished = false := by
  rw [signature.Selection.empty] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

private theorem same_regions {s o : scope.Scopes} (u : Ownership.Settlement.Updates s o) :
    s.regions = o.regions := by
  induction u with
  | refl => rfl
  | promoted _ _ ih | excluded _ _ ih => exact ih
  | flag _ _ ih => exact ih

private theorem reads_frame {a c : Analysis} {id} (call : check_reads a id = .ok c) :
    ∃ k n, c = {a with meter := k, reports := n} := by
  rw [check_reads] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    exact ⟨_,_,(Result.ok_injective call).symm⟩
  exact ⟨_,a.reports,(Result.ok_injective call).symm⟩

/-- A complete rewrite and a clear reporting meter retain the opening facts. -/
theorem Started.resolved (start : Started l m s) (flat : l.program.levels.val = [])
    (solve : resolve s l.root = .ok r) (complete : r.rewrites.complete = true) (clean : r.meter.failure = none) :
    r.meter.failure = none ∧ r.structural = none ∧ r.selection.finished = true ∧
    r.program.levels.val = [] ∧ r.deferred.history = l.deferred.history ∧
    r.root = l.root := by
  obtain ⟨⟨trace,_⟩,_⟩ := Applied.rewrite_route solve (fresh_selection start.fields.choices) complete clean
  have stable := Access.Placement.resolved trace
  obtain ⟨_,_,_,_,_,_,_,_,_,settle,retain,_⟩ := trace.stages
  have eager : r.scopes.regions.val = [] := by
    rw [same_regions (Ownership.Settlement.updates settle)]
    exact start.eager
  refine ⟨trace.clear,trace.structural.trans start.fields.check,trace.finished,?_,?_,
    trace.root.trans start.fields.root⟩
  · rw [stable.levels,start.fields.table]
    exact flat
  rw [retained retain eager]
  change s.deferred.history = _
  rw [start.fields.saved]

private theorem wrapper {g : graph.Graph} (arena : Configured.Schedule.Arena g) :
    ∃ ns : alloc.vec.Vec graph.Expression, ns.val = g.nodes.val ++ [⟨.Block 0#usize,none,none⟩] := by
  have size := arena.size
  simp only [Host.Storage.cells] at size
  obtain ⟨ns,_,eq⟩ := RustM2.push g.nodes (⟨.Block 0#usize,none,none⟩ : graph.Expression) (by omega)
  exact ⟨ns,eq⟩

theorem Stages.passed {y row c} (x : Stages t p a d b g v q l z) (e : Loads t p d g l y row c)
    (start : Started l m s) (room : Affordable l)
    (solved : ∀ r, resolve s l.root = .ok r → Solved t g l r p.worksheet)
    (judged : ∀ r, resolve s l.root = .ok r → Exposed r) : Passed t g z p.worksheet := by
  have run := x.run
  rw [passes,start.run,bind_ok] at run
  simp only [uncurry_apply_pair] at run
  obtain ⟨r,solve,run⟩ := returned run
  have post := solved r solve
  have check := judged r solve
  have bare : l.program.levels.val = [] :=
    (Configured.Absent.available x.read blank_fits x.load).levels
  obtain ⟨clear,sound,finished,flat,history,root⟩ := start.resolved bare solve post.complete post.clear
  obtain ⟨document,provisional,_⟩ := Route.resolution_frame solve
  have root : r.root = some 0#usize := root.trans e.root
  have origin := root.trans e.root.symm
  obtain ⟨⟨trace,_⟩,_⟩ := Applied.rewrite_route solve (fresh_selection start.fields.choices) post.complete post.clear
  obtain ⟨_,_,_,_,_,_,_,_,_,settle,_⟩ := trace.stages
  have stable := Access.Placement.resolved trace
  rw [start.fields.table] at stable
  have low : Low r.program (.Body 0#usize) 7 := by
    obtain ⟨u0,drawn⟩ := post.drawn
    refine presented_low (a := {r with scopes := u0}) drawn root ?_ post.kind
    obtain ⟨u,zero,nil⟩ := e.blank
    obtain ⟨more,eq⟩ := post.grown
    refine ⟨u,?_,nil⟩
    change r.program.patterns.val[0]? = _
    rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp zero).1]
    exact zero
  have inside : (0#usize : Usize).val < r.program.bodies.val.length := by
    cases low with
    | body at_ => exact (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨_,appended⟩ := wrapper post.arena
  have post_ := (storage x e start room stable post inside appended).1
  obtain ⟨n,why,layout,nodes,flight,exactly,_⟩ := post_.source 0#usize inside false
  have here : preflight.Part.Body 0#usize ∈ n.nodes := by
    rw [nodes]; exact (Host.Storage.within _ _).mpr inside
  cases exactly.mpr (low.fits layout flat 7 _ _ here (by omega))
  have same := unchanged r.deferred r.program r.scopes
    (Array.to_slice (Aeneas.Std.Array.empty host.Access))
    (by rw [history]; exact fresh_history x.load)
  simp only [clear,sound,post.complete,post.taken,core.option.Option.is_none,
    Option.isNone_none,↓reduceIte,lift,bind_ok,same,root,flight,uncurry_apply_pair,
    Bool.false_eq_true,not_false_eq_true,decide_true] at run
  obtain ⟨⟨u,n'⟩,stage,run⟩ := returned run
  obtain ⟨u',cover,stage⟩ := returned stage
  obtain ⟨n'',valid,stage⟩ := returned stage
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective stage)
  have steps := Ownership.Settlement.updates settle
  have shape := (start.covered e steps stable origin post.grown post.drawn cover).1
  have errors := post.valid e start steps stable root cover valid
  simp only [uncurry_apply_pair] at run
  obtain ⟨c,classified,run⟩ := returned run
  rw [classify] at classified
  simp only [↓reduceIte,core.option.Option.is_none,Option.isNone_none,bind_ok] at classified
  obtain ⟨⟨ex,k⟩,derive,classified⟩ := returned classified
  obtain ⟨full,reads⟩ := check _ _ _ _ cover valid derive
  have quiet : n''.errors = 0#usize := UScalar.eq_of_val_eq (by simpa using errors)
  simp only [uncurry_apply_pair,quiet,finished,full,↓reduceIte] at classified
  obtain ⟨clock,faults⟩ := reads c (by simpa only [root,sound] using classified)
  obtain ⟨k',n3,rfl⟩ := reads_frame classified
  dsimp only at clock faults run
  simp only [clock,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
    bind_ok,uncurry_apply_pair,check_limits] at run
  cases Result.ok_injective run
  have waiting : s.provisional = false := by
    rw [start.fields.provisional]; exact e.known
  refine ⟨⟨?_,?_,faults,rfl,clock,post.complete,full⟩,?_,?_⟩
  · dsimp only
    rw [document,start.fields.written,x.fields.1]
    exact e.clean
  · dsimp only
    rw [provisional]; exact waiting
  · refine moved (a := {r with scopes := u'}) (ns := r.program.nodes) (ls := r.program.levels)
      rfl root.symm rfl rfl rfl (fun _ _ hit => hit) shape
  · intro id v h here
    cases here
    exact accepted x e start room stable root post

end RustM4.Sheet.SourceSheetPrograms
