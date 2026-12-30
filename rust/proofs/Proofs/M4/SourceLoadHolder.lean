import Proofs.M4.ImportOrigin

/-! A property can supply a holder only for the single output of its
own body. Follow the stored member through the discovery worklist and
relate each emitted holder to the physical row read by the scan. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel modules.discover

namespace SourceLoadHolder

open Access.Root
open Loading.ScanProof (Maintains row_frame)

variable {g : graph.Graph} {s t : Scan} {c d : modules.discover.Context}

/-- The successful test supplies all the addresses required by Holds,
including the empty parameter and open lists. -/
private theorem checked {m : graph.Member} {p : graph.Property} {key : graph.Name}
    {a : graph.Algorithm} (member : graph.Graph.property g m = .ok p)
    (test : holder g m key = .ok true) (get : graph.Graph.body g p.body = .ok a) :
    ∃ n, Ownership.containsRows g a.output [n] ∧ SourceImage.Holds g n m := by
  rw [holder,member,bind_ok,holding,get,bind_ok] at test
  obtain ⟨b,kind,test⟩ := returned test
  cases b
  · cases Result.ok_injective test
  have inferred : a.kind = .Inferred := by
    cases k : a.kind <;> simp [k] at kind ⊢
  have unassigned : a.assignment = none := by
    cases h : a.assignment with
    | none => rfl
    | some => simp [h,core.option.Option.is_none] at test
  rw [unassigned] at test
  obtain ⟨params,items,test⟩ := returned test
  obtain ⟨free,emptyParams,test⟩ := returned test
  cases free
  · cases Result.ok_injective test
  obtain ⟨opened,bundle,test⟩ := returned test
  obtain ⟨closed,emptyOpens,test⟩ := returned test
  cases closed
  · cases Result.ok_injective test
  obtain ⟨bare,emptyProps,test⟩ := returned test
  cases bare
  · cases Result.ok_injective test
  obtain ⟨output,one,test⟩ := returned test
  cases output with
  | none => cases Result.ok_injective test
  | some n =>
    obtain ⟨rows,atRows,sole⟩ := Transport.only_read one
    have single := Transport.sole_read sole
    have noParams : ∃ v, g.patterns.val[a.parameters.val]? = some v ∧ v.val = [] := by
      cases read : g.patterns.val[a.parameters.val]? with
      | none => simp [graph.Graph.items,fetch,read] at items
      | some v =>
        simp [graph.Graph.items,fetch,read] at items
        subst params
        exact ⟨v,rfl,by simpa [core.slice.Slice.is_empty,Slice.length] using emptyParams⟩
    have noOpens : Ownership.containsRows g a.opens [] := by
      unfold Ownership.containsRows
      cases read : g.rows.val[a.opens.val]? with
      | none => simp [graph.Graph.bundle_items,fetch,read] at bundle
      | some v =>
        simp [graph.Graph.bundle_items,fetch,read] at bundle
        subst opened
        exact ⟨v,rfl,by simpa [core.slice.Slice.is_empty,Slice.length] using emptyOpens⟩
    obtain ⟨ps,atParams,nilParams⟩ := noParams
    obtain ⟨opens,atOpens,nilOpens⟩ := noOpens
    refine ⟨n,⟨rows,atRows,single⟩,p,a,ps,opens,rows,(Admit.property_iff ..).mp member,
      (Admit.body_iff ..).mp get,inferred,unassigned,?_,atParams,nilParams,atOpens,nilOpens,
      atRows,single⟩
    simpa [alloc.vec.Vec.is_empty] using emptyProps

private theorem cleared {allowed : Bool} (lower : modules.discover.Context.with c allowed = .ok d) :
    d.holder = none := by
  simp [modules.discover.Context.with,modules.discover.Context.below,lift] at lower
  subst d
  rfl

/-- Body tasks remember the exact member test. Row tasks already know
the output node. An operand cursor clears the holder before visiting a child. -/
private def Ready (g : graph.Graph) : Task → Prop
  | .Body i c => ∀ m, c.holder = some m → ∃ p key,
      graph.Graph.property g m = .ok p ∧ p.body = i ∧ holder g m key = .ok true
  | .Row n c => ∀ m, c.holder = some m → SourceImage.Holds g n m
  | .Children .. => True

private def Reported (g : graph.Graph) (xs : alloc.vec.Vec Load) : Prop :=
  ∀ x ∈ xs.val, ∀ m, x.holder = some m → SourceImage.Holds g x.node m

private def Traced (g : graph.Graph) (s : Scan) : Prop :=
  Reported g s.sites ∧ HoldsCells (Ready g) s.work

private theorem enqueue {task work} (ok : Traced g s) (ready : Ready g task)
    (push : walk.Pending.push s.work task = .ok work) : Traced g {s with work := work} :=
  ⟨ok.1,ok.2.push ready push⟩

private theorem properties (g : graph.Graph) (c : modules.discover.Context)
    (ps : alloc.vec.Vec graph.Member) :
    ∀ x i, Maintains (Traced g) x (Scan.properties_loop x g c ps i) := by
  apply Scan.properties_loop.fixpoint_induct g c ps
    (motive := fun loop => ∀ x i, Maintains (Traced g) x (loop x i))
  · frame_admissible
  intro loop ih x i y run ok
  dsimp only at run
  split at run
  · obtain ⟨j,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih x j y run ok
    | some m =>
      obtain ⟨inside,lower,run⟩ := returned run
      obtain ⟨b,test,run⟩ := returned run
      obtain ⟨next,choice,run⟩ := returned run
      obtain ⟨p,member,run⟩ := returned run
      obtain ⟨_,push,run⟩ := returned run
      refine ih _ j y run (enqueue (task := .Body p.body next) ok ?_ push)
      intro k sel
      cases b with
      | false =>
        cases Result.ok_injective choice
        rw [cleared lower] at sel
        cases sel
      | true =>
        cases Result.ok_injective choice
        cases Option.some.inj sel
        exact ⟨p,_,member,rfl,test⟩
  cases Result.ok_injective run
  exact ok

private theorem clauses (g : graph.Graph) (c : modules.discover.Context)
    (arms : alloc.vec.Vec graph.Arm) :
    ∀ x i, Maintains (Traced g) x (Scan.clauses_loop x c arms i) := by
  apply Scan.clauses_loop.fixpoint_induct c arms
    (motive := fun loop => ∀ x i, Maintains (Traced g) x (loop x i))
  · frame_admissible
  intro loop ih x i y run ok
  dsimp only at run
  split at run
  · obtain ⟨j,_,run⟩ := returned run
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih x j y run ok
    | some =>
      obtain ⟨d,lower,run⟩ := returned run
      obtain ⟨⟨arm,branch⟩,_,run⟩ := returned run
      obtain ⟨_,push,run⟩ := returned run
      refine ih _ j y run (enqueue (task := .Body arm.body {d with branch}) ok ?_ push)
      intro m sel
      change d.holder = some m at sel
      rw [cleared lower] at sel
      cases sel
  cases Result.ok_injective run
  exact ok

private theorem rows {r : graph.Rows} (ok : Traced g s)
    (valid : ∀ v, graph.Graph.bundle_items g r = .ok v → ∀ n ∈ v.val, Ready g (.Row n c))
    (run : Scan.rows s g r c = .ok t) : Traced g t := by
  unfold Scan.rows at run
  obtain ⟨v,read,run⟩ := returned run
  refine row_frame (P := Traced g) ?_ _ _ _ run ok
  intro n mem x w prior push
  exact enqueue (task := .Row n c) prior (valid v read n mem) push

private theorem body {i : graph.Instance} (ok : Traced g s) (ready : Ready g (.Body i c))
    (run : Scan.body s g i c = .ok t) : Traced g t := by
  unfold Scan.body at run
  obtain ⟨a,get,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨x,visit,run⟩ := returned run
  obtain ⟨d,lower,run⟩ := returned run
  have beforeOpens : Traced g x := by
    split at visit
    · rw [Scan.clauses,get,bind_ok] at visit
      exact clauses g c a.arms _ _ _ visit ok
    obtain ⟨u,below,visit⟩ := returned visit
    obtain ⟨_,outputs,members⟩ := returned visit
    rw [Scan.properties,get,bind_ok] at members
    refine properties g c a.properties _ _ _ members (rows ok ?_ outputs)
    intro v read n mem m sel
    have same : u.holder = c.holder := by
      simp [modules.discover.Context.below,lift] at below
      subst u
      rfl
    obtain ⟨p,key,member,eq,test⟩ := ready m (same.symm.trans sel)
    subst i
    obtain ⟨node,single,held⟩ := checked member test get
    obtain ⟨xs,access,one⟩ := Ownership.source_rows single
    cases Result.ok_injective (access.symm.trans read)
    rw [one,List.mem_singleton] at mem
    exact mem.symm ▸ held
  refine rows beforeOpens ?_ run
  intro _ _ _ _ m sel
  rw [cleared lower] at sel
  cases sel

private theorem row {n : graph.Node} (ok : Traced g s) (ready : Ready g (.Row n c))
    (run : Scan.row s g n c = .ok t) : Traced g t := by
  unfold Scan.row at run
  obtain ⟨e,_,run⟩ := returned run
  obtain ⟨args,_,run⟩ := returned run
  cases args with
  | none =>
    cases term : e.term <;> rw [term] at run
    case Block id =>
      obtain ⟨d,lower,run⟩ := returned run
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      refine enqueue (task := .Body id d) ok ?_ push
      intro m sel
      rw [cleared lower] at sel
      cases sel
    all_goals
      obtain ⟨_,push,run⟩ := returned run
      cases Result.ok_injective run
      exact enqueue (task := .Children n c 0#usize) ok trivial push
  | some =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨v,push,run⟩ := returned run
    cases Result.ok_injective run
    refine ⟨?_,ok.2⟩
    intro x mem
    change x ∈ v.val at mem
    rw [appended push,List.mem_append,List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact ok.1 x old
    exact ready

private theorem step {task : Task} (ok : Traced g s) (ready : Ready g task)
    (run : Scan.step s g task = .ok t) : Traced g t := by
  unfold Scan.step at run
  cases task with
  | Body => exact body ok ready run
  | Row => exact row ok ready run
  | Children n c i =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨child,_,run⟩ := returned run
    cases child with
    | none => cases Result.ok_injective run; exact ok
    | some pair =>
      obtain ⟨next,pos⟩ := pair
      obtain ⟨j,_,run⟩ := returned run
      obtain ⟨p,push,run⟩ := returned run
      have more := enqueue (task := .Children n c j) ok trivial push
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · cases Result.ok_injective run
        exact more
      obtain ⟨d,nested,run⟩ := returned run
      obtain ⟨_,add,run⟩ := returned run
      cases Result.ok_injective run
      refine enqueue (s := {s with work := p}) (task := .Row next d) more ?_ add
      intro m sel
      unfold modules.discover.Context.nested at nested
      obtain ⟨_,_,nested⟩ := returned nested
      obtain ⟨_,_,nested⟩ := returned nested
      rw [cleared nested] at sel
      cases sel

private theorem walkSites (g : graph.Graph) :
    ∀ x, Traced g x → Returns (Reported g) (sites_loop g x) := by
  apply sites_loop.fixpoint_induct g
    (motive := fun loop => ∀ x, Traced g x → Returns (Reported g) (loop x))
  · frame_admissible
  intro loop ih x ok xs run
  dsimp only at run
  obtain ⟨⟨task,w⟩,pop,run⟩ := returned run
  cases task with
  | none => cases Result.ok_injective run; exact ok.1
  | some task =>
    obtain ⟨y,visit,run⟩ := returned run
    obtain ⟨ready,rest⟩ := ok.2.pop pop
    exact ih y (step (s := {x with work := w}) ⟨ok.1,rest⟩ ready visit) xs run

end SourceLoadHolder

open SourceLoadHolder

/-- Every holder recorded by this scan has the reported node as the
sole output of its inferred property body, regardless of the load form. -/
theorem source_load_holder {g : graph.Graph} {key : graph.Name} {start : modules.discover.Start}
    {xs : alloc.vec.Vec modules.discover.Load}
    (scan : modules.discover.sites g key start = .ok xs) :
    ∀ x ∈ xs.val, ∀ m, x.holder = some m → SourceImage.Holds g x.node m := by
  unfold sites at scan
  obtain ⟨p,empty,scan⟩ := returned scan
  obtain ⟨_,push,scan⟩ := returned scan
  refine walkSites g _ ?_ xs scan
  refine ⟨by simp [Reported,alloc.vec.Vec.new],?_⟩
  have fresh : HoldsCells (Ready g) p := by
    simp [walk.Pending.new] at empty
    subst p
    simp [HoldsCells]
  refine fresh.push ?_ push
  intro m sel
  cases sel

end RustM4.SourceAdmission
