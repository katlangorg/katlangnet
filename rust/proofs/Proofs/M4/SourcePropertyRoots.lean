import Proofs.M4.SourceDeclarationRoots
import Proofs.M4.SourceFrontierClause

/-! A completed property becomes one edge of its enclosing scope.
Its rows no longer need a separate waiting job. This also covers
the case where output_body takes an existing block as the body. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceFormJobs SourceImage.Discovery

variable {p q : Parser} {xs : List Action} {i : raw.Body}

private theorem family_order {ts us : Registry.Directory} (change : Registry.Transfer ts us)
    (ys : List Action) : families us ys = families ts ys := by
  have inj : Function.Injective (fun i : raw.Group => i.val) := fun _ _ => UScalar.eq_of_val_eq
  apply List.map_injective_iff.mpr inj
  rw [family_handles,family_handles,Registry.active,Registry.active,funext change.same]

theorem parked_same (tables : Registry.Transfer p.declarations.tables.val q.declarations.tables.val)
    (groups : q.tree.groups = p.tree.groups)
    (old : saved q.tree xs = saved p.tree xs) : parked q xs = parked p xs := by
  have same : SourceDeclaredJobs.destinations q.tree = SourceDeclaredJobs.destinations p.tree := by
    funext d
    cases d <;> simp only [SourceDeclaredJobs.destinations,groups]
  rw [parked,parked,family_order tables,old,waiting,waiting,declared,declared,same]

theorem property_jobs {text spelling pub marker out}
    (call : declarations.Parser.property p text i spelling pub marker out = .ok q)
    (indices : Configured.Absent.Indices p.tree)
    (owner : Job.body i ∈ parked p xs) :
    q.stack = p.stack ∧
    (Frontier p.tree (rows p.tree out ++ parked p xs) → Frontier q.tree (parked q xs)) ∧
    (Covers p.tree (rows p.tree out ++ parked p xs) → Covers q.tree (parked q xs)) := by
  rw [declarations.Parser.property.eq_def] at call
  obtain ⟨⟨j,u⟩,make,call⟩ := returned call
  obtain ⟨⟨v,m⟩,adjust,call⟩ := returned call
  have same : v.tree = u.tree ∧ v.stack = u.stack ∧ v.declarations = u.declarations := by
    cases marker
    · cases Result.ok_injective adjust
      exact ⟨rfl,rfl,rfl⟩
    obtain ⟨_,_,adjust⟩ := returned adjust
    obtain ⟨⟨_,_⟩,_,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨b,put,call⟩ := returned call
  cases Result.ok_injective call
  rw [same.1] at put
  obtain ⟨_,stack,tables⟩ := Registry.output_body make
  obtain ⟨groups,kept,paths⟩ := output_paths (xs := parked p xs) make
  obtain ⟨shape,count,cover⟩ := declared_roots put owner
  have final : parked {v with tree := b} xs = parked p xs := by
    apply parked_same
    · change Registry.Transfer _ v.declarations.tables.val
      rw [same.2.2,tables]
      exact .refl _
    · change b.groups = p.tree.groups
      rw [shape]
      exact groups
    change saved b xs = saved p.tree xs
    rw [shape]
    exact (saved_of_rows (b := {u.tree with bodies := b.bodies})
      (a := u.tree) (fun _ => rfl) rfl xs).trans (kept xs)
  rw [final]
  exact ⟨same.2.1.trans stack,fun old => count (old.output_body indices make),
    fun old => cover (paths old)⟩

theorem property_action (i : raw.Body) (spelling : source.Span) (pub : Bool)
    (marker : Option source.Span) (out : raw.Bundle)
    (owner : ∀ (w : Driver.SourceFile) (p : Parser) s xs, ParserRoom.Reached w p →
      p.input.stopped = false →
      katlang_kernel.parser.Stack.pop p.stack =
        .ok (some (.Body (.Property i spelling pub marker out)),s) →
      Machine.Pending s xs → Job.body i ∈ parked p xs) :
    Preserves (.Body (.Property i spelling pub marker out)) := by
  intro w p s xs q seen live pop stack roots step _
  have empty := unused seen live pop stack (by intro h; cases h) rfl
  obtain ⟨eq,count,paths⟩ := property_jobs (p := {p with stack := s}) (text := w.text)
    (spelling := spelling) (pub := pub) (marker := marker) (i := i) (out := out)
    (xs := xs) step (reached_indices (p := p) seen) (owner w p s xs seen live pop stack)
  have before : jobs p (.Body (.Property i spelling pub marker out) :: xs) =
      rows p.tree out ++ parked p xs := by
    simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.levels,
      Registry.key,List.append_assoc]
  refine ⟨xs,by rw [eq]; exact stack,?_⟩
  unfold Roots at roots ⊢
  rw [before] at roots
  rw [jobs,empty,ite_eq_right (by decide)]
  refine ⟨count roots.1,fun clean => ?_⟩
  obtain ⟨cover,_,route⟩ := roots.2 ((Journal.dispatch step).clean clean)
  exact ⟨paths cover,route⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
