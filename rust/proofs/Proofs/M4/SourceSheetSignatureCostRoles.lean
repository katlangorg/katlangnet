import Proofs.M4.SourceSheetSignatureCostDeclare

/-! Role assignment on a detected row. Bare references are visited only
as callees. A repeated visit to a non-bare node cannot inherit a callee
from a different node, even when the argument list repeats an address. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open signature.roles
open SourceSheetExposure (Agenda)
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {p : overlay.Map}
  {c d e : signature.Selection} {m t : budget.Meter} {n : graph.Node} {r : signature.Role}
  {a : signature.roles.References} {x y : walk.Pending Step}

inductive Term (g : graph.Graph) : graph.Node → signature.Role → Prop where
  | empty {n r b} : graph.Graph.expr g n = .ok b → b.term = .Empty → Term g n r
  | bool {n r b v} : graph.Graph.expr g n = .ok b → b.term = .Boolean v → Term g n r
  | param {n r b k} : graph.Graph.expr g n = .ok b → b.term = .Parameter k → Term g n r
  | read {n b k} : graph.Graph.expr g n = .ok b → b.term = .Read k → Term g n .Callable
  | call {n r b j args vs} : graph.Graph.expr g n = .ok b → b.term = .Call j args →
      Term g j .Callable → graph.Graph.bundle_items g args = .ok vs →
      (∀ m ∈ vs.val, ∀ role, Term g m role) → Term g n r
  | spread {n r b j k} : graph.Graph.expr g n = .ok b → b.term = .Spread j k →
      Term g j .Value → Term g n r

def Rows (g : graph.Graph) (s : scope.Scopes) (p : overlay.Map) :=
  ∀ i ∈ s.order.val, ∀ l, scope.Scopes.level s i = .ok l →
    ∀ row ∈ l.written.val, ∀ q, overlay.Map.at p row.value = .ok q → ∀ r, Term g q.detected r

/-- The callable and marker queries are unmetered. We allow all their
answers, including an absent callee. Only a bare visit can install a
callee, and such a visit has callable role and skips blocking. -/
def Safe (g : graph.Graph) (c : signature.Selection) :=
  ∀ n : graph.Node, ∀ u, c.system.uses.val[n.val]? = some u →
    u.callee = none ∨ (u.role = .Callable ∧ ∃ b, graph.Graph.expr g n = .ok b ∧ bare b.term = .ok true)

theorem unused (h : Unused c.system.uses) : Safe g c :=
  fun _ _ hit => .inl (h _ (List.mem_of_getElem? hit))

structure Same (c d : signature.Selection) : Prop where
  equations : d.system.equations = c.system.equations
  earlier : d.system.earlier = c.system.earlier
  order : d.system.order = c.system.order
  plans : d.plans = c.plans
  answers : d.answers = c.answers

theorem Same.refl (c) : Same c c := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Same.trans (h : Same c d) (k : Same d e) : Same c e :=
  ⟨k.equations.trans h.equations,k.earlier.trans h.earlier,k.order.trans h.order,
   k.plans.trans h.plans,k.answers.trans h.answers⟩

private inductive Job (g : graph.Graph) : Step → Nat → Prop where
  | visit {j mode} : Term g j mode → Job g (.Visit j mode) 0
  | children {z b i j k} : graph.Graph.expr g z = .ok b → b.term = .Spread j k →
      Term g j .Value → Job g (.Children z i) 0
  | slots {ls vs i arg} : graph.Graph.bundle_items g ls = .ok vs →
      (∀ m ∈ vs.val, ∀ role, Term g m role) → Job g (.Slot ls i arg) 0

private theorem update {u back b v} (prior : Safe g c) (get : graph.Graph.expr g n = .ok b)
    (access : signature.System.at c.system n = .ok (u,back))
    (ok : (bare b.term = .ok false ∧ v.callee = u.callee) ∨
      (bare b.term = .ok true ∧ v.role = .Callable)) :
    Safe g {c with system := back v} ∧ Same c {c with system := back v} := by
  rw [signature.System.at] at access
  obtain ⟨⟨_,_⟩,view,access⟩ := returned access
  obtain ⟨⟨_,_⟩,read,access⟩ := returned access
  cases Result.ok_injective view
  cases Result.ok_injective ((RustM3.update c.system.uses n).symm.trans read)
  cases here : c.system.uses.val[n.val]? with
  | none => simp [here] at access
  | some old =>
    rw [here] at access
    cases Result.ok_injective access
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
    intro i w hit
    change (RustM3.write c.system.uses n v).val[i.val]? = some w at hit
    rw [RustM3.write_val] at hit
    by_cases h : n.val = i.val
    · cases UScalar.eq_of_val_eq h
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1] at hit
      cases Option.some.inj hit
      rcases ok with ⟨no,eq⟩|⟨yes,role⟩
      · rcases prior _ _ here with nil|⟨_,z,at_,yes⟩
        · exact .inl (eq.trans nil)
        cases Result.ok_injective (get.symm.trans at_)
        cases Result.ok_injective (no.symm.trans yes)
      exact .inr ⟨role,_,get,yes⟩
    rw [List.getElem?_set_ne h] at hit
    exact prior _ _ hit

/-- A spread breaks positions directly. For any other argument, even
a marker lookup that succeeds leads to `marked_call` on a non-bare
term. Neither path invokes the charged lifting query. -/
private theorem position {b} (shape : ∀ role, Term g n role)
    (run : Selection.breaks_positions c g a n r m = .ok (b,d,t)) : d = c ∧ t = m := by
  unfold signature.roles.Selection.breaks_positions at run
  obtain ⟨e,get,run⟩ := returned run
  have quiet : bare e.term = .ok false := by
    cases shape .Value <;> grind [bare]
  obtain ⟨v,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact ⟨rfl,rfl⟩
  obtain ⟨_,_,run⟩ := returned run
  simp only [References.marked_call,get,bind_ok,quiet,Bool.false_eq_true,↓reduceIte] at run
  split at run <;> cases Result.ok_injective run <;> exact ⟨rfl,rfl⟩

private theorem visit (shape : Term g n r) (prior : Safe g c) (tasks : Agenda (Job g) x 0)
    (run : Selection.visit c g a n r x m = .ok (d,y,t)) :
    Safe g d ∧ Same c d ∧ Agenda (Job g) y 0 ∧ t = m := by
  unfold signature.roles.Selection.visit at run
  obtain ⟨b,get,run⟩ := returned run
  obtain ⟨flag,test,run⟩ := returned run
  obtain ⟨⟨c₁,r₁,m₁,blocked⟩,start,run⟩ := returned run
  have guard : flag = true → r = .Callable := by cases shape <;> grind [bare]
  have init : (c,r,m,false) = (c₁,r₁,m₁,blocked) := by
    cases flag
    · exact Result.ok_injective start
    rw [guard rfl] at start ⊢
    simp only [bind_ok,uncurry_apply_pair,↓reduceIte] at start
    exact Result.ok_injective start
  cases init
  obtain ⟨⟨u,back⟩,access,run⟩ := returned run
  obtain ⟨marker,_,run⟩ := returned run
  obtain ⟨callee,find,run⟩ := returned run
  let v := {u with role := r, callee := callee, marker := marker, blocked := false}
  have ok : (bare b.term = .ok false ∧ v.callee = u.callee) ∨
      (bare b.term = .ok true ∧ v.role = .Callable) := by
    cases flag
    · exact .inl ⟨test,(Result.ok_injective find).symm⟩
    exact .inr ⟨test,guard rfl⟩
  obtain ⟨safe,same⟩ := update prior get access ok
  cases shape with
  | empty hit eq | bool hit eq | param hit eq | read hit eq =>
    cases Result.ok_injective (get.symm.trans hit)
    rw [eq] at run
    cases Result.ok_injective run
    exact ⟨safe,same,tasks,rfl⟩
  | call hit eq fn args each =>
    cases Result.ok_injective (get.symm.trans hit)
    rw [eq] at run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    obtain ⟨_,put,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨safe,same,(tasks.push (.slots args each) push).push (.visit fn) put,rfl⟩
  | spread hit eq inner =>
    cases Result.ok_injective (get.symm.trans hit)
    rw [eq] at run
    obtain ⟨_,put,run⟩ := returned run
    cases Result.ok_injective run
    exact ⟨safe,same,tasks.push (.children get eq inner) put,rfl⟩

private theorem walkLoop (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
    (p : overlay.Map) : ∀ x c v m, Agenda (Job g) x 0 → Safe g c →
    Returns (fun u => Safe g u.1 ∧ Same c u.1 ∧ u.2.2 = m)
      (Selection.walk_loop x c g s f p v m) := by
  apply Selection.walk_loop.fixpoint_induct g s f p
    (motive := fun loop => ∀ x c v m, Agenda (Job g) x 0 → Safe g c →
      Returns (fun u => Safe g u.1 ∧ Same c u.1 ∧ u.2.2 = m) (loop x c v m))
  · frame_admissible
  intro loop ih x c v m tasks prior u run
  obtain ⟨⟨step,w⟩,pop,run⟩ := returned run
  cases step with
  | none => cases Result.ok_injective run; exact ⟨prior,.refl _,rfl⟩
  | some step =>
    obtain ⟨i,j,job,rest,low⟩ := tasks.pop pop
    have zero : j = 0 := by omega
    subst j
    cases job with
    | visit term =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨d,y,t⟩,call,run⟩ := returned run
      obtain ⟨safe,same,tasks,changeTime⟩ := visit term prior rest call
      subst t
      obtain ⟨last,eq,clock⟩ := ih _ _ _ _ tasks safe u run
      exact ⟨last,same.trans eq,clock⟩
    | children get eq inner =>
      obtain ⟨_,read,run⟩ := returned run
      cases Result.ok_injective (read.symm.trans get)
      obtain ⟨o,child,run⟩ := returned run
      cases o with
      | none => exact ih _ _ _ _ rest prior u run
      | some b =>
        obtain ⟨n,k⟩ := b
        simp only [eq,walk.child,walk.unary] at child
        split at child
        · cases Result.ok_injective child
          obtain ⟨_,_,run⟩ := returned run
          obtain ⟨_,push,run⟩ := returned run
          obtain ⟨_,put,run⟩ := returned run
          exact ih _ _ _ _ ((rest.push (.children read eq inner) push).push (.visit inner) put)
            prior u run
        simp at child
    | slots get each =>
      obtain ⟨_,read,run⟩ := returned run
      cases Result.ok_injective (read.symm.trans get)
      obtain ⟨o,hit,run⟩ := returned run
      cases o with
      | none => exact ih _ _ _ _ rest prior u run
      | some n =>
        rw [fetch] at hit
        have term := each n (List.mem_of_getElem? (Result.ok_injective hit))
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨⟨d,t,b⟩,breaks,run⟩ := returned run
        have unchanged : d = c ∧ t = m := by
          split at breaks
          · obtain ⟨⟨_,_,_⟩,ask,breaks⟩ := returned breaks
            cases Result.ok_injective breaks
            exact position term ask
          cases Result.ok_injective breaks
          exact ⟨rfl,rfl⟩
        obtain ⟨same,clock⟩ := unchanged
        subst d t
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,_,run⟩ := returned run
        obtain ⟨_,push,run⟩ := returned run
        obtain ⟨_,put,run⟩ := returned run
        exact ih _ _ _ _ ((rest.push (.slots read each) push).push (.visit (term _)) put)
          prior u run

theorem walk {v w} (shape : Term g n r) (prior : Safe g c)
    (run : Selection.walk c g a (n,r) v m = .ok (d,w,t)) : Safe g d ∧ Same c d ∧ t = m := by
  unfold signature.roles.Selection.walk at run
  obtain ⟨_,new,run⟩ := returned run
  obtain ⟨_,put,run⟩ := returned run
  exact walkLoop _ _ _ _ _ _ _ _ ((Agenda.fresh new).push (.visit shape) put) prior _ run

end RustM4.Sheet.SourceSheetSignatureCost
