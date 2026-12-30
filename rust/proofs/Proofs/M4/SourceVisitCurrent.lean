import Proofs.M4.SourceVisitLevel

/-! A selected visit can rely on the memo only after every child of
the earlier occurrence passed. Descend at the least height that fits
the current part so a child cannot reuse this unfinished visit. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel Completion ParentGraph HostRules
open Structural (Diagram Layout Children Part)

variable {g : graph.Graph} {id : graph.Instance} {v : admission.Verdict}
    {i : graph.Node} {acc : Slice host.Access} {d : Diagram} {r : Network}
    (facts : Wrapper g id v i acc) (bounds : Remaining g)
    (layout : Layout g .Evaluation d) (start : .Expr i ∈ d.nodes)
    (depth : Structural.Below d (.Expr i) 300) (active : Active g i (selected g r))
    (nodes : r.nodes = d.nodes)
    (edges : ∀ p ∈ r.nodes, Children g true p (r.children p) ∧
      (r.children p).Perm (d.edges p))
    {s : admission.order.Order} {keep : graph.Instance → Bool} {R : Regions.Store}
    (scan : admission.order.declarations g (.Expr i) = .ok s) (marks : Listing s keep)
    (reg : Regions.Storage g (selected g r) (.Expr i) R s.after.val)
    {state : Validation} {rest : List Job} {k : Usize} {path : Path} {title : Option graph.Name}

include facts bounds layout start depth active nodes edges scan marks reg

theorem visit_current {h : Nat} {q : Part}
    (vis : VisitNames g i r R keep) (checks : AlgorithmChecks g i r s keep R)
    (targets : ∀ j t, HostRules.target g j = some t → available g (.Body j) = true)
    (ind : VisitLevel g i r s keep R h)
    (seen : Seen g keep (.Expr i) ⟨q,path,title⟩) (yes : available g q = true)
    (tall : Tall (Kid (selected g r)) (h+1) q) :
    ChildVisit g (selected g r) s keep R (h+1) ⟨q,path,title⟩ := by
  intro context label y rest t out code tag live sound stack room run ok
  simp only at code tag stack
  by_cases shallow : Tall (Kid (selected g r)) h q
  · exact ind _ seen (fun _ => shallow) code tag live
      (fun p a hit small => sound p a hit (small.more (Nat.le_succ h))) stack (by omega) run ok
  rcases advance_loop (s := s) (P := fun _ => False) live with stop|⟨clock,bill,ready⟩
  · exact (visit_running run ok stop).elim
  obtain ⟨jobs,pop,tail⟩ := Stack.pop stack
  obtain ⟨z,enter,step⟩ := visit_entry facts bounds layout start depth active nodes edges
    scan marks reg vis checks seen yes (ready.todo jobs) tail code tag (by omega)
  have go := step_enter (s := s) live.calm bill pop enter
  have next := go.symm.trans run
  obtain ⟨_,examined,_⟩ := visit_location facts bounds layout start active nodes edges seen
  have here := examined.live yes
  cases step with
  | limit paid stop => exact (visit_running next ok (exhausted_loop paid stop)).elim
  | @again key hit placed kept old live' stack' same _ =>
    refine .inr ⟨z,⟨go,live',stack',⟨[],by simp [same]⟩,kept,fun p a new => .inl (old p a new)⟩,?_⟩
    exact vis.reuse facts.parents bounds targets examined (sound q key hit tall) placed
  | @refused bad _ _ err fault =>
    have eq : admission.validation.check_loop g s z = .ok (z.clock,some bad) := by
      rw [admission.validation.check_loop]
      simp [err,core.option.Option.is_none]
    cases Result.ok_injective (next.symm.trans eq)
    exact .inl ⟨bad,rfl,fun _ => .fault fault⟩
  | @opened key cs fault down waits live' grows kept added placed _ =>
    have finish {x : Validation} (more : Calm g (selected g r) s keep R z x rest)
        (all : ∀ c ∈ cs, Passes g keep c) :
        ∃ x, Calm g (selected g r) s keep R y x rest ∧ Passes g keep ⟨q,path,title⟩ := by
      have pass : Passes g keep ⟨q,path,title⟩ := .intro fault down all
      obtain ⟨a,eq⟩ := grows
      obtain ⟨b,eq'⟩ := more.grows
      refine ⟨x,⟨go.trans more.run,more.live,more.stack,⟨a ++ b,by rw [eq',eq,List.append_assoc]⟩,
        fun p j hit => more.kept p j (kept p j hit),?_⟩,pass⟩
      intro p j hit
      rcases more.learned p j hit with mid|new
      · rcases added p j mid with old|⟨rfl,rfl⟩
        · exact .inl old
        · exact .inr ⟨_,rfl,pass,placed.grow ⟨_,eq'⟩⟩
      · exact .inr new
    generalize eqf : (⟨q,path,title⟩ : Frame) = f at down waits
    cases waits with
    | nothing stack' =>
      subst eqf
      exact .inr (finish ⟨rfl,live',stack',⟨[],by simp⟩,fun _ _ hit => hit,fun _ _ hit => .inl hit⟩
        (by simp))
    | @children point p' names n' arcs part first code' tag' kids owner stack' =>
      subst eqf
      simp only at part kids owner
      have sound' : Sound g (selected g r) R keep h z := by
        intro p j hit small
        rcases added p j hit with old|⟨rfl,_⟩
        · obtain ⟨a,eq⟩ := grows
          rw [eq]
          exact (sound p j old (small.more (Nat.le_succ h))).grow
        · exact (shallow small).elim
      have zero : point.index.val = 0 := by rw [first]; rfl
      have each := visit_smaller active here seen down tall ind facts.parents bounds
      obtain ⟨_,read,size⟩ := source_reads facts bounds layout start depth active nodes edges scan q
        ((source_part facts bounds layout start depth active nodes edges scan q).1.mpr here.2)
      rw [←children_same kids read] at size
      rcases visit_children kids owner each size (by omega) part code' tag' (by omega)
        live' sound' stack' next ok with ⟨bad,result,before,c,after,eq,quiet,fails⟩|⟨x,more,all⟩
      · rw [zero,List.drop_zero] at eq
        rw [eq] at down
        exact .inl ⟨bad,result,fails_below fault down quiet fails⟩
      · rw [zero,List.drop_zero] at all
        exact .inr (finish more all)

end RustM4.SourceAdmission
