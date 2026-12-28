import Proofs.M4.BooleanShape

namespace RustM4.Host.BooleanPair

open Aeneas.Std katlang_kernel RustM2 Structural ParentGraph

variable {g : graph.Graph} {d : Network}

/-- The empty opens and empty pattern array are shared. The two
algorithms are separate visits despite having the same identity. -/
def order : List Part :=
  [.Expr 4#usize,.Rows 3#usize true,.Expr 2#usize,.Body 0#usize,.Rows 0#usize false,
   .Rows 1#usize false,.Expr 0#usize,.Patterns 0#usize,
   .Expr 3#usize,.Body 1#usize,.Rows 2#usize false,.Expr 1#usize]

private theorem atPart (table : Admit.Walk.Table g d) {p : Part} (here : p ∈ d.nodes)
    {es} (kids : Children g true p es) :
    destinations d p = es.map (·.part) ∧ ∀ e ∈ es, e.part ∈ d.nodes := by
  have same := HostRules.children_same (table.read _ here) kids
  exact ⟨by rw [destinations,same],fun e h => table.closed p here e (by rwa [same])⟩

private theorem next {p : Part} {seen xs ps} (step : destinations d p = ps)
    (fresh : p ∉ seen) (rest : Tour d (seen ++ [p]) (ps ++ xs) order) :
    Tour d seen (p::xs) order :=
  .enter fresh (by rwa [step])

theorem Branches.tour (x : Branches g true) (tab : Admit.Walk.Table g d)
    (root : .Expr 4#usize ∈ d.nodes) : Tour d [] [.Expr 4#usize] order := by
  obtain ⟨list,k⟩ := atPart tab root x.list
  obtain ⟨rs,kidsAt⟩ := atPart tab (k _ List.mem_cons_self) x.rows
  obtain ⟨l,a⟩ := atPart tab (kidsAt _ List.mem_cons_self) x.left
  obtain ⟨r,b⟩ := atPart tab (kidsAt _ (List.mem_cons_of_mem _ List.mem_cons_self)) x.right
  obtain ⟨first,f⟩ := atPart tab (a _ List.mem_cons_self) x.before
  obtain ⟨second,t⟩ := atPart tab (b _ List.mem_cons_self) x.after
  obtain ⟨empty,_⟩ := atPart tab (f _ List.mem_cons_self) x.absent
  obtain ⟨p,_⟩ := atPart tab (f (bare (.Patterns 0#usize)) (by simp [kids])) x.patterns
  obtain ⟨one,c⟩ := atPart tab (f (bare (.Rows 1#usize false)) (by simp [kids])) x.first
  obtain ⟨two,e⟩ := atPart tab (t (bare (.Rows 2#usize false)) (by simp [kids])) x.second
  have yes := (atPart tab (c _ List.mem_cons_self) x.yes).1
  have no := (atPart tab (e _ List.mem_cons_self) x.no).1
  simp only [kids,List.map_cons,List.map_nil,bare,rowEdge] at list rs l r first second empty p one two yes no
  refine next list (by simp) ?_
  refine next rs (by simp) ?_
  refine next l (by simp) ?_
  refine next first (by simp) ?_
  refine next empty (by simp) ?_
  refine next one (by simp) ?_
  refine next yes (by simp) ?_
  refine next p (by simp) ?_
  refine next r (by simp) ?_
  refine next second (by simp) ?_
  refine .skip (by simp) ?_
  refine next two (by simp) ?_
  refine next no (by simp) ?_
  exact .skip (by simp) .halt

end RustM4.Host.BooleanPair
