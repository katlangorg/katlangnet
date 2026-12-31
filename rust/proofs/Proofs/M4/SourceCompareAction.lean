import Proofs.M4.SourceCompareTables

/-! A comparison step replaces the roots held by its frame and the
register by those of the next frame, or by the comparison node.
A depth refusal keeps the register and makes the path unclean. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery SourceFormJobs

variable {p q : Parser} {xs : List Action} {first last : raw.Node} {c : Option raw.Chain}
  {prev : Usize} {op : layout.Index} {lhs : raw.Node} {k : raw.Chain}

private theorem substitute {a : raw.Tree} {js us vs : List Job}
    (prior : Covers a (us ++ js))
    (change : ∀ i, Through a i us → Through a i vs) : Covers a (vs ++ js) := by
  intro i s get nonempty
  obtain ⟨j,mem,path⟩ := prior i s get nonempty
  rcases List.mem_append.mp mem with old | tail
  · obtain ⟨y,m,h⟩ := change i ⟨j,old,path⟩
    exact ⟨y,List.mem_append_left _ m,h⟩
  exact ⟨j,List.mem_append_right _ tail,path⟩

private theorem not_tail {s : katlang_kernel.parser.Stack} {x y : Action}
    (a : Machine.Pending s xs) (b : Machine.Pending s (x :: y :: xs)) : False := by
  have eq := congrArg List.length (Uses.one_stack a b)
  simp at eq
  omega

private theorem suspended {d pos}
    (call : expression.Parser.comparison p first c prev op = .ok q)
    (tail : Machine.Pending p.stack xs) (get : p.result = some last)
    (next : Machine.Pending q.stack
      (.Expr (.Expression 6#usize) :: .Expr (.Compare lhs (some k) d pos) :: xs))
    (clean : Journal.Clean (Journal.stamp q.input))
    (prior : Covers q.tree ((.row last :: comparison p.tree first c) ++ parked q xs)) :
    Covers q.tree (comparison q.tree lhs (some k) ++ parked q xs) := by
  rcases compare_paths call tail get clean with ⟨_,_,_,_,stack,paths⟩ | ⟨same,_⟩
  · cases Uses.one_stack stack next
    exact substitute prior (fun i => (paths i).mpr)
  exact (not_tail (same.symm ▸ tail) next).elim

private theorem completed {n : raw.Node}
    (call : expression.Parser.comparison p first c prev op = .ok q)
    (tail : Machine.Pending p.stack xs) (get : p.result = some last)
    (next : Machine.Pending q.stack xs) (read : q.result = some n)
    (clean : Journal.Clean (Journal.stamp q.input))
    (prior : Covers q.tree ((.row last :: comparison p.tree first c) ++ parked q xs)) :
    Covers q.tree (.row n :: parked q xs) := by
  rcases compare_paths call tail get clean with ⟨_,_,_,_,stack,_⟩ | ⟨_,_,result,paths⟩
  · exact (not_tail next stack).elim
  cases Option.some.inj (read.symm.trans result)
  exact substitute (vs := [.row n]) prior
    (fun i h => ⟨_,List.mem_cons_self,(paths i).mpr h⟩)

private theorem comparison_prefix
    (call : expression.Parser.comparison p first c prev op = .ok q)
    (tail : Machine.Pending p.stack xs)
    (free : ∀ i : raw.Chain, c.elim (i.val = p.tree.links.val.length) (fun h => i = h) → FreeLink p.tree xs i)
    (prior : Roots p (.Expr (.Compare first c prev op) :: xs))
    (clean : Journal.Clean (Journal.stamp q.input) → Journal.Clean (Journal.stamp p.input)) :
    Active q := by
  obtain ⟨last,lhs,rhs,key,get,replace,shape,other,place,children,finish⟩ :=
    source_compare_paths call tail
  have spare : FreeLink p.tree xs key := by
    apply free
    cases c with
    | none => exact place
    | some => exact place.1
  have same (i) (eq : c = some i) : lhs = first := by subst c; exact place.2
  have older : p.tree.nodes.val <+: q.tree.nodes.val := by
    rcases finish with ⟨eq,_⟩ | ⟨_,⟨eq,_⟩ | ⟨_,_,_,_,added,_⟩⟩
    · rw [eq]
    · rw [eq]
    exact ⟨_,added.symm⟩
  have update : LinkUpdate p q xs key := ⟨spare,shape,other,older⟩
  have parkedEq := update.tail (congrArg parser.declarations.Declarations.tables (compare_tables call))
  have before : jobs p (.Expr (.Compare first c prev op) :: xs) =
      (.row last :: comparison p.tree first c) ++ parked q xs := by
    simp [jobs,needs,Blocks.consumes,parkedEq,get]
    simp [parked,saved,held,families,Registry.key,Registry.levels]
  unfold Roots at prior
  rw [before] at prior
  have inputs : Frontier p.tree (uses q.tree (.Comparison lhs key) ++ parked q xs) := by
    have old := compared_operands prior.1 replace same
    rw [children,List.append_assoc]
    cases c with
    | none => exact old
    | some i => rw [same i rfl] at old; exact old
  have moved : Frontier q.tree (uses q.tree (.Comparison lhs key) ++ parked q xs) := by
    obtain ⟨rs,valid,bal,nodup⟩ := inputs
    exact ⟨rs,fun r h => update.record r (valid r h),bal,nodup⟩
  rcases finish with ⟨_,_,d,pos,next⟩ | ⟨stack,stop | ⟨n,e,read,addr,added,form⟩⟩
  · have after : jobs q (.Expr (.Expression 6#usize) ::
        .Expr (.Compare lhs (some key) d pos) :: xs) =
        comparison q.tree lhs (some key) ++ parked q xs := by
      simp [jobs,needs,Blocks.consumes,parked,saved,held,families,Registry.key,Registry.levels]
    refine ⟨_,next,?_⟩
    unfold Roots
    rw [after]
    refine ⟨moved,fun h => ?_⟩
    obtain ⟨cover,on,route⟩ := prior.2 (clean h)
    exact ⟨suspended call tail get next h (update.paths cover),fun _ => rfl,on,route⟩
  · apply returned_row (xs := xs) (by rwa [stack])
    · exact ⟨last,stop.2.1.trans get,Frontier.discard
        (ys := comparison p.tree first c) (by
          obtain ⟨rs,valid,bal,nodup⟩ := prior.1
          exact (show Frontier q.tree ((.row last :: comparison p.tree first c) ++ parked q xs)
            from ⟨rs,fun r h => update.record r (valid r h),bal,nodup⟩).permute List.perm_middle.symm)⟩
    exact fun h => (stop.2.2 h).elim
  have next : Machine.Pending q.stack xs := by rwa [stack]
  apply returned_row next
  · have hit : q.tree.nodes.val[n.val]? = some e := by simp [added,addr]
    refine ⟨n,read,Frontier.expression (a := p.tree) ?_ (by simp [addr]) hit update.record⟩
    rwa [form]
  intro h
  obtain ⟨cover,on,route⟩ := prior.2 (clean h)
  exact ⟨on rfl,route,n,read,completed call tail get next read h (update.paths cover)⟩

/-- Only the current chain is written. Its slot cannot be shared with a
completed comparison or with another frame waiting further down. -/
def LinkOwnership :=
  ∀ (w : Driver.SourceFile) (p : Parser) (s : katlang_kernel.parser.Stack) xs
    (n : raw.Node) (c : Option raw.Chain) d pos,
    ParserRoom.Reached w p → p.input.stopped = false →
    katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Expr (.Compare n c d pos)),s) →
    Machine.Pending s xs → ∀ i : raw.Chain,
      c.elim (i.val = p.tree.links.val.length) (fun h => i = h) → FreeLink p.tree xs i

theorem compare_action (owned : LinkOwnership) (n : raw.Node) (chain : Option raw.Chain)
    (d : Usize) (pos : layout.Index) : Preserves (.Expr (.Compare n chain d pos)) := by
  intro w p s xs q seen live pop tail prior call _
  exact comparison_prefix (p := {p with stack := s}) (first := n) (c := chain)
    (prev := d) (op := pos) call tail (owned w p s xs n chain d pos seen live pop tail)
    prior (Journal.dispatch call).clean

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
