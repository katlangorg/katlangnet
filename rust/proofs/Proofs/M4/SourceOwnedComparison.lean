import Proofs.M4.SourceOwnedComparisonOpens
import Proofs.M4.SourceOwnedComparisonDeclarations
import Proofs.M4.SourceCompareAction
import Proofs.M4.SourcePatternFrame

/-! Every chain that is still being written belongs to exactly one
suspended comparison, and no stored comparison refers to it. This holds
in each state the parser reaches, on every recovery path as well. A
comparison step therefore owns the link list it extends. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser

namespace SourceOwnedComparison

open Access.Root declarations

variable {a b : raw.Tree} {s u : katlang_kernel.parser.Stack} {p q : Parser}
  {x : Action} {xs : List Action} {n : raw.Node} {c : Option raw.Chain} {d : Usize}
  {pos : layout.Index} {i : raw.Chain}

/-! ## The other operations -/

private theorem reserved_literal {stop} :
    Stays (declarations.Parser.reserved_literal p stop) p.tree p.stack := by
  unfold declarations.Parser.reserved_literal
  stays_walk []

private theorem consume_postfix {kind} :
    Stays (patterns.Parser.consume_postfix p kind) p.tree p.stack := by
  unfold patterns.Parser.consume_postfix
  stays_walk []

private theorem row {text scope} : Stays (declarations.Parser.row p text scope) p.tree p.stack := by
  unfold declarations.Parser.row
  stays_walk [complete_groups,consume_postfix,begin_open,reserved_literal,assignment,named]

private theorem bodies {text step} :
    Stays (declarations.Parser.parse_body p text step) p.tree p.stack := by
  rw [declarations.Parser.parse_body.eq_def]
  cases step with
  | Scope => exact row
  | Assignment => exact finish_assignment
  | Property => exact property
  | Head => exact finish_head
  | Clause => exact finish_clause
  | Target => exact open_target
  | More => exact more_targets

/-- A pattern callback writes only patterns and adds only pattern tasks and exits. -/
private theorem callback {text task} (rest : Machine.Pending p.stack xs)
    (run : patterns.Parser.parse_pattern p text task = .ok q) :
    Quiet p.tree p.stack q.tree q.stack := by
  obtain ⟨tree,_⟩ := source_pattern_frame p text task q xs rest run
  have edit : Quiet p.tree p.stack q.tree p.stack := .edit (by rw [tree]) (by rw [tree])
  refine ⟨edit.links,edit.named,fun ys prior => ?_⟩
  obtain ⟨_,_,more,next,new⟩ := source_pattern_frame p text task q ys prior run
  have silent : chains more = [] := List.filterMap_eq_nil_iff.mpr fun x mem => by
    rcases new x mem with rfl | ⟨_,rfl⟩ <;> rfl
  exact ⟨_,next,by rw [chains,List.filterMap_append]; exact congrArg (· ++ chains ys) silent⟩

/-! ## The invariant -/

/-- Chains in use are indices of the link table. Those of the suspended
comparisons are distinct from each other and from every stored one. -/
structure Owned (a : raw.Tree) (xs : List Action) : Prop where
  once : (chains xs).Nodup
  apart : ∀ k ∈ chains xs, ¬Named a k
  known : ∀ k, k ∈ chains xs ∨ Named a k → k.val < a.links.val.length

private theorem Owned.tail (h : Owned a (x :: xs)) : Owned a xs := by
  have sub : (chains xs).Sublist (chains (x :: xs)) :=
    (List.sublist_cons_self x xs).filterMap pending
  exact ⟨h.once.sublist sub,fun k mem => h.apart k (sub.subset mem),
    fun k use => h.known k (use.imp_left (sub.subset ·))⟩

private theorem Owned.quiet (h : Owned a xs) (rest : Machine.Pending s xs) (step : Quiet a s b u) :
    ∃ ys, Machine.Pending u ys ∧ Owned b ys := by
  obtain ⟨ys,next,same⟩ := step.stack xs rest
  refine ⟨ys,next,same ▸ h.once,fun k mem use => h.apart k (same ▸ mem) (step.named k use),
    fun k use => ?_⟩
  rw [step.links]
  exact h.known k (use.imp (same ▸ ·) (step.named k))

/-- A comparison writes a new slot or the slot held by its own frame. -/
private theorem Owned.unused (h : Owned a (.Expr (.Compare n c d pos) :: xs))
    (own : c.elim (i.val = a.links.val.length) (fun k => i = k)) :
    i ∉ chains xs ∧ ¬Named a i := by
  cases c with
  | none =>
    have fresh (use : i ∈ chains xs ∨ Named a i) : False := by
      have low := h.known i use
      simp only [Option.elim_none] at own
      omega
    exact ⟨fun mem => fresh (.inl mem),fun use => fresh (.inr use)⟩
  | some k =>
    cases own
    exact ⟨(List.nodup_cons.mp h.once).1,h.apart i List.mem_cons_self⟩

/-- The written slot is in the new table on every return, a depth refusal
included, because the new operand is already stored there. A frame that
waits for one more operand holds the same slot above the same tail. -/
private theorem compared {prev op} (h : Owned p.tree (.Expr (.Compare n c prev op) :: xs))
    (rest : Machine.Pending p.stack xs)
    (call : expression.Parser.comparison p n c prev op = .ok q) :
    ∃ ys, Machine.Pending q.stack ys ∧ Owned q.tree ys := by
  obtain ⟨_,_,_,k,_,_,_,others,place,children,finish⟩ := source_compare_paths call rest
  have free : k ∉ chains xs ∧ ¬Named p.tree k := h.unused <| by
    cases c with
    | none => exact place
    | some => exact place.1
  have named (j) (use : Named q.tree j) : Named p.tree j ∨ j = k := by
    obtain ⟨e,mem,m,form⟩ := use
    rcases finish with ⟨nodes,_⟩ | ⟨_,⟨nodes,_⟩ | ⟨_,x,_,_,nodes,made⟩⟩ <;> rw [nodes] at mem
    · exact .inl ⟨e,mem,m,form⟩
    · exact .inl ⟨e,mem,m,form⟩
    rcases List.mem_append.mp mem with here | last
    · exact .inl ⟨e,here,m,form⟩
    cases List.mem_singleton.mp last
    cases made.symm.trans form
    exact .inr rfl
  have inside : k.val < q.tree.links.val.length := by
    by_contra out
    have gone : q.tree.links.val[k.val]? = none := List.getElem?_eq_none (by omega)
    have size := congrArg List.length children
    cases c <;> simp [SourceFormJobs.uses,gone] at size
  have old (j : raw.Chain) (use : j ∈ chains xs ∨ Named p.tree j) :
      j.val < q.tree.links.val.length := by
    have low := h.tail.known j use
    by_cases same : j.val = k.val
    · omega
    have get := others j.val same
    rw [List.getElem?_eq_getElem low] at get
    exact (List.getElem?_eq_some_iff.mp get).choose
  have tail : Owned q.tree xs := by
    refine ⟨h.tail.once,fun j mem use => ?_,fun j use => ?_⟩
    · rcases named j use with use | rfl
      · exact h.tail.apart j mem use
      exact free.1 mem
    rcases use with mem | use
    · exact old j (.inl mem)
    rcases named j use with use | rfl
    · exact old j (.inr use)
    exact inside
  rcases finish with ⟨nodes,_,_,_,next⟩ | ⟨stack,_⟩
  · refine ⟨_,next,List.nodup_cons.mpr ⟨free.1,tail.once⟩,?_,fun j use => ?_⟩
    · exact List.forall_mem_cons.mpr ⟨by rw [Named,nodes]; exact free.2,tail.apart⟩
    rcases use with mem | use
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact inside
      exact tail.known j (.inl mem)
    exact tail.known j (.inr use)
  exact ⟨xs,stack ▸ rest,tail⟩

private theorem dispatched {text} (h : Owned p.tree (x :: xs)) (rest : Machine.Pending p.stack xs)
    (run : Machine.dispatch text p x = .ok q) :
    ∃ ys, Machine.Pending q.stack ys ∧ Owned q.tree ys := by
  cases x with
  | Exit => cases Result.ok_injective run; exact ⟨xs,rest,h.tail⟩
  | Pattern => exact h.tail.quiet rest (callback rest run)
  | Body => exact h.tail.quiet rest (bodies _ run)
  | Expr step =>
    change expression.Parser.parse_expression p step = .ok q at run
    cases step
    case Compare => exact compared h rest run
    all_goals exact h.tail.quiet rest (expressions (by simp) _ run)

/-- Reached states include every recovery, so no clean input is assumed. -/
theorem reached {w : Driver.SourceFile} (h : ParserRoom.Reached w p) :
    ∃ xs, Machine.Pending p.stack xs ∧ Owned p.tree xs := by
  induction h with
  | start =>
    refine ⟨_,w.start.frames,?_⟩
    rw [w.start.allocated]
    have empty (k) : ¬Named Machine.rootTree k := by
      rintro ⟨_,mem,_⟩
      simp [Machine.rootTree,Arena.addBody,Machine.output,Machine.blank] at mem
    exact ⟨.nil,nofun,fun k use => (use.elim nofun (empty k)).elim⟩
  | @next m _ s _ _ _ pop run ih =>
    obtain ⟨_ | ⟨x,xs⟩,here,own⟩ := ih
    · cases Result.ok_injective ((Machine.done here).symm.trans pop)
    obtain ⟨_,front,rest⟩ := Machine.pop here
    cases Result.ok_injective (front.symm.trans pop)
    exact dispatched (p := {m with stack := s}) own rest run

end SourceOwnedComparison

/-- The slot a comparison step writes is named by no stored comparison and
by no other suspended one. -/
theorem source_link_ownership : LinkOwnership := by
  intro w p s xs n c d pos seen _ pop rest i own
  obtain ⟨_ | ⟨x,ys⟩,here,owned⟩ := SourceOwnedComparison.reached seen
  · cases Result.ok_injective ((Machine.done here).symm.trans pop)
  obtain ⟨_,front,tail⟩ := Machine.pop here
  cases Result.ok_injective (front.symm.trans pop)
  cases ParserRoom.Uses.one_stack tail rest
  obtain ⟨parked,stored⟩ := owned.unused own
  exact ⟨fun e mem n form => stored ⟨e,mem,n,form⟩,
    fun _ _ _ mem => parked (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)⟩

/-- Every comparison step keeps the parser's jobs accounted for. -/
theorem source_comparison_action (n : raw.Node) (c : Option raw.Chain) (d : Usize)
    (pos : layout.Index) : Preserves (.Expr (.Compare n c d pos)) :=
  compare_action source_link_ownership n c d pos

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
