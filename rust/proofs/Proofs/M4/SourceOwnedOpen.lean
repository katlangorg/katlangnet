import Proofs.M4.SourceOpenFinish
import Proofs.M4.SourceOwnedOpenDeclarations
import Proofs.M4.SourceOwnedOpenExpressions
import Proofs.M4.SourceOwnedOpenTargets
import Proofs.M4.SourcePatternFrame

/-! Every list that a waiting frame fills has one owner. It is apart from
the lists of all scopes, and no stored expression takes it. The open list
of a scope is no operand either. The scope that a frame writes to is the
root, or a frame below it still has to close that scope. This holds in each
state the parser reaches, also after a repeated `open` and with errors in
the journal. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser parser.declarations

namespace SourceOwnedOpen

open Access.Root
open SourceImage.Discovery (Job)

variable {a : raw.Tree} {p q : Parser} {x : Action} {xs : List Action} {i : raw.Bundle}
  {d : raw.Body} {ds : List raw.Body} {ks gs : List raw.Bundle}

/-! ## The other operations -/

private theorem reserved_literal {stop} :
    Stays ds gs [] (declarations.Parser.reserved_literal p stop) p.tree p.stack := by
  unfold declarations.Parser.reserved_literal
  owned_walk []

private theorem consume_postfix {kind} :
    Stays ds gs [] (patterns.Parser.consume_postfix p kind) p.tree p.stack := by
  unfold patterns.Parser.consume_postfix
  owned_walk []

private theorem row {text} {v : ScopeState} (own : v.body ∈ ds) :
    Stays ds gs [] (declarations.Parser.row p text v) p.tree p.stack := by
  unfold declarations.Parser.row
  owned_walk [complete_groups,consume_postfix,begin_open,reserved_literal,assignment,named]

private theorem bodies {text step} :
    Stays (scope (.Body step)).toList gs (buffer (.Body step)).toList
      (declarations.Parser.parse_body p text step) p.tree p.stack := by
  rw [declarations.Parser.parse_body.eq_def]
  cases step with
  | Scope => exact row List.mem_cons_self
  | Assignment => exact finish_assignment
  | Property => exact property
  | Head => exact finish_head
  | Clause => exact finish_clause
  | Target => exact open_target List.mem_cons_self
  | More => exact more_targets List.mem_cons_self

private theorem Backed.add : ∀ {new}, (∀ x ∈ new, scope x = none) → Backed xs → Backed (new ++ xs)
  | [],_,h => h
  | _ :: _,free,h =>
    ⟨fun _ eq => by simp [free _ List.mem_cons_self] at eq,
      Backed.add (fun y mem => free y (List.mem_cons_of_mem _ mem)) h⟩

/-- A pattern callback writes only patterns and adds only pattern tasks and exits. -/
private theorem callback {text task} (run : patterns.Parser.parse_pattern p text task = .ok q) :
    Moves [] gs [] p.tree p.stack q.tree q.stack := by
  intro js ⟨xs,stack,own,back,_⟩
  obtain ⟨tree,_,new,next,kind⟩ := source_pattern_frame p text task q xs stack run
  have quiet (x) (mem : x ∈ new) : buffer x = none ∧ scope x = none := by
    rcases kind x mem with rfl | ⟨_,rfl⟩ <;> exact ⟨rfl,rfl⟩
  have lists : buffers (new ++ xs) = buffers xs := by
    have silent := List.filterMap_eq_nil_iff.mpr fun x mem => (quiet x mem).1
    rw [buffers,List.filterMap_append,silent]
    rfl
  refine ⟨_,next,?_,.add (fun x mem => (quiet x mem).2) back,nofun⟩
  rw [lists,tree]
  exact own.edit rfl rfl rfl le_rfl

private theorem dispatched {text} (run : Machine.dispatch text p x = .ok q) :
    Moves (scope x).toList [] (buffer x).toList p.tree p.stack q.tree q.stack := by
  cases x with
  | Exit => cases Result.ok_injective run; exact .edit rfl rfl rfl le_rfl
  | Pattern => exact callback run
  | Body => exact bodies _ run
  | Expr => exact expressions _ run

/-! ## The invariant -/

/-- Reached states include every recovery, so no clean input is assumed. -/
theorem reached {w : Driver.SourceFile} (h : ParserRoom.Reached w p) :
    ∃ xs, Machine.Pending p.stack xs ∧ Owned p.tree (buffers xs) [] ∧ Backed xs := by
  induction h with
  | start =>
    refine ⟨_,w.start.frames,?_,?_,trivial⟩
    · obtain ⟨_,rows,root,_⟩ := Machine.allocation
      have blank : Owned Machine.blank [] [] := by
        constructor <;> simp [openLists,outputLists,Taken,Machine.blank]
      rw [w.start.allocated]
      exact (blank.bundle rows).body root
    rintro _ ⟨⟩
    exact .inl rfl
  | @next m _ s _ _ _ pop run ih =>
    obtain ⟨_ | ⟨x,xs⟩,here,own,back⟩ := ih
    · cases Result.ok_injective ((Machine.done here).symm.trans pop)
    obtain ⟨_,front,rest⟩ := Machine.pop here
    cases Result.ok_injective (front.symm.trans pop)
    rw [buffers_cons] at own
    obtain ⟨ys,next,own,back,_⟩ := dispatched (p := {m with stack := s}) run []
      ⟨xs,rest,by rw [List.append_nil]; exact own,back.2,
        fun d mem => back.1 d (Option.mem_toList.mp mem)⟩
    exact ⟨ys,next,own,back⟩

/-- What holds for a frame that was just taken from the stack and for the frames below it. -/
theorem popped {w : Driver.SourceFile} {s} (seen : ParserRoom.Reached w p)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some x,s))
    (rest : Machine.Pending s xs) : Owned p.tree (buffers (x :: xs)) [] ∧ Backed (x :: xs) := by
  obtain ⟨_ | ⟨y,ys⟩,here,own⟩ := reached seen
  · cases Result.ok_injective ((Machine.done here).symm.trans pop)
  obtain ⟨_,front,tail⟩ := Machine.pop here
  cases Result.ok_injective (front.symm.trans pop)
  cases ParserRoom.Uses.one_stack tail rest
  exact own

/-! ## Consequences -/

theorem Owned.unused (h : Owned a ks gs) (mem : i ∈ ks ++ openLists a) : UnusedOperand a i :=
  fun e stored form => h.idle i mem (.inr ⟨e,stored,form⟩)

theorem Owned.apart (h : Owned a ks gs) (mem : i ∈ ks) : ∀ v ∈ a.bodies.val, Separate i v := by
  intro v stored
  have ⟨outer,_,rows⟩ := List.nodup_append.mp h.once
  have opens := (List.nodup_append.mp outer).2.2
  exact ⟨(opens i mem _ (List.mem_map_of_mem stored)).symm,
    (rows i (List.mem_append_left _ mem) _ (List.mem_map_of_mem stored)).symm⟩

/-- Two scopes share neither of their lists, and one scope has two different lists. -/
theorem Owned.separate (h : Owned a ks gs) {j k : Nat} {v u : raw.Scope}
    (first : a.bodies.val[j]? = some v) (second : a.bodies.val[k]? = some u) :
    u.output ≠ v.opens ∧ (k ≠ j → u.opens ≠ v.opens) := by
  have ⟨outer,_,rows⟩ := List.nodup_append.mp h.once
  have opens := (List.nodup_append.mp outer).2.1
  refine ⟨(rows _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? first)))
    _ (List.mem_map_of_mem (List.mem_of_getElem? second))).symm,fun other same => other ?_⟩
  have low := (List.getElem?_eq_some_iff.mp second).choose
  refine (opens.getElem?_inj (by simpa [openLists] using low)).mp ?_
  simp [openLists,first,second,same]

/-- No waiting frame fills the open list of a stored scope. -/
theorem Owned.waiting (h : Owned a (buffers xs) gs) {v : raw.Scope} (stored : v ∈ a.bodies.val) :
    ∀ x ∈ xs, buffer x ≠ some v.opens := fun _ mem eq =>
  (h.apart (List.mem_filterMap.mpr ⟨_,mem,eq⟩) v stored).1 rfl

/-- The body of a supported scope is among the jobs that the frames keep. -/
theorem Backs.inside (h : Backs xs d) (p : Parser) : Job.body d ∈ parked p xs := by
  refine List.mem_append_left _ ?_
  rcases h with rfl | ⟨_,_,mem⟩
  · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,mem,List.mem_cons_self⟩)

end SourceOwnedOpen

open SourceOwnedOpen

/-- The temporary list of an `open` and the open list of its scope each have one
owner whenever the parser looks for the next target. -/
theorem source_open_buffers : ∀ (o : opens.OpenList) (w : Driver.SourceFile) (p : Parser)
    (s : katlang_kernel.parser.Stack) xs, ParserRoom.Reached w p → p.input.stopped = false →
    katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Body (.More o)),s) →
    Machine.Pending s xs → OpenBuffers p o xs := by
  intro o w p s xs seen _ pop rest
  obtain ⟨own,back,_⟩ := popped seen pop rest
  have mine : o.items ∈ buffers (.Body (.More o) :: xs) := List.mem_cons_self
  refine ⟨own.unused (List.mem_append_left _ mine),own.apart mine,fun x mem eq => ?_,
    fun v read => ?_⟩
  · refine (List.nodup_cons.mp own.once).1 ?_
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filterMap.mpr ⟨x,mem,eq⟩))
  have stored := List.mem_of_getElem? read
  refine ⟨(own.separate read read).1,?_,fun j u other get => ?_,own.drop.waiting stored,
    (back _ rfl).inside p⟩
  · exact own.unused (List.mem_append_right _ (List.mem_map_of_mem stored))
  have ⟨rows,opens⟩ := own.separate read get
  exact ⟨opens fun same => other (UScalar.eq_of_val_eq same),rows⟩

/-- Continuing an open list keeps the parser's jobs accounted for. The list may wait
for one more target or end in a clean or repaired way. -/
theorem source_open_more : ∀ o : opens.OpenList, Preserves (.Body (.More o)) := fun o =>
  open_more o (source_open_buffers o)

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
