import Proofs.M4.SourceOwnedListOpens
import Proofs.M4.SourceOwnedListDeclarations

/-! Each open list sits directly on the owner of its bundle. This holds in
every state the parser reaches, on every recovery path as well. A finished
row therefore reaches exactly one waiting consumer: the callback below the
list, or the scope whose output it extends. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser

namespace SourceOwnedList

open Access.Root declarations

variable {p q : Parser} {hs ks : List raw.Bundle} {x : Action} {xs : List Action}
  {out : raw.Bundle} {lines : expression.Lines}

/-! ## Scope rows -/

private theorem reserved_literal {stop} :
    Stays (declarations.Parser.reserved_literal p stop) p.tree p.stack := by
  unfold declarations.Parser.reserved_literal
  owns_walk []

/-- Skipping a marker schedules nothing. -/
private theorem then_consumed {β : Type} {P : β → Prop} {kind} {f : Bool → Parser → Result β}
    (h : Held p.tree p.stack ks xs) (tail : ∀ x q, Held q.tree q.stack ks xs → Returns P (f x q)) :
    Returns P (Aeneas.Std.bind (patterns.Parser.consume_postfix p kind)
      (Aeneas.Std.uncurry f)) := by
  refine then_known (Q := fun r => Held r.2.tree r.2.stack ks xs) ?_ fun ⟨x,q⟩ => tail x q
  unfold patterns.Parser.consume_postfix
  owns_walk []

/-- The fields read for the next row still describe the same jobs. -/
private theorem then_still {α β γ δ : Type} {P : β → Prop} {a s} {m : Result (Fields α γ δ)}
    {f : Fields α γ δ → Result β} (_ : Held a s ks xs)
    (first : Returns (fun r => Held r.2.1 r.2.2.2.2.1 ks xs) m)
    (tail : ∀ r t x y u z, Held t u ks xs → Returns P (f (r,t,x,y,u,z))) :
    Returns P (Aeneas.Std.bind m f) :=
  then_known first fun ⟨r,t,x,y,u,z⟩ => tail r t x y u z

private theorem row {text} {st : ScopeState} (h : Held p.tree p.stack ks xs)
    (below : Based st.body xs) : Leaves ks (declarations.Parser.row p text st) := by
  unfold declarations.Parser.row
  owns_walk [then_still,then_consumed,complete_groups,begin_open,reserved_literal,assignment,named]

private theorem bodies {text step} (own : Owned p.tree hs (.Body step :: xs))
    (rest : Machine.Pending p.stack xs) :
    Leaves hs (declarations.Parser.parse_body p text step) := by
  obtain ⟨below,next⟩ := own.next
  have h : Held p.tree p.stack _ xs := ⟨rest,next⟩
  rw [declarations.Parser.parse_body.eq_def]
  cases step with
  | Scope => exact row h below
  | Assignment => exact finish_assignment h
  | Property => exact property h
  | Head => exact finish_head h
  | Clause => exact finish_clause h
  | Target => exact open_target h below
  | More => exact more_targets h below

/-- A pattern callback writes only patterns and adds only pattern tasks and exits. -/
private theorem callback {text task} (h : Held p.tree p.stack hs xs) :
    Leaves hs (patterns.Parser.parse_pattern p text task) := by
  intro q run
  obtain ⟨tree,_,more,next,new⟩ := source_pattern_frame p text task q xs h.frames run
  have base : Owned q.tree hs xs :=
    h.owned.edit (by rw [tree]; exact ⟨rfl,le_rfl,(Edit.refl _).nodes⟩)
  refine ⟨_,next,?_⟩
  clear next
  induction more with
  | nil => exact base
  | cons x more ih =>
    have tail := ih fun y mem => new y (.tail _ mem)
    rcases new x (.head _) with rfl | ⟨_,rfl⟩ <;> exact tail.schedule rfl trivial

private theorem dispatched {text} (own : Owned p.tree [] (x :: xs))
    (rest : Machine.Pending p.stack xs) : Leaves [] (Machine.dispatch text p x) := by
  cases x with
  | Exit => exact done ⟨xs,rest,own.next.2⟩
  | Pattern => exact callback ⟨rest,own.next.2⟩
  | Body => exact bodies own rest
  | Expr => exact expressions own rest

/-- The root stores the two bundles of the first tree. -/
private theorem started : Owned Machine.rootTree [] [Machine.start] := by
  have rows : [] ++ buffers [Machine.start] ++ stored Machine.rootTree =
      [Arena.fresh Machine.output.bundles,0#usize] := rfl
  have first : (Arena.fresh Machine.output.bundles).val = 1 := by
    simp [Arena.index,Arena.list,Machine.output,Machine.blank]
  have size : Machine.rootTree.bundles.val.length = 2 := by
    simp [Arena.list,Machine.rootTree,Arena.addBody,Machine.output,Machine.blank]
  refine ⟨?_,?_,List.nodup_singleton _,?_,fun e mem => ?_,⟨.inl ⟨rfl,rfl⟩,trivial⟩⟩
  · rw [rows]
    refine List.nodup_cons.mpr ⟨fun mem => ?_,List.nodup_singleton _⟩
    simp [List.mem_singleton.mp mem] at first
  · rw [rows,size]
    exact List.forall_mem_cons.mpr ⟨by omega,by simp⟩
  · simp [unfinished,encloses,Machine.start,Arena.list,Machine.rootTree,Arena.addBody]
  simp [Machine.rootTree,Arena.addBody,Machine.output,Machine.blank] at mem

/-- Between two steps no bundle is in hand. No clean input is assumed. -/
theorem reached {w : Driver.SourceFile} (h : ParserRoom.Reached w p) :
    ∃ xs, Machine.Pending p.stack xs ∧ Owned p.tree [] xs := by
  induction h with
  | start =>
    refine ⟨_,w.start.frames,?_⟩
    rw [w.start.allocated]
    exact started
  | @next m _ s _ _ _ pop run ih =>
    obtain ⟨_ | ⟨x,xs⟩,here,own⟩ := ih
    · cases Result.ok_injective ((Machine.done here).symm.trans pop)
    obtain ⟨_,front,rest⟩ := Machine.pop here
    cases Result.ok_injective (front.symm.trans pop)
    obtain ⟨ys,next⟩ := dispatched (p := {m with stack := s}) own rest _ run
    exact ⟨ys,next.frames,next.owned⟩

/-- The owner directly below an open list accounts for its next row. -/
theorem Owned.receives (h : Owned p.tree [] (.Expr (.More out lines) :: xs)) :
    Receives p xs out := by
  obtain ⟨⟨y,ys,rfl,own⟩,next⟩ := h.next
  have once : (buffers (y :: ys) ++ stored p.tree).Nodup := next.once
  obtain ⟨rows,bodies,apart⟩ := List.nodup_append'.mp once
  rcases own with active | ⟨st,rfl,s,read,owner⟩
  · have front : buffers (y :: ys) = out :: buffers ys := List.filterMap_cons_some active
    have mem : out ∈ buffers (y :: ys) := front ▸ .head _
    refine pending_bundle [] ys y (fun e hit use => (next.spare e hit out use).idle mem)
      (fun s hit => ?_) active fun z hit eq => ?_
    · have free := apart mem
      exact ⟨fun eq => free (List.mem_flatMap.mpr ⟨s,hit,by simp [fields,eq]⟩),
        fun eq => free (List.mem_flatMap.mpr ⟨s,hit,by simp [fields,eq]⟩)⟩
    rw [front] at rows
    exact (List.nodup_cons.mp rows).1 (List.mem_filterMap.mpr ⟨z,hit,eq⟩)
  have mem : out ∈ stored p.tree := Outputs.stored ⟨s,read,owner⟩
  have field {u : raw.Scope} (eq : u.opens = out ∨ u.output = out) : out ∈ fields u := by
    rcases eq with rfl | rfl <;> simp [fields]
  have away (j : raw.Body) u (ne : j ≠ st.body) (get : p.tree.bodies.val[j.val]? = some u) :
      Separate out u := by
    have clash (eq : u.opens = out ∨ u.output = out) : False :=
      ne (UScalar.eq_of_val_eq (unique bodies get read (field eq) (field (.inr owner))))
    exact ⟨fun eq => clash (.inl eq),fun eq => clash (.inr eq)⟩
  obtain ⟨open',inside⟩ : st.body ∈ unfinished ys ∧ SourceImage.Discovery.Job.body st.body ∈
      saved p.tree ys := by
    rcases next.stacked.1 with ⟨rfl,root⟩ | ⟨what,pos,zs,rfl⟩
    · simp [unfinished,saved,root]
    exact ⟨.head _,.head _⟩
  exact output_bundle read owner (owner ▸ distinct bodies (List.mem_of_getElem? read))
    (fun e hit use => (next.spare e hit out use).output st.body open' ⟨s,read,owner⟩) away
    (fun z hit eq => apart (List.mem_filterMap.mpr ⟨z,hit,eq⟩) mem) (List.mem_append_left _ inside)

end SourceOwnedList

/-- The bundle of a popped list has one waiting consumer, so it can take the row. -/
theorem source_list_receiver (out : raw.Bundle) (lines : expression.Lines)
    (w : Driver.SourceFile) (p : Parser) (s : katlang_kernel.parser.Stack) (xs : List Action)
    (seen : ParserRoom.Reached w p) (_ : p.input.stopped = false)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some (.Expr (.More out lines)),s))
    (rest : Machine.Pending s xs) : Receives p xs out := by
  obtain ⟨_ | ⟨x,ys⟩,here,own⟩ := SourceOwnedList.reached seen
  · cases Result.ok_injective ((Machine.done here).symm.trans pop)
  obtain ⟨_,front,tail⟩ := Machine.pop here
  cases Result.ok_injective (front.symm.trans pop)
  cases ParserRoom.Uses.one_stack tail rest
  exact own.receives

/-- Every list step keeps the parser's jobs accounted for. -/
theorem source_more_action (out : raw.Bundle) (lines : expression.Lines) :
    Preserves (.Expr (.More out lines)) :=
  more_action out lines (source_list_receiver out lines)

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
