import Proofs.M4.MeterDocument
import Proofs.M4.SourcePatternFrame
import Proofs.M4.SourceSharedFallbacksDeclarations
import Proofs.M4.SourceSharedFallbacksExpressions
import Proofs.M4.SourceSharedFallbacksTargets

/-! Every state of the parser keeps one choice of receivers for the stored and
the suspended dots. Each parsed document has such a choice for its table of
expressions. -/

namespace RustM4.Configured.SourceSharedFallbacks

open Aeneas.Std katlang_kernel RustM3 parser Access.Root declarations

variable {p q : Parser} {h : Cell} {x : Action}

private theorem reserved_literal {stop} :
    Stays h (declarations.Parser.reserved_literal p stop) p.tree p.stack := by
  unfold declarations.Parser.reserved_literal
  shared_walk []

private theorem consume_postfix {kind} :
    Stays h (patterns.Parser.consume_postfix p kind) p.tree p.stack := by
  unfold patterns.Parser.consume_postfix
  shared_walk []

private theorem row {text scope} :
    Stays h (declarations.Parser.row p text scope) p.tree p.stack := by
  unfold declarations.Parser.row
  shared_walk [complete_groups,consume_postfix,begin_open,reserved_literal,assignment,named]

private theorem bodies {text step} :
    Stays h (declarations.Parser.parse_body p text step) p.tree p.stack := by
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
private theorem callback {text task} (run : patterns.Parser.parse_pattern p text task = .ok q) :
    Moves h p.tree p.stack q.tree q.stack := by
  rintro ⟨K,xs,fine,stack,all⟩
  obtain ⟨tree,_,new,next,kind⟩ :=
    SourceAdmission.source_pattern_frame p text task q xs stack run
  have cells : forms q.tree = forms p.tree := by rw [tree]; rfl
  refine ⟨K,_,cells ▸ fine,next,fun y mem => ?_⟩
  rw [cells]
  rw [List.map_append] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact all _ List.mem_cons_self
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨z,here,rfl⟩ := List.mem_map.mp mem
    rcases kind z here with rfl | ⟨_,rfl⟩ <;> trivial
  exact all y (List.mem_cons_of_mem _ mem)

/-- A step may store the dot that it waited with. -/
private theorem dispatched {text} (run : Machine.dispatch text p x = .ok q) :
    Moves (awaited x) p.tree p.stack q.tree q.stack := by
  cases x with
  | Exit => cases Result.ok_injective run; exact id
  | Pattern => exact callback run
  | Body => exact bodies _ run
  | Expr => exact expressions _ run

private theorem reached {w : Driver.SourceFile} (h : ParserRoom.Reached w p) :
    Held .other p.tree p.stack := by
  induction h with
  | start =>
    have empty : forms w.initial.tree = [] := by
      rw [w.start.allocated]
      rfl
    refine ⟨fun _ => (false,0),_,?_,w.start.frames,by simp [Sound,awaited,Machine.start]⟩
    rw [empty]
    exact ⟨by simp,nofun⟩
  | @next m _ s _ _ _ pop run ih =>
    obtain ⟨K,_ | ⟨x,xs⟩,fine,here,all⟩ := ih
    · cases Result.ok_injective ((Machine.done here).symm.trans pop)
    obtain ⟨_,front,rest⟩ := Machine.pop here
    cases Result.ok_injective (front.symm.trans pop)
    exact (dispatched (p := {m with stack := s}) run
      ⟨K,xs,fine,rest,fun y mem => all y (List.mem_cons_of_mem _ mem)⟩).drop

/-- All dots of a parsed document fit one choice of receivers. An oversized
text has no expressions at all. -/
theorem parsed {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (read : parser.parse t cap profile = .ok d) : ∃ K, Fine K (forms d.tree) := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨_,_,_,_,_,q,seen,_,tree⟩ := ParserRoom.actual le read
    obtain ⟨K,_,fine,_⟩ := reached seen
    exact ⟨K,tree ▸ fine⟩
  obtain ⟨_,again,_,blank,_⟩ := source_limit t cap profile (by omega)
  cases Result.ok_injective (again.symm.trans read)
  have zero := ParserRoom.Meter.tokenless_cost again blank
  have none : d.tree.nodes.val = [] := by
    simp only [ParserRoom.Meter.cells,ParserRoom.TablesUsed] at zero
    exact List.length_eq_zero_iff.mp (by omega)
  exact ⟨fun _ => (false,0),by simp [forms,none],nofun⟩

end RustM4.Configured.SourceSharedFallbacks
