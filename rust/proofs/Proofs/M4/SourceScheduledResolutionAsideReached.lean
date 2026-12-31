import Proofs.M4.SourceScheduledResolutionAsideOpens
import Proofs.M4.SourceScheduledResolutionBare

/-! Every parser state sets its spare names aside, so no open row of a
parsed document holds the fallback of a dot. -/

namespace RustM4.Configured.SourceScheduledResolution
namespace Aside
namespace Pass

open RustM4 RustM4.ParserRoom Aeneas.Std katlang_kernel RustM3 parser RustM2 Access.Root
open Targets.Pass (View)
open declarations

variable {F : Nat → Prop}
set_option maxHeartbeats 640000 in
theorem row (p : Parser) (text) (scope : ScopeState) :
    Stays F p.tree p.stack p.result (declarations.Parser.row p text scope) := by
  intro q run start
  rw [declarations.Parser.row] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨eof,_,run⟩ := returned run
  cases eof
  case true => exact complete_groups p _ q run start
  obtain ⟨closer,_,run⟩ := returned run
  cases closer
  case true =>
    obtain ⟨⟨_,root⟩,_,run⟩ := returned run
    cases root
    · exact complete_groups p _ q run start
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have next := plan (F := F) _ _ q run
    exact next start
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨grace,_,run⟩ := returned run
  obtain ⟨⟨u,t,v,c,s,o⟩,move,run⟩ := returned run
  have mid : Moves F p.tree p.stack p.result t s o := by
    cases grace
    · cases Result.ok_injective move;exact Moves.refl _ _ _
    obtain ⟨⟨_,_⟩,_,move⟩ := returned move
    obtain ⟨⟨_,_⟩,suf,move⟩ := returned move
    obtain ⟨_,_,move⟩ := returned move
    obtain ⟨_,_,move⟩ := returned move
    cases Result.ok_injective move
    have applied := consume (F := F) _ _ _ suf
    exact applied
  obtain ⟨head,_,run⟩ := returned run
  obtain ⟨opening,_,run⟩ := returned run
  cases opening
  case true =>
    have step := begin_open (F := F) _ _ _ run
    exact mid.trans step start
  obtain ⟨p1,schedule,run⟩ := returned run
  have pushed : Moves F t s o p1.tree p1.stack p1.result := plan (F := F) _ _ p1 schedule
  have state := mid.trans pushed
  cases head with
  | None =>
    obtain ⟨_,_,run⟩ := returned run
    exact state.trans (Pass.list p1 _ _ _ run) start
  | Open | GracedProperty => simp at run
  | PublicOpen =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact state start
  | Property | PublicProperty | Clause | PublicClause =>
    exact state.trans (named p1 _ _ _ _ _ run) start
  | Reserved => exact state.trans (reserved_literal p1 _ _ run) start
  | Binding =>
    have next := assignment (F := F) p1 _ _ _ run
    exact state.trans next start

theorem bodies (p : Parser) (text task) :
    Stays F p.tree p.stack p.result (declarations.Parser.parse_body p text task) := by
  rw [declarations.Parser.parse_body.eq_def]
  cases task with
  | Assignment => apply finish_assignment
  | Scope => apply row
  | Head => apply finish_head
  | Target => apply open_target
  | More => apply more_targets
  | Property => apply property
  | Clause => apply finish_clause

end Pass

open RustM4 RustM4.ParserRoom Aeneas.Std katlang_kernel RustM3 parser RustM2 Access.Root

/-- Each reached parser state has a set of names that stand aside. -/
theorem reached {w : Driver.SourceFile} {p : Parser} (path : Reached w p) :
    ∃ F, Valid F p := by
  induction path with
  | start =>
    refine ⟨fun _ => False,?_,?_,_,w.start.frames,?_⟩
    · rw [w.start.allocated]
      constructor <;> simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,
        Machine.blank,Machine.extend,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,
        Arena.fresh]
    · rw [w.start.allocated]
      simp [Machine.root,Machine.setup]
    intro x mem
    cases List.mem_singleton.mp mem
    exact trivial
  | @next m a s q _ _ pop step ih =>
    obtain ⟨F,ih⟩ := ih
    obtain ⟨before,safe⟩ := ih.pop pop
    let old := {m with stack := s}
    cases a with
    | Expr e => exact expressions (p := old) before safe step
    | Body d => exact ⟨F,Pass.bodies old w.text d q step before⟩
    | Pattern x => exact ⟨F,Pass.patterns old w.text x q step before⟩
    | Exit => cases Result.ok_injective step; exact ⟨F,before⟩

theorem parsed {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (read : parser.parse t cap profile = .ok d) : ∃ F, Safe F d.tree := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨_,_,_,_,_,_,seen,_,tree⟩ := actual le read
    rw [← tree]
    exact (reached seen).imp fun _ ok => ok.tree
  obtain ⟨l,_,get,lex,_,_⟩ := Lex.tokenize t cap
  simp [Lex.Document,le] at lex
  obtain ⟨empty,_,_⟩ := lex
  simp [parser.parse,get,raw.Tree.new,alloc.vec.Vec.is_empty,empty] at read
  subst d
  refine ⟨fun _ => False,?_⟩
  constructor <;> simp

end Aside

open Aeneas.Std katlang_kernel

/-- The parser never puts the fallback of a dot into an open row. -/
theorem open_names : OpenNames := by
  intro t cap profile d read
  obtain ⟨F,safe⟩ := Aside.parsed read
  constructor
  · intro e mem m k x f form
    obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
    obtain ⟨v,stored,shape⟩ := safe.apart _ (safe.dot hit form).2
    refine ⟨v,stored,shape.imp id ?_⟩
    exact fun ⟨j,side,w,s,wrap,_,below,plain⟩ => ⟨j,side,w,s,wrap,below,plain⟩
  intro e mem m k x f form s _ v row c held beside
  obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
  have aside := (safe.dot hit form).2
  have value := safe.rows v (List.mem_of_getElem? row) c held
  rcases beside with rfl | ⟨w,flags,stored,wrap⟩
  · exact value.2 aside
  obtain ⟨_,same,shape⟩ := safe.apart _ aside
  cases Option.some.inj (stored.symm.trans same)
  rcases shape with ⟨_,other⟩ | ⟨_,_,_,_,other,low,_⟩ <;> cases wrap.symm.trans other
  exact value.2 low

end RustM4.Configured.SourceScheduledResolution
