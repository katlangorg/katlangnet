import Proofs.M4.SourceParserFlow
import Proofs.M4.SourceBodyPaths
import Proofs.M4.BlockReached
import Proofs.M4.UseTail
import Proofs.M4.JournalDispatch
import Proofs.M4.SourcePatternFrame

/-! A parser action that does not return an expression leaves no
consumer for the old register. In particular a pattern handler may
push more pattern work and exits without changing the saved roots. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom SourceImage.Discovery
open SourceFormJobs SourceDeclaredJobs

variable {p q : Parser} {s : katlang_kernel.parser.Stack} {xs : List Action}

private theorem idle (typed : Blocks.Typed xs false) : needs xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases stop : x = .Exit
    · subst x
      exact ih typed
    have no := (typed.start stop).1
    have off : Blocks.consumes x = false := Bool.eq_false_iff.mpr (fun on => by cases no on)
    cases x <;> first | exact off | contradiction

theorem unused {w : Driver.SourceFile} {x : Action}
    (seen : ParserRoom.Reached w p) (live : p.input.stopped = false)
    (pop : katlang_kernel.parser.Stack.pop p.stack = .ok (some x,s))
    (pending : Machine.Pending s xs) (frame : x ≠ .Exit) (gives : Blocks.produces x = false) :
    needs xs = false := by
  obtain ⟨ys,ready,stack,_,good⟩ := Blocks.reached seen
  cases ys with
  | nil => rw [Machine.done stack] at pop;cases Result.ok_injective pop
  | cons y ys =>
    obtain ⟨t,take,tail⟩ := Machine.pop stack
    have eq := Result.ok_injective (take.symm.trans pop)
    have act := Option.some.inj (congrArg Prod.fst eq)
    have same : t = s := congrArg Prod.snd eq
    subst t
    cases Uses.one_stack tail pending
    cases act
    have typed := ((good live).1.start frame).2
    rw [gives] at typed
    exact idle typed

private theorem updates {a b : raw.Tree} (eq : b = {a with patterns := b.patterns}) :
    (∀ f, uses b f = uses a f) ∧ (∀ d, destinations b d = destinations a d) ∧
    (∀ xs, saved b xs = saved a xs) := by
  rw [eq]
  exact ⟨fun f => by cases f <;> rfl,fun d => by cases d <;> rfl,
    fun ys => saved_of_rows (fun _ => rfl) rfl ys⟩

theorem quiet {js : List Job} {a b : raw.Tree}
    (eq : b = {a with patterns := b.patterns}) (prior : Frontier a js) :
    Frontier b js ∧ (Covers a js → Covers b js) := by
  obtain ⟨forms,decls,_⟩ := updates eq
  have bodies := congrArg raw.Tree.bodies eq
  have nodes := congrArg raw.Tree.nodes eq
  have fields (u) : source_rows b u = source_rows a u := by rw [eq];rfl
  obtain ⟨rs,original,balanced,distinct⟩ := prior
  refine ⟨⟨rs,?_,balanced,distinct⟩,?_⟩
  · intro r mem
    cases original r mem with
    | row get =>
      rw [←forms]
      exact .row (by rw [nodes];exact get)
    | scope get =>
      rw [←fields,declared,←show destinations b = destinations a from funext decls]
      exact .scope (by rw [bodies];exact get)
  intro paths i u get nonempty
  obtain ⟨j,mem,path⟩ := paths i u (by rwa [←bodies]) nonempty
  refine ⟨j,mem,Contains.transport ?_ ?_ path⟩
  · intro k x hit
    exact ⟨x,by rw [nodes];exact hit,by rw [forms]⟩
  intro k x hit
  exact ⟨x,by rw [bodies];exact hit,by rw [fields],fun d m => ⟨m,by rw [decls]⟩⟩

def Patterns :=
  ∀ (m : Parser) (t task u) ys, Machine.Pending m.stack ys →
    patterns.Parser.parse_pattern m t task = .ok u →
    u.tree = {m.tree with patterns := u.tree.patterns} ∧
      ∃ more, Machine.Pending u.stack (more ++ ys) ∧
        ∀ x ∈ more, x = .Exit ∨ ∃ f, x = .Pattern f

private theorem unlisted {more : List Action}
    (steps : ∀ x ∈ more, x = .Exit ∨ ∃ f, x = .Pattern f) :
    Registry.levels (more ++ xs) = Registry.levels xs ∧
    (Routed xs → Routed (more ++ xs)) := by
  induction more with
  | nil => exact ⟨rfl,id⟩
  | cons x more ih =>
    obtain ⟨same,rest⟩ := ih (fun y mem => steps y (List.mem_cons_of_mem _ mem))
    rcases steps x List.mem_cons_self with rfl | ⟨_,rfl⟩
    · exact ⟨same,rest⟩
    exact ⟨same,fun h => ⟨(fun on => by cases on),rest h⟩⟩

private theorem silence {more : List Action}
    (prior : needs xs = false) (a : raw.Tree)
    (steps : ∀ x ∈ more, x = .Exit ∨ ∃ f, x = .Pattern f) :
    needs (more ++ xs) = false ∧ saved a (more ++ xs) = saved a xs := by
  induction more with
  | nil => exact ⟨prior,rfl⟩
  | cons x more ih =>
    obtain ⟨last,same⟩ := ih (fun y mem => steps y (List.mem_cons_of_mem _ mem))
    rcases steps x List.mem_cons_self with rfl | ⟨_,rfl⟩
    · exact ⟨last,same⟩
    exact ⟨rfl,same⟩

theorem patterns_of_frame (facts : Patterns) (f) : Preserves (.Pattern f) := by
  intro w p s xs q seen live pop stack roots step _
  obtain ⟨eq,more,pending,onlyFrames⟩ := facts {p with stack := s} w.text f q xs stack step
  change q.tree = {p.tree with patterns := q.tree.patterns} at eq
  have empty := unused seen live pop stack (by intro h;cases h) rfl
  obtain ⟨off,keep⟩ := silence empty q.tree onlyFrames
  refine ⟨_,pending,?_⟩
  obtain ⟨levels,route⟩ := unlisted (xs := xs) onlyFrames
  have same : q.declarations.tables = p.declarations.tables :=
    (source_pattern_frame {p with stack := s} w.text f q xs stack step).2.1
  have jobsEq : jobs q (more ++ xs) = parked p xs := by
    rw [jobs,off,ite_eq_right (by decide),parked,parked,keep,(updates eq).2.2,same,
      families,levels]
    rw [eq]
    rfl
  change Frontier p.tree (parked p xs) ∧
    (Journal.Clean _ → Covers p.tree (parked p xs) ∧ Routed (.Pattern f :: xs)) at roots
  obtain ⟨count,carry⟩ := quiet eq roots.1
  unfold Roots
  rw [jobsEq]
  refine ⟨count,fun clean => ?_⟩
  obtain ⟨cover,_,routed⟩ := roots.2 ((Journal.dispatch step).clean clean)
  exact ⟨carry cover,route routed⟩

theorem patterns : ∀ f, Preserves (.Pattern f) := by
  apply patterns_of_frame
  intro m t task u ys stack run
  obtain ⟨tree,_,rest⟩ := source_pattern_frame m t task u ys stack run
  exact ⟨tree,rest⟩

end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
