import Proofs.M4.AssignmentBody
import Proofs.M4.AssignmentExpressions

/-! Every returned parse has disjoint, binder-only assignment target
vectors. This includes a parser that stopped with pending callbacks. -/

namespace RustM4.ParserRoom.Targets

open Aeneas.Std katlang_kernel RustM3 parser

open Pass Lowering

theorem reached {w : Driver.SourceFile} {p : Parser} (path : Reached w p) : Protected p := by
  induction path with
  | start =>
    refine ⟨_,w.start.frames,?_⟩
    rw [w.start.allocated]
    constructor <;> simp [reserved,hold,uses,Machine.start,written,inScope,Machine.root,
      Machine.setup,Machine.rootTree,Machine.output,Machine.blank,Machine.extend,
      Machine.noneDeclared,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh]
  | @next m a s q _ _ pop step ih =>
    obtain ⟨xs,prior,ok⟩ := ih
    cases xs with
    | nil => rw [Machine.done prior] at pop;cases Result.ok_injective pop
    | cons x ys =>
      obtain ⟨_,get,next⟩ := Machine.pop prior
      cases Result.ok_injective (get.symm.trans pop)
      cases a with
      | Pattern task =>
        obtain ⟨rest,free⟩ := Guarded.pattern.mp ok
        exact Pass.patterns (text := w.text) (task := task) (p := {m with stack := s}) ⟨ys,next,rest,free⟩ step
      | Body bodyStep =>
        exact Pass.bodies (text := w.text) (step := bodyStep) (p := {m with stack := s}) ⟨ys,next,ok⟩ step
      | Expr e =>
        exact Flow.apply (p := q) (expressions {m with stack := s} e q step)
          next ((Guarded.idle (x := .Expr e) rfl rfl).mp ok)
      | Exit =>
        cases Result.ok_injective step
        exact ⟨ys,next,(Guarded.idle (x := .Exit) rfl rfl).mp ok⟩

variable {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}

theorem targets (read : parser.parse t cap profile = .ok d) :
    (written d.tree).Nodup ∧ ∀ i ∈ written d.tree, Names d.tree i := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨w,_,_,_,_,p,seen,_,tree⟩ := actual le read
    rw [←tree]
    obtain ⟨xs,_,ok⟩ := reached seen
    exact ⟨(List.nodup_append.mp ok.distinct).2.1,fun i mem =>
      ok.assigned i (List.mem_append_right _ mem)⟩
  obtain ⟨_,again,_,blank,_⟩ := source_limit t cap profile (by omega)
  rw [Result.ok_injective (again.symm.trans read)] at blank
  have spent := (empty_with_cost read blank).1
  unfold allocationCount at spent
  have scopes : d.tree.bodies.val = [] := List.length_eq_zero_iff.mp (by omega)
  simp [written,scopes]

theorem allocation (read : parser.parse t cap profile = .ok d) :
    allocationCount d ≤ TablesUsed d.tree + 13 * headCount d + 4 * declarations d.tree := by
  obtain ⟨one,ok⟩ := targets read
  exact allowance one fun i mem => (ok i mem).bound

theorem assignment_member (read : parser.parse t cap profile = .ok d)
    {r : lower.Region} {n i j} {p : raw.Patterns} {b : raw.Body} {s : raw.Scope}
    (seen : s ∈ d.tree.bodies.val) (mem : raw.Declaration.Assignment i j p b ∈ s.declarations.val) :
    ValidMember r t d.tree n (.Assignment i j p b) ↔ r.bodies.val + b.val < n := by
  constructor
  · intro valid
    cases valid with
    | assignment _ _ address => exact address
  intro address
  have writtenId : p.val ∈ written d.tree :=
    List.mem_flatMap.mpr ⟨s,seen,List.mem_flatMap.mpr ⟨_,mem,List.mem_singleton_self _⟩⟩
  obtain ⟨_,hit,all⟩ := ((targets read).2 _ writtenId).flat (entries read)
  exact .assignment hit all address

end RustM4.ParserRoom.Targets
