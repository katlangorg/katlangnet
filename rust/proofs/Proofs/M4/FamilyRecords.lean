import Proofs.M4.FamilyBody
import Proofs.M4.FamilyExpressions
import Proofs.M4.FamilyNested

/-! No final-stack or successful-parse hypothesis. Pending callbacks
keep their permissions on a stop. A declaration can refer only to a
completed group, and each group is declared at most once. -/

namespace RustM4.ParserRoom.Registry

open Aeneas.Std katlang_kernel RustM3 parser
open parser.declarations (Table Declarations ScopeState)

open Lowering

variable {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}

theorem reached {w : Driver.SourceFile} {p : Parser} (numbers : d.numbers = w.initial.numbers)
    (path : Reached w p) : At w.text p := by
  induction path with
  | start =>
    refine ⟨_,w.start.frames,?_,?_,?_⟩
    · rw [w.start.allocated]
      simp [SortedSlots,Indexed,Machine.root,Machine.setup,Machine.table,Machine.extend,
        alloc.vec.Vec.new,Arena.list,Machine.noneDeclared]
    · rw [w.start.allocated]
      simp [Scheduled,Next,levels,Machine.start,Machine.root,Machine.setup,Machine.frame,Machine.noneDeclared,
        Machine.extend,alloc.vec.Vec.new,Arena.list]
    rw [w.start.allocated]
    constructor <;> simp [active,levels,key,order,Machine.table,Machine.frame,published,filed,Machine.start,
      Machine.root,Machine.setup,Machine.rootTree,Machine.output,Machine.blank,Machine.extend,
      Machine.noneDeclared,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh]
  | @next m a s q previous _ pop step ih =>
    have before := State.pop ih pop
    let old := {m with stack := s}
    cases a with
    | Body x => exact Pass.bodies (p := old) before ((handlers w d).reached numbers previous).tape step
    | Pattern x => exact Pass.patterns old w.text x q step (before.rest rfl)
    | Expr e => exact Pass.expressions old e q step (before.rest rfl)
    | Exit => cases Result.ok_injective step;exact before.rest rfl

theorem records (read : parser.parse t cap profile = .ok d) :
    Contents t d.tree [] := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨w,rfl,_,_,numbers,_,seen,_,tree⟩ := actual le read
    rw [←tree]
    obtain ⟨_,_,_,_,ok⟩ := reached numbers seen
    exact ⟨(List.nodup_append.mp ok.distinct).2.1,by simp,ok.complete,ok.words⟩
  obtain ⟨_,again,_,blank,_⟩ := source_limit t cap profile (by omega)
  rw [Result.ok_injective (again.symm.trans read)] at blank
  have spent := (empty_with_cost read blank).1
  unfold allocationCount at spent
  have scopes : d.tree.bodies.val = [] := List.length_eq_zero_iff.mp (by omega)
  constructor <;> simp [published,scopes]

theorem written (read : parser.parse t cap profile = .ok d)
    {s : raw.Scope} (seen : s ∈ d.tree.bodies.val) {p : raw.Declaration}
    (mem : p ∈ s.declarations.val) : Shells.Written t d.tree p := by
  have ok := records read
  cases p with
  | Property => exact ok.words _ seen _ mem
  | Assignment => trivial
  | Clauses id =>
    have present : id.val ∈ published d.tree :=
      List.mem_flatMap.mpr ⟨s,seen,List.mem_flatMap.mpr ⟨_,mem,.head _⟩⟩
    obtain ⟨g,head,cs,hit,legible,arms,single⟩ := ok.complete _ present
    have first : head ∈ g.branches.val := by rw [arms]; exact .head _
    exact ⟨g,head,cs,hit,arms,(legible _ first).1,single,fun c m => (legible _ m).2⟩

theorem requirements {g : graph.Graph} (le : t.val.length ≤ 2097152)
    (read : parser.parse t cap profile = .ok d) (fresh : graph.Graph.empty = .ok g) :
    Budget 0#usize g t d ↔ 1 + allocationCount d ≤ Usize.max ∧
      (touched (baseOf 0#usize g) d.tree d.tree.bodies.val).Nodup := by
  rw [Shells.requirements le read fresh]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun _ m _ x => written read m x,h.2⟩⟩

end RustM4.ParserRoom.Registry
