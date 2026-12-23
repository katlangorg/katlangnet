import Proofs.Driver.FamilyReports

/-! Both arity scans terminate after exactly the remaining branches. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v z : Reader}

variable {x : Pat}

variable {s : Source} {head : Syntax.Head} {idx : Usize} {cs : raw.Clauses} {f : Family}
  {m : Parser}

variable {k : Usize} {tail : List Syntax.Arm} {c : raw.Clause}

variable {locId : source.Span} {ref expected actual : Usize} {out : Bool}

set_option maxHeartbeats 1300000 in
theorem arityScan (get : m.tree.groups.val[idx.val]? = some cs)
    (h : Window w.s r m.tree cs f k tail)
    (start : At w r m.tree p v) (room : Space w p tail.length)
    (ref : Usize) (out : Bool) (locId : source.Span) (expected : Usize) :
    ∃ z, (∀ stack, Parser.check_arities_loop v m.tree m.numbers m.declarations stack m.result
        idx ref out locId expected k = .ok z) ∧
      At w r m.tree (logged p (differences locId ref.val expected.val out tail k.val)) z := by
  induction tail generalizing p v k with
  | nil =>
    have done : ¬k < alloc.vec.Vec.len cs.branches := by
      change ¬ k.val < cs.branches.val.length
      rw [h.size];simp
    refine ⟨v,?_,by simpa [differences,logged] using start⟩
    intro stack
    rw [Parser.check_arities_loop,Fragment.clausesAt get,bind_ok,ite_eq_right done]
  | cons a xs ih =>
    obtain ⟨c,x,at',_,row⟩ := h.head
    obtain ⟨actual,count,value⟩ := Field.arity (m := {m with input := v}) row out
    obtain ⟨one,oneRun,after,len⟩ := arityReport start (by unfold Space at *;simp at room;omega)
      row value locId ref expected k
    obtain ⟨z,run,ok⟩ := ih h.later after ((logMotion _ len).space room (by simp;omega))
    have more : k < alloc.vec.Vec.len cs.branches := h.more
    refine ⟨z,?_,?_⟩
    · intro stack
      have count' : Parser.branch_count {m with input := v,stack := stack} c out = .ok actual := by
        cases out <;> simpa [Parser.branch_count] using count
      rw [Parser.check_arities_loop,Fragment.clausesAt get,bind_ok,ite_eq_left more,
        readBranch get at',bind_ok,count',bind_ok]
      unfold arityError at oneRun
      rw [oneRun,bind_ok]
      simpa [lift,Layout.inc] using run stack
    rw [differenceCons,logMore,←h.next]
    exact ok

end

/-! Input arity reports always precede output arity reports. -/

section

variable {w : SourceFile} {r : Mask} {p : Point} {z : Reader}

variable {x : Pat}

variable {s : Source} {arms : List Syntax.Arm} {idx : Usize} {b : Syntax.Arm} {n : Nat}
  {cs : raw.Clauses} {f : Family} {m : Parser} {g : Group}

variable {k : Usize} {first c : raw.Clause}

variable {ref : Usize}

theorem mismatchesCount (g : Group) (out : Bool) : (mismatches g out).length ≤ g.arms.length := by
  unfold mismatches
  split
  · exact Nat.zero_le _
  exact (List.length_filterMap_le _ _).trans (by simp)

theorem checkDifferences (get : m.tree.groups.val[idx.val]? = some cs)
    (fields : Fields w.s r m.tree cs.branches.val f.facts.val g.arms)
    (baseline : Reference g.arms (some ref))
    (start : At w r m.tree p m.input) (room : Space w p g.arms.length)
    (out : Bool) :
    ∃ z, (∀ stack, Parser.check_arities {m with stack := stack} idx ref out =
        .ok {m with input := z,stack := stack}) ∧
      At w r m.tree (logged p (mismatches g out)) z := by
  obtain ⟨eq,lt⟩ := baseline
  have huge := (fields.length.1 ▸ cs.branches.property : g.arms.length ≤ Usize.max)
  have step := Layout.inc_val ref (lt.trans_le huge)
  obtain ⟨first,x,hit,_,prior⟩ := fields.nth (n := (0#usize).val) (b := g.first) rfl
  have base : g.arms[ref.val]? = some g.arms[ref.val] := List.getElem?_eq_getElem lt
  obtain ⟨c,k,at',_,row⟩ := fields.nth base
  obtain ⟨size,count,value⟩ := Field.arity (m := m) row out
  have suffix := window fields (Layout.inc ref) (by omega)
  obtain ⟨z,run,ok⟩ := arityScan get suffix start
    (by unfold Space at *;rw [List.length_drop];omega) ref out first.name size
  refine ⟨z,?_,?_⟩
  · intro stack
    have count' : Parser.branch_count {m with stack := stack} c out = .ok size := by
      cases out <;> simpa [Parser.branch_count] using count
    have st := run stack
    unfold Layout.inc at st
    simp [Parser.check_arities,readBranch get hit,readBranch get at',count',lift,st]
  have atBase : g.arms[baseAt g.arms]? = some g.arms[ref.val] := eq.symm ▸ base
  have same : mismatches g out =
      differences g.id (baseAt g.arms) (Grammar.arity out g.arms[ref.val]) out g.arms 0 := by
    unfold mismatches
    have law : g.baseline = ref.val := eq
    rw [eq]
    simp only [law,base];rfl
  rw [same,differencesSuffix atBase]
  rw [prior.name,step,value] at ok
  rw [eq]
  exact ok

end

/-! Both passes use the same intact reference head. -/

section

variable {w : SourceFile} {r : Mask} {p : Point} {v z : Reader}

variable {i : Nat}

variable {s : Source} {arms : List Syntax.Arm} {idx : Usize} {cs : raw.Clauses} {f : Family}
  {m q : Parser} {g : Group}

def compareBoth (m : Parser) (idx : raw.Group) (ref : Option Usize) : Result Parser :=
  match ref with
  | none => .ok m
  | some i => do
    let q ← Parser.check_arities m idx i false
    Parser.check_arities q idx i true

theorem arityEnd (get : m.tree.groups.val[idx.val]? = some cs)
    (fields : Fields w.s r m.tree cs.branches.val f.facts.val g.arms)
    (baseline : Reference g.arms f.reference)
    (start : At w r m.tree p m.input) (room : Space w p (2*g.arms.length)) :
    ∃ z, (∀ stack, compareBoth {m with stack := stack} idx f.reference =
        .ok {m with input := z,stack := stack}) ∧
      At w r m.tree (logged p (mismatches g false ++ mismatches g true)) z := by
  cases eq : f.reference with
  | none =>
    rw [eq] at baseline
    have empty : g.arms[g.baseline]? = none := baseline.noneHere
    exact ⟨m.input,fun _ => rfl,by simpa [mismatches,empty,logged] using start⟩
  | some i =>
    rw [eq] at baseline
    obtain ⟨v,inputRun,after⟩ := checkDifferences (f := f) get fields baseline start
      (by unfold Space at *;omega) false
    obtain ⟨z,outputRun,ok⟩ := checkDifferences (m := {m with input := v}) (f := f)
      get fields baseline after ((logMotion _ (mismatchesCount g false)).space room (by omega)) true
    exact ⟨z,by intro stack;simp [compareBoth,inputRun,outputRun],by rwa [logMore]⟩

end

/-! Both branches of the extracted family check use the same per-arm scan. -/

section

variable {t : raw.Tree} {a : Point} {v z : Reader}

variable {x : Pat} {i : Nat}

variable {idx : Usize} {f : Family} {y : Parser}

variable {k : Usize} {first c : raw.Clause}

variable {d : Declarations} {count : Usize}

abbrev FlagLoop := Reader → raw.Clause → Usize → Result Reader

def flagStep (loop : FlagLoop) (t : raw.Tree) (d : Declarations) (idx count : Usize)
    (v : Reader) (first : raw.Clause) (k : Usize) : Result Reader := do
  if k < count then
    let f ← Declarations.family d idx
    let x ← Family.impl.facts f k
    let c ← Tree.branch t idx k
    let (a,t) ← clauseNote v x.direct_collector (.DirectCollector first.name) c.extent first
    let (z,y) ← clauseNote a x.meta (.FamilyMeta t.name) c.extent t
    let i ← lift (Layout.inc k)
    loop z y i
  else Result.ok v

def ChecksFlags (loop : FlagLoop) (t : raw.Tree) (d : Declarations) (idx count : Usize) :=
  ∀ v first i, loop v first i = flagStep loop t d idx count v first i

def beforeFlags (t : raw.Tree) (d : Declarations) (idx count : Usize) : FlagLoop :=
  fun v => Parser.complete_group_loop0 v t d idx count

def afterFlags (t : raw.Tree) (d : Declarations) (idx count : Usize) : FlagLoop :=
  fun v => Parser.complete_group_loop1 v t d idx count

theorem singleFlagStep (t : raw.Tree) (d : Declarations) (idx count : Usize) :
    ChecksFlags (beforeFlags t d idx count) t d idx count := by
  intro v first i
  rw [beforeFlags,Parser.complete_group_loop0]
  rfl

theorem manyFlagStep (t : raw.Tree) (d : Declarations) (idx count : Usize) :
    ChecksFlags (afterFlags t d idx count) t d idx count := by
  intro v first i
  rw [afterFlags,Parser.complete_group_loop1]
  rfl

end

/-! For each arm the direct collector report precedes the meta report. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {x : Pat}

variable {s : Source} {head : Syntax.Head} {idx : Usize} {cs : raw.Clauses} {f : Family}

variable {k : Usize} {tail : List Syntax.Arm} {first c : raw.Clause}

variable {d : Declarations} {count : Usize} {loop : FlagLoop}

set_option maxHeartbeats 1400000 in
theorem checkFlags (get : t.groups.val[idx.val]? = some cs)
    (metaAt : d.families.val[idx.val]? = some f) (first : raw.Clause)
    (h : Window w.s r t cs f k tail) (eq : count.val = cs.branches.val.length)
    (rule : ChecksFlags loop t d idx count)
    (start : At w r t p v) (room : Space w p (2 * tail.length)) :
    let ms := tail.flatMap (inappropriate first.name)
    ∃ z, loop v first k = .ok z ∧ At w r t (logged p ms) z ∧ ms.length ≤ 2 * tail.length := by
  induction tail generalizing p v k with
  | nil =>
    have done : ¬k < count := by
      change ¬ k.val < count.val
      rw [eq,h.size];simp
    rw [rule,flagStep,ite_eq_right done]
    exact ⟨v,rfl,by simpa [logged] using start,le_rfl⟩
  | cons a xs ih =>
    obtain ⟨c,x,at',details,cell⟩ := h.head
    obtain ⟨key,right⟩ := cell.summary
    have more : k < count := by change k.val < count.val;rw [eq];exact h.more
    have enough : 2+2*xs.length ≤ 2*(a::xs).length := by simp;omega
    obtain ⟨one,oneRun,after,len⟩ := noteMaybe start (by unfold Space at *;omega)
      x.direct_collector (.DirectCollector first.name) c.extent first (by trivial) rfl
    obtain ⟨two,twoRun,next,len'⟩ := noteMaybe after ((logMotion _ len).space room (by omega))
      x.meta (.FamilyMeta first.name) c.extent first (by trivial) rfl
    have moved := (logMotion p len).trans (logMotion _ len')
    obtain ⟨z,run,ok,cost⟩ := ih h.later next (moved.space room enough)
    have law : inappropriate first.name a =
        (if x.direct_collector then [Grammar.report (.DirectCollector first.name) c.extent] else []) ++
        (if x.meta then [Grammar.report (.FamilyMeta first.name) c.extent] else []) := by
      rw [inappropriate,right.immediate,right.marked,cell.extent]
    refine ⟨z,?_,?_,?_⟩
    · simp [rule v first k,flagStep,more,readFamily metaAt,readFact details,readBranch get at',
        oneRun,twoRun,lift,run]
    · rw [List.flatMap_cons,law,logMore,logMore]
      exact ok
    rw [List.flatMap_cons,law,List.length_append,List.length_append]
    omega

end

end RustM3.Driver
