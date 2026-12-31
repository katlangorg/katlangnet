import Proofs.M4.FamilyTables

/-! Finishing an assignment first turns surplus collectors among its targets
into fixed targets and enters the names in a symbol table. It then allocates
the holder's body and declares the assignment in the enclosing scope. A count
warning afterwards changes only the input. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel parser ParserRoom

namespace SourceAssignmentFrame

open Access.Root declarations

variable {a b : raw.Tree} {p q : Parser}

private def Patched (a b : raw.Tree) : Prop := ∃ v, b = {a with patterns := v}

private theorem Patched.refl (a) : Patched a a := ⟨a.patterns,rfl⟩

private theorem Patched.trans {c} (ab : Patched a b) (bc : Patched b c) : Patched a c := by
  obtain ⟨_,rfl⟩ := ab
  obtain ⟨v,rfl⟩ := bc
  exact ⟨v,rfl⟩

private theorem rebind {i j x} (call : raw.Tree.rebind a i j x = .ok b) : Patched a b := by
  rw [raw.Tree.rebind] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  cases Result.ok_injective call
  exact ⟨_,rfl⟩

private theorem repair (id n) : ∀ t first excess i,
    Returns (fun out => Patched t out.1)
      (assignments.Parser.recover_targets_loop t id n first excess i) := by
  apply assignments.Parser.recover_targets_loop.fixpoint_induct id n
    (motive := fun loop => ∀ t first excess i,
      Returns (fun out => Patched t out.1) (loop t first excess i))
  · frame_admissible
  intro loop ih t first excess i out run
  dsimp only at run
  split at run
  case isFalse => cases Result.ok_injective run;exact .refl _
  obtain ⟨item,_,run⟩ := returned run
  obtain ⟨⟨u,pos,more⟩,adjust,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  refine Patched.trans ?_ (ih u pos more j out run)
  cases k : item.binder <;> rw [k] at adjust
  case Collect =>
    cases first
    · obtain ⟨_,_,adjust⟩ := returned adjust
      cases Result.ok_injective adjust;exact .refl _
    obtain ⟨_,write,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    exact rebind write
  all_goals cases Result.ok_injective adjust;exact .refl _

/-- The input can gain a report about a second collector. -/
private theorem recovered {id bit}
    (call : assignments.Parser.recover_targets p id = .ok (bit,q)) :
    ∃ r v, q = {p with input := r,tree := {p.tree with patterns := v}} := by
  rw [assignments.Parser.recover_targets] at call
  obtain ⟨n,_,call⟩ := returned call
  obtain ⟨⟨t,first,excess⟩,loop,call⟩ := returned call
  obtain ⟨⟨r,_⟩,_,call⟩ := returned call
  cases Result.ok_injective call
  have patched : Patched p.tree t := repair id n _ _ _ _ _ loop
  obtain ⟨v,rfl⟩ := patched
  exact ⟨r,v,rfl⟩

private theorem naming (text table id) : ∀ (p : Parser) names distinct i,
    Returns (fun out => ∃ r d bit, out = (r,p.tree,p.numbers,d,p.stack,p.result,bit) ∧
        Registry.Transfer p.declarations.tables.val d.tables.val)
      (assignments.Parser.add_targets_loop p text table id names distinct i) := by
  apply assignments.Parser.add_targets_loop.fixpoint_induct text table id
    (motive := fun loop => ∀ (p : Parser) names distinct i,
      Returns (fun out => ∃ r d bit, out = (r,p.tree,p.numbers,d,p.stack,p.result,bit) ∧
        Registry.Transfer p.declarations.tables.val d.tables.val) (loop p names distinct i))
  · frame_admissible
  intro loop ih p names distinct i out run
  dsimp only at run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case isFalse => cases Result.ok_injective run;exact ⟨_,_,_,rfl,.refl _⟩
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨⟨_,_⟩,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,intern,run⟩ := returned run
  obtain ⟨⟨x,_⟩,lookup,run⟩ := returned run
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨r,d,bit,eq,later⟩ := ih _ _ _ _ out run
  have here := (Registry.symbol intern).trans
    (Registry.mark (y := {x with property := true}) lookup rfl)
  exact ⟨r,d,bit,eq,here.trans later⟩

/-- The input can gain reports about duplicate names. -/
private theorem named {text table id bit}
    (call : assignments.Parser.add_targets p text table id = .ok (bit,q)) :
    ∃ r d, q = {p with input := r,declarations := d} ∧
      Registry.Transfer p.declarations.tables.val d.tables.val := by
  rw [assignments.Parser.add_targets] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,run,call⟩ := returned call
  obtain ⟨r,d,_,rfl,up⟩ := naming text table id _ _ _ _ _ run
  cases Result.ok_injective call
  exact ⟨r,d,rfl,up⟩

private theorem allocated {rows braced i} (call : raw.Tree.body a rows braced = .ok (i,b)) :
    b.patterns = a.patterns := by
  rw [raw.Tree.body] at call
  obtain ⟨⟨_,_⟩,make,call⟩ := returned call
  rw [raw.Tree.bundle] at make
  obtain ⟨_,_,make⟩ := returned make
  cases Result.ok_injective make
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

private theorem declared {i d} (call : raw.Tree.declare a i d = .ok b) :
    b.patterns = a.patterns := by
  rw [raw.Tree.declare] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

end SourceAssignmentFrame

open SourceAssignmentFrame in
/-- Finishing an assignment keeps the parser stack, the result register and
the family order of every symbol table. On the original tree with the
repaired pattern table, one body allocation and one declaration give the
final tree. -/
theorem source_assignment_frame {p q : Parser} {text : Slice U16}
    {a : declarations.assignments.Assignment}
    (call : declarations.assignments.Parser.finish_assignment p text a = .ok q) :
    q.stack = p.stack ∧ q.result = p.result ∧
      Registry.Transfer p.declarations.tables.val q.declarations.tables.val ∧
      ∃ (i : raw.Body) (t : raw.Tree) (serial written : Usize),
        raw.Tree.body {p.tree with patterns := q.tree.patterns} a.rows false = .ok (i,t) ∧
        raw.Tree.declare t a.scope.body (.Assignment serial written a.targets i) = .ok q.tree := by
  rw [declarations.assignments.Parser.finish_assignment] at call
  obtain ⟨⟨collects,m⟩,first,call⟩ := returned call
  obtain ⟨clean,_,call⟩ := returned call
  obtain ⟨⟨distinct,w⟩,second,call⟩ := returned call
  obtain ⟨next,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨i,t⟩,make,call⟩ := returned call
  obtain ⟨u,add,call⟩ := returned call
  -- Only a warning can still follow the declaration.
  have last : ∃ r, q = {w with
      input := r,tree := u,declarations := {w.declarations with assignments := next}} := by
    cases clean
    · cases Result.ok_injective call;exact ⟨_,rfl⟩
    cases distinct
    · cases Result.ok_injective call;exact ⟨_,rfl⟩
    obtain ⟨count,_,call⟩ := returned call
    cases count
    · cases Result.ok_injective call;exact ⟨_,rfl⟩
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    case' isFalse =>
      cases collects
      case true => cases Result.ok_injective call;exact ⟨_,rfl⟩
      simp only [Bool.false_eq_true,↓reduceIte] at call
      split at call
      case isFalse => cases Result.ok_injective call;exact ⟨_,rfl⟩
    all_goals
      obtain ⟨_,_,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact ⟨_,rfl⟩
  obtain ⟨_,rfl⟩ := last
  obtain ⟨_,v,rfl⟩ := recovered first
  obtain ⟨_,_,rfl,up⟩ := named second
  have table : u.patterns = v := (declared add).trans (allocated make)
  refine ⟨rfl,rfl,up,i,t,_,_,?_,add⟩
  change raw.Tree.body {p.tree with patterns := u.patterns} a.rows false = _
  rw [table]
  exact make

end RustM4.SourceAdmission
