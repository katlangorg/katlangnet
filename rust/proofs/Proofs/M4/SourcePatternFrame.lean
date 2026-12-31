import Proofs.M4.AssignmentWalk
import Proofs.M4.PlacementCalls

/-! One pattern callback works above the jobs that are already pending.
In the tree it writes only the pattern table, and it adds only pattern
tasks and the exit that closes its own depth. A refused entry and every
recovery obey the same frame. Taking a job off the stack is left to the
scheduler. -/

namespace RustM4.SourceAdmission

open Aeneas.Std katlang_kernel RustM3 parser

namespace SourcePatternFrame

open Access.Root

/-- The newest job comes first. Jobs below the added ones keep their
exact order, and the declaration tables are the same vector. -/
structure Frame (p q : Parser) : Prop where
  tree : q.tree = {p.tree with patterns := q.tree.patterns}
  tables : q.declarations.tables = p.declarations.tables
  stack : ∀ ys, Machine.Pending p.stack ys → ∃ more, Machine.Pending q.stack (more ++ ys) ∧
    ∀ x ∈ more, x = .Exit ∨ ∃ f, x = .Pattern f

variable {p q r : Parser} {α β : Type}

private theorem Frame.same (tree : q.tree = {p.tree with patterns := q.tree.patterns})
    (tables : q.declarations.tables = p.declarations.tables) (stack : q.stack = p.stack) :
    Frame p q :=
  ⟨tree,tables,fun _ prior => ⟨[],by rw [stack];exact prior,by simp⟩⟩

private theorem Frame.trans (a : Frame p q) (b : Frame q r) : Frame p r := by
  refine ⟨b.tree.trans ?_,b.tables.trans a.tables,fun ys prior => ?_⟩
  · exact congrArg (fun t : raw.Tree => {t with patterns := r.tree.patterns}) a.tree
  obtain ⟨xs,middle,old⟩ := a.stack ys prior
  obtain ⟨zs,last,new⟩ := b.stack _ middle
  exact ⟨zs ++ xs,by rwa [List.append_assoc],
    fun x mem => (List.mem_append.mp mem).elim (new x) (old x)⟩

private theorem Frame.push {x : Action} {s : Stack} (input : reader.Reader)
    (own : x = .Exit ∨ ∃ f, x = .Pattern f) (call : Stack.push p.stack x = .ok s) :
    Frame p {p with input := input,stack := s} :=
  ⟨rfl,rfl,fun _ prior => ⟨[x],ParserRoom.Targets.pushed prior call,by simpa using own⟩⟩

/-- An intermediate result can hold the parser next to other data. -/
class Holds (α : Type) where
  state : α → Parser

instance : Holds Parser := ⟨fun q => q⟩
instance : Holds (α × Parser) := ⟨fun u => u.2⟩
instance : Holds (Parser × α) := ⟨fun u => u.1⟩

abbrev Stays (p : Parser) {α : Type} [Holds α] (m : Result α) :=
  Returns (fun u => Frame p (Holds.state u)) m

private theorem enter [Holds α] {m : Result α} (here : Frame p q) (rest : Stays q m) :
    Stays p m :=
  fun u run => here.trans (rest u run)

private theorem follow [Holds α] [Holds β] {m : Result α} {k : α → Result β}
    (first : Stays p m) (tail : ∀ u, Stays (Holds.state u) (k u)) :
    Stays p (Aeneas.Std.bind m k) := by
  intro v run
  obtain ⟨u,call,run⟩ := returned run
  exact (first u call).trans (tail u v run)

private theorem ignore [Holds β] {m : Result α} {k : α → Result β}
    (tail : ∀ u, Stays p (k u)) : Stays p (Aeneas.Std.bind m k) := by
  intro v run
  obtain ⟨u,_,run⟩ := returned run
  exact tail u v run

private theorem finish [Holds α] (u : α) (here : Frame p (Holds.state u)) : Stays p (.ok u) := by
  intro v run
  cases Result.ok_injective run
  exact here

private theorem refused [Holds α] (e) : Stays p (Result.fail e : Result α) := by
  intro v run
  simp at run

private theorem written [Holds β] {m : Result raw.Tree} {k : raw.Tree → Result β}
    (kept : Returns (fun t => t = {p.tree with patterns := t.patterns}) m)
    (tail : ∀ v, Stays p (k {p.tree with patterns := v})) : Stays p (Aeneas.Std.bind m k) := by
  intro u run
  obtain ⟨t,call,run⟩ := returned run
  rw [kept t call] at run
  exact tail _ u run

private theorem appended (a : raw.Tree) (i x) :
    Returns (fun t => t = {a with patterns := t.patterns}) (raw.Tree.push_pattern a i x) := by
  intro t call
  rw [raw.Tree.push_pattern] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  rfl

private theorem rebound (a : raw.Tree) (i j x) :
    Returns (fun t => t = {a with patterns := t.patterns}) (raw.Tree.rebind a i j x) := by
  intro t call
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
  rfl

private theorem nested [Holds β] {k : raw.Patterns × raw.Tree → Result β}
    (tail : ∀ i v, Stays p (k (i,{p.tree with patterns := v}))) :
    Stays p (Aeneas.Std.bind (raw.Tree.parameters p.tree) k) := by
  intro u run
  obtain ⟨⟨_,_⟩,call,run⟩ := returned run
  rw [raw.Tree.parameters] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact tail _ _ u run

local macro "frame_step" : tactic => `(tactic|
  first
  | exact Frame.same rfl rfl rfl
  | simp only [Access.Placement.Pass.uncurryPair]
  | (apply finish; exact Frame.same rfl rfl rfl)
  | apply refused
  | (apply written; (first | apply appended | apply rebound); intro)
  | (apply nested; intro; intro)
  | (apply follow; rotate_left; port_arg)
  | (apply ignore; port_arg)
  | split)

private theorem schedule (here : Frame p q) (task) :
    Stays p (patterns.Parser.schedule_pattern q task) := by
  apply enter here
  intro u run
  rw [patterns.Parser.schedule_pattern] at run
  obtain ⟨s,push,run⟩ := returned run
  cases Result.ok_injective run
  exact .push q.input (.inr ⟨task,rfl⟩) push

private theorem hole (here : Frame p q) (i) : Stays p (patterns.Parser.hole q i) := by
  apply enter here
  unfold patterns.Parser.hole
  repeat' frame_step

private theorem named (here : Frame p q) (text i span mode) :
    Stays p (patterns.Parser.binding q text i span mode) := by
  apply enter here
  unfold patterns.Parser.binding
  repeat' frame_step

private theorem consume (here : Frame p q) (kind) :
    Stays p (patterns.Parser.consume_postfix q kind) := by
  apply enter here
  unfold patterns.Parser.consume_postfix
  repeat' frame_step

local macro "leaf_step" : tactic => `(tactic|
  first
  | with_reducible apply schedule
  | with_reducible apply hole
  | with_reducible apply named
  | with_reducible apply consume
  | frame_step)

private theorem item (here : Frame p q) (i) : Stays p (patterns.Parser.pattern_item q i) := by
  apply enter here
  unfold patterns.Parser.pattern_item
  repeat' leaf_step

private theorem missing (p : Parser) (i) : Stays p (patterns.Parser.missing_pattern p i) := by
  unfold patterns.Parser.missing_pattern
  repeat' leaf_step

private theorem negative (p : Parser) (i) : Stays p (patterns.Parser.negative_pattern p i) := by
  unfold patterns.Parser.negative_pattern
  repeat' leaf_step

private theorem identifier (p : Parser) (text i) :
    Stays p (patterns.Parser.identifier_pattern p text i) := by
  unfold patterns.Parser.identifier_pattern
  repeat' leaf_step

private theorem graced (p : Parser) (text i) :
    Stays p (patterns.Parser.graced_pattern p text i) := by
  unfold patterns.Parser.graced_pattern
  repeat' leaf_step

private theorem collecting (p : Parser) (text i) :
    Stays p (patterns.Parser.collecting p text i) := by
  unfold patterns.Parser.collecting
  repeat' leaf_step

private theorem atom (p : Parser) (text i) : Stays p (patterns.Parser.atom p text i) := by
  unfold patterns.Parser.atom
  repeat' first
    | with_reducible apply missing | with_reducible apply identifier
    | with_reducible apply negative | with_reducible apply collecting
    | with_reducible apply graced | with_reducible apply item | leaf_step

private theorem close (p : Parser) (i j start errors) :
    Stays p (patterns.Parser.pattern_close p i j start errors) := by
  unfold patterns.Parser.pattern_close
  repeat' frame_step

private theorem callback (p : Parser) (text task) :
    Stays p (patterns.Parser.parse_pattern p text task) := by
  rw [patterns.Parser.parse_pattern.eq_def]
  cases task with
  | Atom i =>
    intro q run
    obtain ⟨⟨entered,input⟩,_,run⟩ := returned run
    cases entered
    · cases Result.ok_injective run
      exact .same rfl rfl rfl
    obtain ⟨s,push,run⟩ := returned run
    exact (Frame.push input (.inl rfl) push).trans (atom _ text i q run)
  | More => repeat' first | with_reducible apply item | frame_step
  | Meta => repeat' frame_step
  | Close i j start errors => exact close p i j start errors

end SourcePatternFrame

theorem source_pattern_frame :
    ∀ (m : Parser) (t task u) ys, Machine.Pending m.stack ys →
      patterns.Parser.parse_pattern m t task = .ok u →
      u.tree = {m.tree with patterns := u.tree.patterns} ∧
        u.declarations.tables = m.declarations.tables ∧
        ∃ more, Machine.Pending u.stack (more ++ ys) ∧
          ∀ x ∈ more, x = .Exit ∨ ∃ f, x = .Pattern f := by
  intro m t task u ys prior run
  have frame := SourcePatternFrame.callback m t task u run
  exact ⟨frame.tree,frame.tables,frame.stack ys prior⟩

end RustM4.SourceAdmission
