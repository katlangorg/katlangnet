import Proofs.M4.SourceScheduledResolutionAsideCalls
import Proofs.M4.AssignmentPermit
import Proofs.M4.AssignmentRepair

/-! Declarations and patterns neither read a value nor set an address
aside. They keep the register and the suspended operands. -/

namespace RustM4.Configured.SourceScheduledResolution.Aside.Pass

open RustM4 RustM4.ParserRoom Aeneas.Std katlang_kernel RustM3 parser RustM2 Access.Root
open Targets.Pass (View)
open declarations

variable {F : Nat → Prop}
class Register (α : Type) where
  value : Option raw.Node → α → Option raw.Node

instance : Register Parser := ⟨fun _ p => p.result⟩
instance {α : Type} : Register (Parser × α) := ⟨fun _ p => p.1.result⟩
instance : Register raw.Tree := ⟨fun z _ => z⟩
instance {α : Type} : Register (raw.Tree × α) := ⟨fun z _ => z⟩
instance (priority := low) {α β : Type} [Register β] : Register (α × β) :=
  ⟨fun z p => Register.value z p.2⟩

variable {a b k : raw.Tree} {s u v : parser.Stack} {α β : Type} {z y w : Option raw.Node}

def Moves (F : Nat → Prop) (a : raw.Tree) (s : parser.Stack) (z : Option raw.Node)
    (b : raw.Tree) (u : parser.Stack) (y : Option raw.Node) :=
  State F a s z → State F b u y

theorem Moves.refl (a s z) : Moves F a s z a s z := id

theorem Moves.trans (ab : Moves F a s z b u y) (bc : Moves F b u y k v w) : Moves F a s z k v w :=
  bc ∘ ab

theorem keep (ab : Change F a b) (s z) : Moves F a s z b s z := fun ok => ok.move ab

abbrev Stays (F : Nat → Prop) (a : raw.Tree) (s : parser.Stack) (z : Option raw.Node)
    {α : Type} [View α] [Register α] (m : Result α) :=
  Returns (fun p => Moves F a s z (View.tree a p) (View.stack s p) (Register.value z p)) m

theorem sequence [View α] [Register α] [View β] [Register β] {m : Result α} {k : α → Result β}
    (first : Stays F a s z m) (tail : ∀ u, Stays F (View.tree a u) (View.stack s u) (Register.value z u) (k u))
    (endTree : ∀ (u : α) v, View.tree (View.tree a u) v = View.tree a (v : β))
    (endStack : ∀ (u : α) v, View.stack (View.stack s u) v = View.stack s (v : β))
    (endValue : ∀ (u : α) v, Register.value (Register.value z u) v = Register.value z (v : β)) :
    Stays F a s z (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,call,step⟩ := returned get
  have next := tail u v step
  dsimp only at next
  rw [endTree,endStack,endValue] at next
  exact (first u call).trans next

theorem discard [View β] [Register β] {m : Result α} {k : α → Result β}
    (tail : ∀ u, Stays F a s z (k u)) : Stays F a s z (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,_,step⟩ := returned get
  exact tail u v step

theorem finish [View α] [Register α] (p : α) (h : Moves F a s z (View.tree a p) (View.stack s p) (Register.value z p)) :
    Stays F a s z (.ok p) := by
  intro y get
  cases Result.ok_injective get
  exact h

theorem impossible [View α] [Register α] (e) : Stays F a s z ((Result.fail e : Result α)) := by
  intro y get
  simp at get

theorem onTree {m : Result raw.Tree} (h : ∀ {b}, m = .ok b → Change F a b) :
    Stays F a s z m := fun _ get => keep (h get) _ _

theorem newSlot {m : Result (α × raw.Tree)} (h : ∀ {i b}, m = .ok (i,b) → Change F a b) :
    Stays F a s z m := fun ⟨_,_⟩ get => keep (h get) _ _

theorem list (p : Parser) (out lines) :
    Stays F p.tree p.stack p.result (Parser.expression p (.List out lines)) :=
  fun _ get ok => expr ok (by trivial) get

theorem plan (p : Parser) (x) : Stays F p.tree p.stack p.result (Parser.body p x) :=
  fun _ get ok => body ok _ get

scoped macro "frame_step" : tactic => `(tactic|
  first
  | (apply Pass.finish; exact Moves.refl _ _ _)
  | apply Pass.impossible
  | apply Pass.list
  | apply Pass.plan
  | (apply Pass.newSlot; intro; intro; intro hit
     first | exact bundle hit | exact allocate hit)
  | (apply Pass.sequence <;> [skip; port_arg; (intros; rfl); (intros; rfl); (intros; rfl)])
  | (apply Pass.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

theorem scope (p : Parser) (i : raw.Body) (place) :
    Stays F p.tree p.stack p.result (declarations.Parser.scope p i place) := by
  unfold declarations.Parser.scope
  repeat' frame_step

theorem begin_block (p : Parser) (i : raw.Body) :
    Stays F p.tree p.stack p.result (declarations.Parser.start_block p i) := scope _ _ _

theorem begin_group (p : Parser) (i : raw.Body) :
    Stays F p.tree p.stack p.result (declarations.Parser.start_parentheses p i) := scope _ _ _

theorem pattern_vector {a s z} : Stays F a s z (raw.Tree.parameters a) := by
  rintro ⟨_,_⟩ call
  rw [raw.Tree.parameters] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  apply keep
  apply Change.same <;> rfl

theorem push_pattern {a s z i x} : Stays F a s z (raw.Tree.push_pattern a i x) := by
  intro b call
  rw [raw.Tree.push_pattern] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  apply keep
  apply Change.same <;> rfl

theorem rebind {a b i j x} (call : raw.Tree.rebind a i j x = .ok b) : Change F a b := by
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
  apply Change.same <;> rfl

theorem rebind_pattern {a s z i j x} : Stays F a s z (raw.Tree.rebind a i j x) :=
  onTree fun get => rebind get

theorem pattern (p : Parser) (task) :
    Stays F p.tree p.stack p.result (patterns.Parser.schedule_pattern p task) := by
  intro q get
  rw [patterns.Parser.schedule_pattern] at get
  obtain ⟨_,push,get⟩ := returned get
  cases Result.ok_injective get
  exact fun ok => ok.push push trivial

scoped macro "bind_frame" : tactic => `(tactic|
  first | apply pattern_vector | apply push_pattern | apply rebind_pattern | apply Pass.pattern | frame_step)

theorem consume (p : Parser) (kind) :
    Stays F p.tree p.stack p.result (patterns.Parser.consume_postfix p kind) := by
  unfold patterns.Parser.consume_postfix
  repeat' bind_frame

theorem bind_name (p : Parser) (text i span mode) :
    Stays F p.tree p.stack p.result (patterns.Parser.binding p text i span mode) := by
  unfold patterns.Parser.binding
  repeat' bind_frame

theorem hole (p : Parser) (i) : Stays F p.tree p.stack p.result (patterns.Parser.hole p i) := by
  unfold patterns.Parser.hole
  repeat' bind_frame

theorem pattern_item (p : Parser) (i) :
    Stays F p.tree p.stack p.result (patterns.Parser.pattern_item p i) := by
  unfold patterns.Parser.pattern_item
  repeat' bind_frame

theorem missing (p : Parser) (i) : Stays F p.tree p.stack p.result (patterns.Parser.missing_pattern p i) := by
  unfold patterns.Parser.missing_pattern
  repeat' first | apply hole | bind_frame

theorem negative (p : Parser) (i) :
    Stays F p.tree p.stack p.result (patterns.Parser.negative_pattern p i) := by
  unfold patterns.Parser.negative_pattern
  repeat' first | apply hole | bind_frame

theorem identifier_binder (p : Parser) (text i) :
    Stays F p.tree p.stack p.result (patterns.Parser.identifier_pattern p text i) := by
  unfold patterns.Parser.identifier_pattern
  repeat' first | apply bind_name | apply consume | bind_frame

theorem graced (p : Parser) (text i) :
    Stays F p.tree p.stack p.result (patterns.Parser.graced_pattern p text i) := by
  unfold patterns.Parser.graced_pattern
  repeat' first | apply bind_name | apply consume | apply hole | bind_frame

theorem collecting (p : Parser) (text i) :
    Stays F p.tree p.stack p.result (patterns.Parser.collecting p text i) := by
  unfold patterns.Parser.collecting
  repeat' first | apply bind_name | apply consume | apply hole | bind_frame

theorem close_pattern (p : Parser) (i j start errors) :
    Stays F p.tree p.stack p.result (patterns.Parser.pattern_close p i j start errors) := by
  unfold patterns.Parser.pattern_close
  repeat' bind_frame

set_option maxHeartbeats 960000 in
theorem atom (p : Parser) (text i) : Stays F p.tree p.stack p.result (patterns.Parser.atom p text i) := by
  unfold patterns.Parser.atom
  repeat' first | apply missing | apply identifier_binder | apply negative | apply collecting
                | apply graced | apply pattern_item | bind_frame

theorem patterns (p : Parser) (text task) :
    Stays F p.tree p.stack p.result (patterns.Parser.parse_pattern p text task) := by
  rw [patterns.Parser.parse_pattern.eq_def]
  cases task with
  | Atom i =>
    intro q run
    obtain ⟨⟨beginning,r⟩,_,run⟩ := returned run
    cases beginning
    · cases Result.ok_injective run;exact Moves.refl _ _ _
    obtain ⟨s,push,run⟩ := returned run
    intro ok
    exact atom {p with input := r,stack := s} text i _ run (ok.push push trivial)
  | More => repeat' first | apply pattern_item | bind_frame
  | Meta => repeat' bind_frame
  | Close => apply close_pattern

theorem find_family (p : Parser) (start) :
    Stays F p.tree p.stack p.result (groups.Parser.find_family p start) := by
  intro q run
  rw [groups.Parser.find_family] at run
  obtain ⟨⟨entry,_⟩,_,run⟩ := returned run
  simp only [Aeneas.Std.uncurry] at run
  cases h : entry.group <;> rw [h] at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    apply keep
    exact Change.same rfl rfl rfl
  cases Result.ok_injective run
  exact Moves.refl _ _ _

private theorem result_signature {p q : Parser} {text root pos facts}
    (run : signatures.Parser.signature p text root pos = .ok (facts,q)) : q.result = p.result := by
  rw [signatures.Parser.signature] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · split at run
    · obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨_,_,_,_,_,_⟩,_,run⟩ := returned run
      cases Result.ok_injective run
      rfl
    cases Result.ok_injective run
    rfl
  cases Result.ok_injective run
  rfl

theorem output_marker (p : Parser) (pos clause) :
    Stays F p.tree p.stack p.result (declarations.Parser.output_marker p pos clause) := by
  unfold declarations.Parser.output_marker
  repeat' frame_step

theorem signature (p : Parser) (text root pos) :
    Stays F p.tree p.stack p.result (signatures.Parser.signature p text root pos) := by
  rintro ⟨_,q⟩ call
  have stable : Targets.Repair.Stable (Change F p.tree) := fun h step => h.trans (rebind step)
  obtain ⟨kept,same⟩ := Targets.Repair.signature stable (Change.refl _) call
  change Moves F p.tree p.stack p.result q.tree q.stack q.result
  rw [same,result_signature call]
  exact keep kept _ _

set_option maxHeartbeats 960000 in
theorem finish_head (p : Parser) (text start) :
    Stays F p.tree p.stack p.result (groups.Parser.finish_head p text start) := by
  unfold groups.Parser.finish_head
  repeat' first | apply signature | apply output_marker | apply find_family | frame_step

theorem begin_head (p : Parser) (table pos first close pub) :
    Stays F p.tree p.stack p.result (groups.Parser.begin_head p table pos first close pub) := by
  unfold groups.Parser.begin_head
  repeat' first | apply pattern_item | bind_frame

theorem named (p : Parser) (text scope pub close) :
    Stays F p.tree p.stack p.result (declarations.Parser.named p text scope pub close) := by
  rw [declarations.Parser.named.eq_def]
  repeat' first | apply begin_head | apply output_marker | frame_step

theorem reserved_literal (p : Parser) (stop) :
    Stays F p.tree p.stack p.result (declarations.Parser.reserved_literal p stop) := by
  unfold declarations.Parser.reserved_literal
  repeat' frame_step

end RustM4.Configured.SourceScheduledResolution.Aside.Pass
