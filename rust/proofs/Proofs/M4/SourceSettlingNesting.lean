import Proofs.M4.PatternClaimReached

/-! A nested parameter list is allocated after the list that holds it. The
parser allocates the inner list when it reads the opening delimiter, and the
pending closer keeps both addresses in this order until it stores the pattern.
No other step of the parser stores a nested list. -/

namespace RustM4.Configured.SourceSettling.Nesting

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom Access.Root
open Ownership (total)

/-- A nested list comes after the list `i` that holds the pattern. -/
def Kid (i : Nat) : raw.Pattern → Prop
  | .Sequence j _ | .List j _ => i < j.val
  | _ => True

/-- The lists that a pending pattern step names are allocated in order. -/
def Saved (n : Nat) : Action → Prop
  | .Pattern (.Atom i) | .Pattern (.More i) | .Pattern (.Meta i _ _) => i.val < n
  | .Pattern (.Close i j _ _) => i.val < j.val ∧ j.val < n
  | _ => True

/-- Each stored list comes before the lists that its patterns name. -/
def Valid (a : raw.Tree) : Prop :=
  ∀ (i : Nat) ps, a.patterns.val[i]? = some ps → ∀ x ∈ ps.val, Kid i x

def StackOk (n : Nat) (s : Stack) := ∃ xs, Machine.Pending s xs ∧ ∀ x ∈ xs, Saved n x

structure Fixed (a b : raw.Tree) : Prop where
  size : a.patterns.val.length ≤ b.patterns.val.length
  valid : Valid a → Valid b

structure Funded (a : raw.Tree) (s : Stack) (b : raw.Tree) (u : Stack) : Prop where
  tree : Fixed a b
  frames : StackOk a.patterns.val.length s → StackOk b.patterns.val.length u

section
variable {a b k : raw.Tree} {s u v : Stack} {x : Action} {m n : Nat}

theorem Saved.later (ok : Saved m x) (le : m ≤ n) : Saved n x := by
  cases x with
  | Pattern t =>
    cases t with
    | Close => exact ⟨ok.1,ok.2.trans_le le⟩
    | _ => exact Nat.lt_of_lt_of_le ok le
  | _ => exact trivial

theorem StackOk.later (ok : StackOk m s) (le : m ≤ n) : StackOk n s := by
  obtain ⟨xs,prior,all⟩ := ok
  exact ⟨_,prior,fun _ hit => (all _ hit).later le⟩

theorem StackOk.push (ok : StackOk m s) (call : Stack.push s x = .ok u)
    (ready : Saved m x) : StackOk m u := by
  obtain ⟨xs,prior,all⟩ := ok
  exact ⟨_,Targets.pushed prior call,List.forall_mem_cons.mpr ⟨ready,all⟩⟩

private theorem StackOk.pop (ok : StackOk m s) (call : Stack.pop s = .ok (some x,u)) :
    StackOk m u ∧ Saved m x := by
  obtain ⟨xs,prior,all⟩ := ok
  cases xs with
  | nil => rw [Machine.done prior] at call;cases Result.ok_injective call
  | cons y ys =>
    obtain ⟨_,get,next⟩ := Machine.pop prior
    cases Result.ok_injective (get.symm.trans call)
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp all
    exact ⟨⟨ys,next,rest⟩,first⟩

theorem Fixed.same (ps : b.patterns = a.patterns) : Fixed a b :=
  ⟨by rw [ps],fun old => by unfold Valid; rw [ps]; exact old⟩

theorem Fixed.refl (a) : Fixed a a := .same rfl

theorem Fixed.trans (one : Fixed a b) (two : Fixed b k) : Fixed a k :=
  ⟨one.size.trans two.size,two.valid ∘ one.valid⟩

private theorem Fixed.flow (h : Fixed a b) (s : Stack) : Funded a s b s :=
  ⟨h,fun ok => ok.later h.size⟩

theorem Funded.refl (a s) : Funded a s a s := ⟨.refl _,id⟩

theorem Funded.trans (one : Funded a s b u) (two : Funded b u k v) : Funded a s k v :=
  ⟨one.tree.trans two.tree,two.frames ∘ one.frames⟩

theorem Funded.push (call : Stack.push s x = .ok u)
    (ready : Saved a.patterns.val.length x) : Funded a s a u :=
  ⟨.refl _,fun ok => ok.push call ready⟩

private theorem access_cell {α : Type} (v : alloc.vec.Vec α) (i : Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice α) v.slice i =
      .ok (v.val[i.val]?,v.slice.set_opt i) := RustM3.update _ _

/-- A new list is empty, and it comes after all others. -/
private theorem allocated {i} (call : raw.Tree.parameters a = .ok (i,b)) :
    Fixed a b ∧ i.val = a.patterns.val.length ∧ i.val < b.patterns.val.length := by
  rw [raw.Tree.parameters] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  have all := Host.pushedAny push
  refine ⟨⟨by simp [all],fun old j ps read x hit => ?_⟩,rfl,by simp [all]⟩
  change v.val[j]? = some ps at read
  rw [all] at read
  by_cases low : j < a.patterns.val.length
  · rw [List.getElem?_append_left low] at read
    exact old j ps read x hit
  · rw [List.getElem?_append_right (by omega)] at read
    obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp read
    simp [alloc.vec.Vec.new] at hit

private theorem update {i : Usize} {u v : alloc.vec.Vec raw.Pattern}
    (hit : a.patterns.val[i.val]? = some u)
    (all : (∀ x ∈ u.val, Kid i.val x) → ∀ x ∈ v.val, Kid i.val x) :
    Fixed a {a with patterns := write a.patterns i v} := by
  refine ⟨by simp [write_val],fun old j ps read x mem => ?_⟩
  change (write a.patterns i v).val[j]? = some ps at read
  rw [write_val] at read
  by_cases eq : i.val = j
  · subst j
    have low := (List.getElem?_eq_some_iff.mp hit).choose
    rw [List.getElem?_set_self low] at read
    cases Option.some.inj read
    exact all (old _ _ hit) x mem
  · rw [List.getElem?_set_ne eq] at read
    exact old j ps read x mem

private theorem rebound {i j x} (call : raw.Tree.rebind a i j x = .ok b) : Fixed a b := by
  simp only [raw.Tree.rebind,lift,alloc.vec.Vec.deref_mut,access_cell,bind_ok,uncurry_apply_pair] at call
  cases hit : a.patterns.val[i.val]? with
  | none => simp [hit] at call
  | some u =>
    simp only [hit] at call
    cases found : u.val[j.val]? with
    | none => simp [found] at call
    | some old =>
      rw [found] at call
      cases Result.ok_injective call
      apply update (i := i) hit
      exact fun prior => slot_update (P := Kid i.val) (i := j) (x := raw.Pattern.Bind x) prior
          trivial

private theorem inserted {i x} (call : raw.Tree.push_pattern a i x = .ok b) (ok : Kid i.val x) :
    Fixed a b := by
  simp only
      [raw.Tree.push_pattern,lift,alloc.vec.Vec.deref_mut,access_cell,bind_ok,uncurry_apply_pair] at call
  cases hit : a.patterns.val[i.val]? with
  | none => simp [hit] at call
  | some u =>
    rw [hit] at call
    obtain ⟨v,push,call⟩ := returned call
    cases Result.ok_injective call
    apply update (i := i) (v := v) hit
    intro prior y mem
    rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
    rcases mem with seen|rfl
    · exact prior _ seen
    exact ok

end


section


variable {a b : raw.Tree}

theorem bundle {i} (call : raw.Tree.bundle a = .ok (i,b)) : Fixed a b := by
  rw [raw.Tree.bundle] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Fixed.same rfl

theorem body {out block i} (call : raw.Tree.body a out block = .ok (i,b)) : Fixed a b := by
  rw [raw.Tree.body] at call
  obtain ⟨⟨_,mid⟩,make,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact (bundle make).trans (.same rfl)

theorem put {i n} (call : raw.Tree.put a i n = .ok b) : Fixed a b := by
  rw [raw.Tree.put] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨opt,_⟩,_,call⟩ := returned call
  cases opt
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Fixed.same rfl

theorem chain {i} (call : raw.Tree.chain a = .ok (i,b)) : Fixed a b := by
  rw [raw.Tree.chain] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Fixed.same rfl

theorem link {i op n} (call : raw.Tree.link a i op n = .ok b) : Fixed a b := by
  rw [raw.Tree.link] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨opt,_⟩,_,call⟩ := returned call
  cases opt
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Fixed.same rfl

private theorem push_expr {x i} (call : raw.Tree.push_expr a x = .ok (i,b)) : Fixed a b := by
  rw [raw.Tree.push_expr] at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Fixed.same rfl

private theorem emit {f pos n i} (call : raw.Tree.emit a f pos n = .ok (i,b)) : Fixed a b := by
  rw [raw.Tree.emit] at call
  exact push_expr call

private theorem extended (dst src n) :
    ∀ a i, Returns (Fixed a) (raw.Tree.extend_loop a dst src n i) := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src n
    (motive := fun loop => ∀ a i, Returns (Fixed a) (loop a i))
  · frame_admissible
  intro loop ih a i b run
  dsimp only at run
  split at run
  · obtain ⟨o,_,run⟩ := returned run
    obtain ⟨mid,step,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    refine Fixed.trans ?_ (ih mid j b run)
    cases o with
    | none => cases Result.ok_injective step;exact .refl _
    | some => exact put step
  cases Result.ok_injective run
  exact .refl _

theorem extend {dst src} (call : raw.Tree.extend a dst src = .ok b) : Fixed a b := by
  rw [raw.Tree.extend] at call
  obtain ⟨_,_,call⟩ := returned call
  exact extended _ _ _ a _ b call

theorem group {id span n} (call : raw.Tree.group a id span = .ok (n,b)) : Fixed a b := by
  rw [raw.Tree.group] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emit call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emit call
  obtain ⟨o,_,call⟩ := returned call
  cases o
  · exact emit call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,spread⟩,_,call⟩ := returned call
  cases spread
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact push_expr call
  exact emit call

end

end RustM4.Configured.SourceSettling.Nesting

namespace RustM4.Configured.SourceSettling.Nesting.Pass

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom Access.Root
open Targets.Pass (View)



variable {a : raw.Tree} {s : Stack} {α β : Type}

abbrev Balanced (a : raw.Tree) (s : Stack) {α : Type} [View α] (m : Result α) :=
  Returns (fun p => Funded a s (View.tree a p) (View.stack s p)) m

private theorem sequence [View α] [View β] {m : Result α} {k : α → Result β}
    (first : Balanced a s m) (tail : ∀ u, Balanced (View.tree a u) (View.stack s u) (k u))
    (endTree : ∀ (u : α) v, View.tree (View.tree a u) v = View.tree a (v : β))
    (endStack : ∀ (u : α) v, View.stack (View.stack s u) v = View.stack s (v : β)) :
    Balanced a s (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,call,step⟩ := returned get
  have next := tail u v step
  dsimp only at next
  rw [endTree,endStack] at next
  exact (first u call).trans next

private theorem discard [View β] {m : Result α} {k : α → Result β}
    (tail : ∀ u, Balanced a s (k u)) : Balanced a s (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,_,step⟩ := returned get
  exact tail u v step

theorem finish [View α] (p : α) (h : Funded a s (View.tree a p) (View.stack s p)) :
    Balanced a s (.ok p) := by
  intro y get
  cases Result.ok_injective get
  exact h

private theorem impossible [View α] (e) : Balanced a s ((Result.fail e : Result α)) := by
  intro y get
  simp at get

private theorem onTree {m : Result raw.Tree} (h : ∀ {b}, m = .ok b → Fixed a b) :
    Balanced a s m := fun _ get => (h get).flow _

private theorem newSlot {m : Result (α × raw.Tree)} (h : ∀ {i b}, m = .ok (i,b) → Fixed a b) :
    Balanced a s m := fun ⟨_,_⟩ get => (h get).flow _

private theorem expr (p : Parser) (x) : Balanced p.tree p.stack (Parser.expression p x) := by
  intro q get
  rw [Parser.expression] at get
  obtain ⟨_,step,get⟩ := returned get
  cases Result.ok_injective get
  exact Funded.push step trivial

private theorem plan (p : Parser) (x) (none : Saved p.tree.patterns.val.length (.Body x)) :
    Balanced p.tree p.stack (Parser.body p x) := by
  intro q get
  rw [Parser.body] at get
  obtain ⟨_,step,get⟩ := returned get
  cases Result.ok_injective get
  exact Funded.push step none

scoped macro "nest_step" : tactic => `(tactic|
  first
  | (apply Pass.finish; exact Funded.refl _ _)
  | apply Pass.impossible
  | apply Pass.expr
  | (apply Pass.plan; exact trivial)
  | (apply Pass.onTree; intro; intro hit; first | exact put hit | exact link hit | exact extend hit)
  | (apply Pass.newSlot; intro; intro; intro hit
     first | exact bundle hit | exact chain hit | exact body hit
           | exact emit hit | exact group hit | exact push_expr hit)
  | (apply Pass.sequence <;> [skip; port_arg; (intros; rfl); (intros; rfl)])
  | (apply Pass.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

theorem scope (p : Parser) (id place) :
    Balanced p.tree p.stack (declarations.Parser.scope p id place) := by
  unfold declarations.Parser.scope
  repeat' nest_step

private theorem begin_block (p : Parser) (id) :
    Balanced p.tree p.stack (declarations.Parser.start_block p id) := scope _ _ _

private theorem begin_group (p : Parser) (id) :
    Balanced p.tree p.stack (declarations.Parser.start_parentheses p id) := scope _ _ _


private theorem pattern_vector {a s} : Balanced a s (raw.Tree.parameters a) :=
  newSlot fun call => (allocated call).1

private theorem push_pattern {a : raw.Tree} {s i x} (ok : Kid i.val x) :
    Balanced a s (raw.Tree.push_pattern a i x) :=
  onTree fun call => inserted call ok

private theorem rebind_pattern {a s i j x} : Balanced a s (raw.Tree.rebind a i j x) :=
  onTree fun call => rebound call

private theorem scheduled {p q : Parser} {task} (good : Saved p.tree.patterns.val.length (.Pattern task))
    (get : patterns.Parser.schedule_pattern p task = .ok q) :
    Funded p.tree p.stack q.tree q.stack ∧ q.tree = p.tree := by
  rw [patterns.Parser.schedule_pattern] at get
  obtain ⟨_,push,get⟩ := returned get
  cases Result.ok_injective get
  exact ⟨Funded.push push good,rfl⟩

private theorem pattern (p : Parser) (task) (good : Saved p.tree.patterns.val.length (.Pattern task)) :
    Balanced p.tree p.stack (patterns.Parser.schedule_pattern p task) :=
  fun _ get => (scheduled good get).1

/-- Two steps of one list wait together. -/
theorem both (p : Parser) (x y) (one : Saved p.tree.patterns.val.length (.Pattern x))
    (two : Saved p.tree.patterns.val.length (.Pattern y)) :
    Balanced p.tree p.stack (do
      let q ← patterns.Parser.schedule_pattern p x
      patterns.Parser.schedule_pattern q y) := by
  intro r run
  obtain ⟨q,first,run⟩ := returned run
  obtain ⟨left,same⟩ := scheduled one first
  exact left.trans (scheduled (by rw [same]; exact two) run).1

private theorem numeral {t sign x} (call : patterns.number t sign = .ok x) (n) : Kid n x := by
  unfold patterns.number at call
  split at call
  · simp at call
  · obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact trivial
  simp at call

private theorem number {a : raw.Tree} {s t sign} {k : raw.Pattern → Result Parser}
    (tail : ∀ x, (∀ n, Kid n x) → Balanced a s (k x)) :
    Balanced a s (Aeneas.Std.bind (patterns.number t sign) k) := by
  intro q run
  obtain ⟨x,get,run⟩ := returned run
  exact tail x (numeral get) q run

scoped macro "item_step" : tactic => `(tactic|
  first | apply pattern_vector | (apply push_pattern; first | exact trivial | apply_assumption)
        | apply rebind_pattern | (apply Pass.both <;> assumption) | (apply Pass.pattern; assumption)
        | (apply Pass.number; intro; intro) | nest_step)

private theorem consume (p : Parser) (kind) :
    Balanced p.tree p.stack (patterns.Parser.consume_postfix p kind) := by
  unfold patterns.Parser.consume_postfix
  repeat' item_step

private theorem bind_name (p : Parser) (text i span mode) :
    Balanced p.tree p.stack (patterns.Parser.binding p text i span mode) := by
  unfold patterns.Parser.binding
  repeat' item_step

private theorem hole (p : Parser) (i) : Balanced p.tree p.stack (patterns.Parser.hole p i) := by
  unfold patterns.Parser.hole
  repeat' item_step

private theorem pattern_item (p : Parser) (i : raw.Patterns) (ok : i.val < p.tree.patterns.val.length) :
    Balanced p.tree p.stack (patterns.Parser.pattern_item p i) := both p _ _ ok ok

private theorem missing (p : Parser) (i) : Balanced p.tree p.stack (patterns.Parser.missing_pattern p i) :=
    by
  unfold patterns.Parser.missing_pattern
  repeat' first | apply hole | item_step

private theorem negative (p : Parser) (i) :
    Balanced p.tree p.stack (patterns.Parser.negative_pattern p i) := by
  unfold patterns.Parser.negative_pattern
  repeat' first | apply hole | item_step

private theorem bind_identifier (p : Parser) (text) (i : raw.Patterns)
    (ok : i.val < p.tree.patterns.val.length) :
    Balanced p.tree p.stack (patterns.Parser.identifier_pattern p text i) := by
  unfold patterns.Parser.identifier_pattern
  repeat' first | apply bind_name | apply consume | item_step

private theorem graced (p : Parser) (text) (i : raw.Patterns) (ok : i.val < p.tree.patterns.val.length) :
    Balanced p.tree p.stack (patterns.Parser.graced_pattern p text i) := by
  unfold patterns.Parser.graced_pattern
  repeat' first | apply bind_name | apply consume | apply hole | item_step

private theorem collecting (p : Parser) (text) (i : raw.Patterns)
    (ok : i.val < p.tree.patterns.val.length) :
    Balanced p.tree p.stack (patterns.Parser.collecting p text i) := by
  unfold patterns.Parser.collecting
  repeat' first | apply bind_name | apply consume | apply hole | item_step

private theorem close_pattern (p : Parser) (i j : raw.Patterns) (start errors) (valid : i.val < j.val) :
    Balanced p.tree p.stack (patterns.Parser.pattern_close p i j start errors) := by
  intro q run
  rw [patterns.Parser.pattern_close] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,write,run⟩ := returned run
    cases Result.ok_injective run
    exact (inserted write valid).flow _
  obtain ⟨_,write,run⟩ := returned run
  cases Result.ok_injective run
  exact (inserted write valid).flow _

private theorem atom (p : Parser) (text) (i : raw.Patterns) (ok : i.val < p.tree.patterns.val.length) :
    Balanced p.tree p.stack (patterns.Parser.atom p text i) := by
  intro q run
  rw [patterns.Parser.atom] at run
  obtain ⟨t,_,run⟩ := returned run
  cases kind : t.kind <;> rw [kind] at run
  case Identifier => exact bind_identifier _ _ _ ok _ run
  case Star => exact collecting _ _ _ ok _ run
  case Tilde => exact graced _ _ _ ok _ run
  case Minus => exact negative _ _ _ run
  case Number =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,value,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact (inserted push (numeral value _)).flow _
  case KeywordTrue | KeywordFalse =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact (inserted push trivial).flow _
  case StringLiteral =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    cases k : t.payload <;> rw [k] at run
    · simp at run
    · simp at run
    obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    exact (inserted push trivial).flow _
  case LParen | LBracket =>
    obtain ⟨⟨_,r⟩,_,run⟩ := returned run
    obtain ⟨⟨j,a⟩,fresh,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨u,push,run⟩ := returned run
    obtain ⟨grown,at_,inside⟩ := allocated fresh
    obtain ⟨queued,same⟩ := scheduled (p := {p with input := r,tree := a})
      (task := .Close i j _ _) ⟨by rw [at_]; exact ok,inside⟩ push
    have mid : Funded p.tree p.stack u.tree u.stack := (grown.flow _).trans queued
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨close,_,run⟩ := returned run
    cases close
    · exact mid.trans (pattern_item _ _ (by rw [same]; exact inside) _ run)
    cases Result.ok_injective run
    exact mid
  all_goals exact missing _ _ _ run

private theorem dispatch (p : Parser) (text task)
    (ok : Saved p.tree.patterns.val.length (.Pattern task)) :
    Balanced p.tree p.stack (patterns.Parser.parse_pattern p text task) := by
  rw [patterns.Parser.parse_pattern.eq_def]
  cases task with
  | Atom i =>
    intro q run
    obtain ⟨⟨beginning,r⟩,_,run⟩ := returned run
    cases beginning
    · cases Result.ok_injective run;exact Funded.refl _ _
    obtain ⟨s,push,run⟩ := returned run
    have more : Funded p.tree p.stack p.tree s := Funded.push push trivial
    exact more.trans (atom {p with input := r,stack := s} text i ok _ run)
  | More i =>
    have next : ∀ q : Parser, q.tree = p.tree → q.stack = p.stack →
        Balanced p.tree p.stack (patterns.Parser.pattern_item q i) := by
      intro q one two
      rw [← one,← two]
      exact pattern_item q i (by rw [one]; exact ok)
    repeat' first | (apply next <;> rfl) | item_step
  | Meta => repeat' item_step
  | Close => exact close_pattern _ _ _ _ _ ok.1




private abbrev Tildes (p : Parser) :=
  Returns (fun (out : reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
      declarations.Declarations × Stack × Option raw.Node × grammar.Run) =>
    Funded p.tree p.stack out.2.1 out.2.2.2.2.1)

private theorem tildes_loop : ∀ p x, Tildes p (grammar.Parser.tildes_loop p x) := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ p x, Tildes p (loop p x))
  · frame_admissible
  intro loop ih p x out run
  dsimp only at run
  obtain ⟨tilde,_,run⟩ := returned run
  cases tilde
  · cases Result.ok_injective run;exact .refl _ _
  obtain ⟨same,_,run⟩ := returned run
  cases same
  · cases Result.ok_injective run;exact .refl _ _
  obtain ⟨⟨_,r⟩,_,run⟩ := returned run
  obtain ⟨y,_,run⟩ := returned run
  exact ih {p with input := r} y out run

private theorem tildes (p : Parser) (first) :
    Balanced p.tree p.stack (grammar.Parser.tildes p first) := by
  intro result run
  rw [grammar.Parser.tildes] at run
  obtain ⟨⟨_,_,_,_,_,_,_⟩,loop,run⟩ := returned run
  cases Result.ok_injective run
  exact tildes_loop _ _ _ loop

private theorem yield_node (p : Parser) (form span chain) :
    Balanced p.tree p.stack (expression.Parser.yield_node p form span chain) := by
  unfold expression.Parser.yield_node
  repeat' nest_step

private theorem placeholder (p : Parser) (span) :
    Balanced p.tree p.stack (expression.Parser.placeholder p span) := by
  unfold expression.Parser.placeholder
  apply yield_node

theorem reference (p : Parser) (token grace span attached) :
    Balanced p.tree p.stack (grammar.Parser.reference p token grace span attached) := by
  unfold grammar.Parser.reference
  repeat' nest_step

private theorem after_token (p : Parser) (token) :
    Balanced p.tree p.stack (expression.Parser.after_token p token) := by
  unfold expression.Parser.after_token
  apply placeholder

private theorem delimited (p : Parser) (what) :
    Balanced p.tree p.stack (expression.Parser.delimited p what) := by
  unfold expression.Parser.delimited
  repeat' first | apply begin_block | apply begin_group | nest_step

private theorem brackets (p : Parser) (lhs) :
    Balanced p.tree p.stack (expression.Parser.brackets p lhs) := by
  unfold expression.Parser.brackets
  repeat' nest_step

private theorem prefix_not (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.prefix_not p) := by
  unfold expression.Parser.prefix_not
  repeat' nest_step

private theorem junk (p : Parser) (t issue) :
    Balanced p.tree p.stack (grammar.Parser.junk p t issue) := by
  unfold grammar.Parser.junk
  repeat' first | apply placeholder | nest_step

private theorem unexpected (p : Parser) (t) :
    Balanced p.tree p.stack (grammar.Parser.unexpected p t) := by
  unfold grammar.Parser.unexpected
  repeat' first | apply placeholder | nest_step

private theorem initial_star (p : Parser) (t) :
    Balanced p.tree p.stack (grammar.Parser.initial_star p t) := by
  unfold grammar.Parser.initial_star
  repeat' first | apply placeholder | nest_step

private theorem identifier (p : Parser) :
    Balanced p.tree p.stack (grammar.Parser.name p) := by
  unfold grammar.Parser.name
  repeat' first | apply tildes | apply reference | apply placeholder | nest_step


open declarations




private theorem find_family (p : Parser) (start) :
    Balanced p.tree p.stack (groups.Parser.find_family p start) := by
  intro q run
  rw [groups.Parser.find_family] at run
  obtain ⟨⟨entry,_⟩,_,run⟩ := returned run
  simp only [Aeneas.Std.uncurry] at run
  cases h : entry.group <;> rw [h] at run
  · obtain ⟨v,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    have same : Fixed p.tree {p.tree with groups := v} := Fixed.same rfl
    exact same.flow _
  cases Result.ok_injective run
  exact Funded.refl _ _

theorem signature {p q : Parser} {text root pos facts}
    (call : signatures.Parser.signature p text root pos = .ok (facts,q)) :
    Funded p.tree p.stack q.tree q.stack ∧ root.val < q.tree.patterns.val.length := by
  have stable : Targets.Repair.Stable (Fixed p.tree) := fun h step => h.trans (rebound step)
  obtain ⟨kept,same⟩ := Targets.Repair.signature stable (Fixed.refl _) call
  refine ⟨by rw [same];exact kept.flow _,?_⟩
  apply Nat.lt_of_lt_of_le _ kept.size
  rw [signatures.Parser.signature] at call
  obtain ⟨_,read,_⟩ := returned call
  rw [raw.Tree.arity] at read
  obtain ⟨_,get,_⟩ := returned read
  simp only [raw.Tree.pattern_list,fetch,RustM2.deref_val,bind_ok] at get
  cases hit : p.tree.patterns.val[root.val]? with
  | none => simp [hit] at get
  | some => exact (List.getElem?_eq_some_iff.mp hit).choose

private theorem output_marker (p : Parser) (pos clause) :
    Balanced p.tree p.stack (declarations.Parser.output_marker p pos clause) := by
  unfold declarations.Parser.output_marker
  repeat' nest_step

set_option maxHeartbeats 960000 in
private theorem finish_head (p : Parser) (text) (start : groups.HeadStart) :
    Balanced p.tree p.stack (groups.Parser.finish_head p text start) := by
  intro q run
  rw [groups.Parser.finish_head] at run
  split at run
  case' isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,run⟩ := returned run
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨⟨_,_⟩,u⟩,read,run⟩ := returned run
    obtain ⟨⟨_,v⟩,mark,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,recovered⟩,_,run⟩ := returned run
    obtain ⟨⟨_,w⟩,found,run⟩ := returned run
    obtain ⟨⟨z,_⟩,update,run⟩ := returned run
    have unchanged : Funded w.tree w.stack z.tree z.stack := by
      cases recovered
      · obtain ⟨⟨_,_⟩,_,update⟩ := returned update
        obtain ⟨⟨⟨_,_⟩,_⟩,_,update⟩ := returned update
        cases Result.ok_injective update
        exact Funded.refl _ _
      cases Result.ok_injective update
      exact Funded.refl _ _
    obtain ⟨⟨_,t⟩,create,run⟩ := returned run
    obtain ⟨next,queue,run⟩ := returned run
    obtain ⟨first,_⟩ := signature read
    have second : Funded u.tree u.stack v.tree v.stack := output_marker _ _ _ _ mark
    have third : Funded v.tree v.stack w.tree w.stack := find_family _ _ _ found
    have rest := ((second.trans third).trans unchanged).trans ((bundle create).flow z.stack)
    have scheduled : Funded t z.stack next.tree next.stack := by
      rw [Parser.body] at queue
      obtain ⟨_,push,queue⟩ := returned queue
      cases Result.ok_injective queue
      exact Funded.push push trivial
    exact ((first.trans rest).trans scheduled).trans (expr next _ q run)

private theorem begin_head (p : Parser) (table pos first close pub) :
    Balanced p.tree p.stack (groups.Parser.begin_head p table pos first close pub) := by
  intro q run
  rw [groups.Parser.begin_head] at run
  obtain ⟨⟨i,t⟩,create,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨u,queue,run⟩ := returned run
  have mid : Funded p.tree p.stack u.tree u.stack := by
    rw [Parser.body] at queue
    obtain ⟨_,push,queue⟩ := returned queue
    cases Result.ok_injective queue
    exact ((allocated create).1.flow _).trans (Funded.push push trivial)
  have same : u.tree = t := by
    rw [Parser.body] at queue
    obtain ⟨_,_,queue⟩ := returned queue
    cases Result.ok_injective queue
    rfl
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run; exact mid
  exact mid.trans (pattern_item _ _ (by rw [same]; exact (allocated create).2.2) _ run)

theorem named (p : Parser) (text scope pub close) :
    Balanced p.tree p.stack (declarations.Parser.named p text scope pub close) := by
  rw [declarations.Parser.named.eq_def]
  repeat' first | apply begin_head | apply output_marker | nest_step

private theorem reserved_literal (p : Parser) (stop) :
    Balanced p.tree p.stack (declarations.Parser.reserved_literal p stop) := by
  unfold declarations.Parser.reserved_literal
  repeat' nest_step



private theorem binding_target (p : Parser) (text) :
    Balanced p.tree p.stack (declarations.assignments.Parser.assignment_target p text) := by
  unfold declarations.assignments.Parser.assignment_target
  repeat' nest_step

private theorem targets (text id) : ∀ r t v d s o,
    Balanced t s (declarations.assignments.Parser.assignment_loop r t v d s o text id) := by
  apply declarations.assignments.Parser.assignment_loop.fixpoint_induct text id
    (motive := fun loop => ∀ r t v d s o, Balanced t s (loop r t v d s o))
  · frame_admissible
  intro loop ih r t v d s o out run
  dsimp only at run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  · cases Result.ok_injective run;exact Funded.refl _ _
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,read,run⟩ := returned run
  obtain ⟨a,push,run⟩ := returned run
  have before : Funded t s u.tree u.stack := binding_target _ _ _ read
  have append : Funded u.tree u.stack a u.stack := (inserted push trivial).flow _
  exact (before.trans append).trans (ih _ _ _ _ _ _ out run)

theorem assignment (p : Parser) (text) (scope : declarations.ScopeState) :
    Balanced p.tree p.stack (declarations.assignments.Parser.assignment p text scope) := by
  intro q run
  rw [declarations.assignments.Parser.assignment] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨id,b⟩,alloc,run⟩ := returned run
  obtain ⟨⟨_,p1⟩,read,run⟩ := returned run
  obtain ⟨t1,put,run⟩ := returned run
  obtain ⟨⟨r,t,v,c,s,o⟩,loop,run⟩ := returned run
  have first : Funded p.tree p.stack b p.stack := pattern_vector _ alloc
  have next : Funded b p.stack p1.tree p1.stack := binding_target {p with tree := b} _ _ read
  have add : Funded p1.tree p1.stack t1 p1.stack := (inserted put trivial).flow _
  have rest : Funded t1 p1.stack t s := targets text id _ _ _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,t2⟩,rows,run⟩ := returned run
  obtain ⟨p3,push,run⟩ := returned run
  have mid := (((first.trans next).trans add).trans rest).trans ((bundle rows).flow s)
  have queued := plan _ _ (by exact trivial) p3 push
  exact (mid.trans queued).trans (expr p3 _ q run)




private theorem restore (id n) : ∀ t first excess i,
    Returns (fun out => Fixed t out.1)
      (assignments.Parser.recover_targets_loop t id n first excess i) := by
  apply assignments.Parser.recover_targets_loop.fixpoint_induct id n
    (motive := fun loop => ∀ t first excess i,
      Returns (fun out => Fixed t out.1) (loop t first excess i))
  · frame_admissible
  intro loop ih t first excess i out run
  dsimp only at run
  split at run
  case isFalse => cases Result.ok_injective run;exact .refl _
  obtain ⟨item,_,run⟩ := returned run
  obtain ⟨⟨a,pos,b⟩,adjust,run⟩ := returned run
  obtain ⟨j,_,run⟩ := returned run
  refine Fixed.trans ?_ (ih a pos b j out run)
  cases k : item.binder <;> rw [k] at adjust
  case Collect =>
    cases first
    · obtain ⟨_,_,adjust⟩ := returned adjust
      cases Result.ok_injective adjust;exact .refl _
    obtain ⟨_,write,adjust⟩ := returned adjust
    cases Result.ok_injective adjust
    exact rebound write
  all_goals cases Result.ok_injective adjust;exact .refl _

private theorem recover_targets (p : Parser) (id) :
    Balanced p.tree p.stack (assignments.Parser.recover_targets p id) := by
  intro q run
  rw [assignments.Parser.recover_targets] at run
  obtain ⟨n,_,run⟩ := returned run
  obtain ⟨⟨t,first,excess⟩,loop,run⟩ := returned run
  have mid := restore id n _ _ _ _ _ loop
  obtain ⟨⟨_,_⟩,adjust,run⟩ := returned run
  cases Result.ok_injective run
  cases excess
  · cases Result.ok_injective adjust;exact mid.flow _
  obtain ⟨_,_,adjust⟩ := returned adjust
  cases Result.ok_injective adjust
  exact mid.flow _

private theorem add_bindings (text table id) : ∀ (p : Parser) names distinct i,
    Balanced p.tree p.stack (assignments.Parser.add_targets_loop p text table id names distinct i)
        := by
  apply assignments.Parser.add_targets_loop.fixpoint_induct text table id
    (motive := fun loop => ∀ (p : Parser) names distinct i, Balanced p.tree p.stack (loop p names
        distinct i))
  · frame_admissible
  intro loop ih p names distinct i
  dsimp only
  repeat' first | apply ih | nest_step

private theorem add_targets (p : Parser) (text table id) :
    Balanced p.tree p.stack (assignments.Parser.add_targets p text table id) := by
  unfold assignments.Parser.add_targets
  repeat' first | apply add_bindings | nest_step




theorem declare {a b i x} (call : raw.Tree.declare a i x = .ok b) : Fixed a b := by
  rw [raw.Tree.declare] at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o
  · simp at call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact Fixed.same rfl

private theorem output_body (p : Parser) (rows) :
    Balanced p.tree p.stack (declarations.Parser.output_body p rows) := by
  intro out run
  rw [declarations.Parser.output_body] at run
  obtain ⟨single,_,run⟩ := returned run
  cases single
  case' some =>
    obtain ⟨e,_,run⟩ := returned run
    cases k : e.form <;> rw [k] at run
    case Block => cases Result.ok_injective run;exact Funded.refl _ _
  all_goals
    obtain ⟨⟨_,_⟩,make,run⟩ := returned run
    cases Result.ok_injective run
    exact (body make).flow _

theorem property (p : Parser) (text scope spelling pub marker rows) :
    Balanced p.tree p.stack (declarations.Parser.property p text scope spelling pub marker rows) :=
        by
  rw [declarations.Parser.property.eq_def]
  repeat' first | apply output_body | (apply onTree; intro _ hit; exact declare hit) | nest_step

private theorem finish_assign (p : Parser) (text) (a : assignments.Assignment) :
    Balanced p.tree p.stack (assignments.Parser.finish_assignment p text a) := by
  intro q run
  rw [assignments.Parser.finish_assignment] at run
  obtain ⟨⟨collects,p1⟩,recover,run⟩ := returned run
  obtain ⟨written,_,run⟩ := returned run
  obtain ⟨⟨distinct,p2⟩,add,run⟩ := returned run
  have mid : Funded p.tree p.stack p2.tree p2.stack :=
    Funded.trans (recover_targets p _ _ recover) (add_targets p1 _ _ _ _ add)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,make,run⟩ := returned run
  obtain ⟨_,decl,run⟩ := returned run
  have ready := mid.trans (((body make).trans (declare decl)).flow p2.stack)
  cases written
  · cases Result.ok_injective run; exact ready
  cases distinct
  · cases Result.ok_injective run; exact ready
  obtain ⟨count,_,run⟩ := returned run
  cases count
  · cases Result.ok_injective run; exact ready
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  case' isFalse =>
    cases collects
    case true => cases Result.ok_injective run;exact ready
    simp only [Bool.false_eq_true,↓reduceIte] at run
    split at run
    case isFalse => cases Result.ok_injective run;exact ready
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact ready




private theorem update_group {a i c back}
    (edit : groups.Tree.clauses_mut a i = .ok (c,back)) (next : raw.Clauses) :
    Fixed a (back next) := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice raw.Clauses)
      a.groups.slice i = .ok (a.groups.val[i.val]?,a.groups.slice.set_opt i) := RustM3.update _ _
  simp only [groups.Tree.clauses_mut,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair]
      at edit
  cases hit : a.groups.val[i.val]? with
  | none => simp [hit] at edit
  | some g =>
    rw [hit] at edit
    cases Result.ok_injective edit
    exact Fixed.same rfl

private theorem finish_clause (p : Parser) (pending : groups.Pending) :
    Balanced p.tree p.stack (groups.Parser.finish_clause p pending) := by
  intro q run
  rw [groups.Parser.finish_clause] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨_,u⟩,create,run⟩ := returned run
  have mid : Funded p.tree p.stack u.tree u.stack := output_body p _ _ create
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨clauses,_⟩,edit,run⟩ := returned run
  obtain ⟨marker,_,run⟩ := returned run
  obtain ⟨branches,push,run⟩ := returned run
  have step := update_group edit {clauses with branches,marker}
  have saved := mid.trans (step.flow _)
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact saved
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  split at run
  case isFalse =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact saved
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  split at run
  · cases Result.ok_injective run;exact saved
  split at run
  · split at run <;> cases Result.ok_injective run <;> exact saved
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact saved

private theorem check_arities (p : Parser) (id ref output) :
    Balanced p.tree p.stack (groups.Parser.check_arities p id ref output) := by
  unfold groups.Parser.check_arities
  repeat' nest_step

private theorem complete_group (p : Parser) (id) :
    Balanced p.tree p.stack (groups.Parser.complete_group p id) := by
  intro q run
  rw [groups.Parser.complete_group] at run
  obtain ⟨_,_,run⟩ := returned run
  dsimp only at run
  split at run
  case' isTrue =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · obtain ⟨⟨c,_⟩,edit,run⟩ := returned run
      cases Result.ok_injective run
      exact (update_group edit {c with grouping := .Ordinary}).flow _
  all_goals
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · cases Result.ok_injective run;exact Funded.refl _ _
    obtain ⟨_,args,run⟩ := returned run
    have mid := check_arities _ _ _ _ _ args
    exact Funded.trans mid (check_arities _ _ _ _ _ run)

private theorem close_groups (b table place items opens n) : ∀ r t v c s o i,
    Balanced t s (groups.Parser.complete_groups_loop r t v c s o b table place items opens n i) :=
        by
  apply groups.Parser.complete_groups_loop.fixpoint_induct b table place items opens n
    (motive := fun loop => ∀ r t v c s o i, Balanced t s (loop r t v c s o i))
  · frame_admissible
  intro loop ih r t v c s o i
  dsimp only
  repeat' first | apply ih | apply complete_group | (apply onTree;intro _ hit;exact declare hit) |
      nest_step

private theorem complete_groups (p : Parser) (scope) :
    Balanced p.tree p.stack (groups.Parser.complete_groups p scope) := by
  unfold groups.Parser.complete_groups
  repeat' first | apply close_groups | nest_step




private theorem open_error (p : Parser) (reason n) :
    Balanced p.tree p.stack (opens.Parser.open_error p reason n) := by
  unfold opens.Parser.open_error
  repeat' nest_step

private theorem ungrace (p : Parser) (n) :
    Balanced p.tree p.stack (opens.Parser.ungrace p n) := by
  unfold opens.Parser.ungrace
  repeat' first | apply open_error | nest_step

private theorem to_root : ∀ (p : Parser) path n,
    Balanced p.tree p.stack (opens.Parser.normalize_open_loop0 p path n) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : Parser) path n, Balanced p.tree p.stack (loop p path n))
  · frame_admissible
  intro loop ih p path n
  dsimp only
  repeat' first | apply ih | apply open_error | nest_step

private theorem from_root (path) : ∀ (p : Parser) n i,
    Balanced p.tree p.stack (opens.Parser.normalize_open_loop1 p path n i) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : Parser) n i, Balanced p.tree p.stack (loop p n i))
  · frame_admissible
  intro loop ih p n i
  dsimp only
  repeat' first | apply ih | apply ungrace | nest_step

private theorem normalize_open (p : Parser) (n) :
    Balanced p.tree p.stack (opens.Parser.normalize_open p n) := by
  unfold opens.Parser.normalize_open
  repeat' first | apply to_root | apply ungrace | apply from_root | nest_step

private theorem last_receiver (p : Parser) : ∀ i,
    Balanced p.tree p.stack (opens.Parser.check_target_loop p i) := by
  apply opens.Parser.check_target_loop.fixpoint_induct p
    (motive := fun loop => ∀ i, Balanced p.tree p.stack (loop i))
  · frame_admissible
  intro loop ih i
  dsimp only
  repeat' first | apply ih | nest_step

private theorem check_target (p : Parser) (text n) :
    Balanced p.tree p.stack (opens.Parser.check_target p text n) := by
  unfold opens.Parser.check_target
  repeat' first | apply last_receiver | apply open_error | nest_step

private theorem open_target (p : Parser) (xs) :
    Balanced p.tree p.stack (opens.Parser.open_target p xs) := by
  unfold opens.Parser.open_target
  repeat' first | apply yield_node | nest_step

private theorem begin_open (p : Parser) (scope) :
    Balanced p.tree p.stack (opens.Parser.begin_open p scope) := by
  unfold opens.Parser.begin_open
  repeat' nest_step




def Copies (f : Usize → reader.Reader → raw.Tree → alloc.vec.Vec decimal.Magnitude →
    Declarations → Stack → Option raw.Node → raw.Bundle → raw.Bundle → Result Safe.Components) :=
  ∀ b dest i r t v c s o, Balanced t s (f i r t v c s o b dest)

private theorem copied_targets :
    Copies opens.Parser.more_targets_loop0 ∧
    Copies opens.Parser.more_targets_loop2 ∧
    Copies opens.Parser.more_targets_loop4 ∧
    Copies opens.Parser.more_targets_loop6 ∧
    Copies opens.Parser.more_targets_loop9 ∧
    Copies opens.Parser.more_targets_loop11 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro b dest
    first
    | apply opens.Parser.more_targets_loop0.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Balanced t s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop2.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Balanced t s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop4.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Balanced t s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop6.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Balanced t s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop9.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Balanced t s (loop i r t v c s o))
    | apply opens.Parser.more_targets_loop11.fixpoint_induct b dest
        (motive := fun loop => ∀ i r t v c s o, Balanced t s (loop i r t v c s o))
    · frame_admissible
    intro loop ih i r t v c s o out run
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact Funded.refl _ _
    obtain ⟨⟨_,u⟩,normalize,run⟩ := returned run
    obtain ⟨a,push,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    have mid : Funded t s u.tree u.stack := normalize_open _ _ _ normalize
    exact mid.trans (Funded.trans ((put push).flow _)
      (ih j u.input a u.numbers u.declarations u.stack u.result out run))

def Checks (f : Usize → Parser → Slice U16 → raw.Bundle → Result Safe.Components) :=
  ∀ text dest j (p : Parser), Balanced p.tree p.stack (f j p text dest)

private theorem checked_targets :
    Checks opens.Parser.more_targets_loop1 ∧
    Checks opens.Parser.more_targets_loop3 ∧
    Checks opens.Parser.more_targets_loop5 ∧
    Checks opens.Parser.more_targets_loop7 ∧
    Checks opens.Parser.more_targets_loop10 ∧
    Checks opens.Parser.more_targets_loop12 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    intro text dest
    first
    | apply opens.Parser.more_targets_loop1.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Balanced p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop3.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Balanced p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop5.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Balanced p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop7.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Balanced p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop10.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Balanced p.tree p.stack (loop j p))
    | apply opens.Parser.more_targets_loop12.fixpoint_induct text dest
        (motive := fun loop => ∀ j (p : Parser), Balanced p.tree p.stack (loop j p))
    · frame_admissible
    intro loop ih j p out run
    dsimp only at run
    obtain ⟨item,_,run⟩ := returned run
    cases item
    · cases Result.ok_injective run;exact Funded.refl _ _
    obtain ⟨u,check,run⟩ := returned run
    obtain ⟨k,_,run⟩ := returned run
    exact Funded.trans (check_target p text _ _ check) (ih k u out run)




set_option maxHeartbeats 960000 in
private theorem more_targets (p : Parser) (text) (xs : opens.OpenList) :
    Balanced p.tree p.stack (opens.Parser.more_targets p text xs) := by
  intro q run
  obtain ⟨c0,c2,c4,c6,c9,c11⟩ := copied_targets
  obtain ⟨v1,v3,v5,v7,v10,v12⟩ := checked_targets
  rw [opens.Parser.more_targets] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨t,write,run⟩ := returned run
  have mid : Funded p.tree p.stack t p.stack := (put write).flow _
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨comma,_,run⟩ := returned run
  cases comma
  case' true =>
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨more,_,run⟩ := returned run
    cases more
    case true =>
      have next := plan _ _ (by exact trivial) _ run
      exact mid.trans next
    obtain ⟨⟨_,_⟩,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have copy := c0
    have check := v1
  case' false =>
    obtain ⟨same,_,run⟩ := returned run
    cases same
    case' false =>
      have copy := c11
      have check := v12
    case' true =>
      obtain ⟨eof,_,run⟩ := returned run
      cases eof
      case' true =>
        have copy := c2
        have check := v3
      case' false =>
        obtain ⟨close,_,run⟩ := returned run
        cases close
        case' true =>
          have copy := c4
          have check := v5
        case' false =>
          obtain ⟨semi,_,run⟩ := returned run
          cases semi
          case' true =>
            obtain ⟨_,_,run⟩ := returned run
            obtain ⟨⟨_,_⟩,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            have copy := c6
            have check := v7
          case' false =>
            obtain ⟨⟨_,_⟩,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            obtain ⟨_,_,run⟩ := returned run
            have copy := c9
            have check := v10
  all_goals
    obtain ⟨scope,_,run⟩ := returned run
    obtain ⟨start,_,run⟩ := returned run
    obtain ⟨⟨_,_,_,_,_,_⟩,transfer,run⟩ := returned run
    have normalized := copy xs.items scope.opens 0#usize _ _ _ _ _ _ _ transfer
    obtain ⟨⟨_,_,_,_,_,_⟩,inspect,run⟩ := returned run
    have checked := check text scope.opens start _ _ inspect
    have last := mid.trans (Funded.trans normalized checked)
    obtain ⟨group,_,run⟩ := returned run
    cases group
    · cases Result.ok_injective run;exact last
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact last



private theorem chained (p : Parser) (form left child op) :
    Balanced p.tree p.stack (expression.Parser.chained p form left child op) := by
  unfold expression.Parser.chained
  repeat' first | apply yield_node | nest_step

private theorem complete_call (p : Parser) (supply args opening) :
    Balanced p.tree p.stack (expression.Parser.complete_call p supply args opening) := by
  rw [expression.Parser.complete_call.eq_def]
  repeat' first | apply chained | nest_step

private theorem close_brackets (p : Parser) (lhs items atPos) :
    Balanced p.tree p.stack (expression.Parser.close_brackets p lhs items atPos) := by
  rw [expression.Parser.close_brackets.eq_def]
  repeat' first | apply chained | apply yield_node | nest_step

private theorem close_body (p : Parser) (what id start) :
    Balanced p.tree p.stack (expression.Parser.close_body p what id start) := by
  rw [expression.Parser.close_body.eq_def]
  repeat' first | apply complete_call | apply yield_node | nest_step

private theorem retired (p : Parser) (n atPos) :
    Balanced p.tree p.stack (expression.Parser.retired p n atPos) := by
  unfold expression.Parser.retired
  repeat' first | apply chained | nest_step

private theorem reject_grace (p : Parser) :
    Balanced p.tree p.stack (grammar.Parser.reject_grace p) := by
  unfold grammar.Parser.reject_grace
  repeat' first | apply tildes | nest_step

private theorem dot_name (p : Parser) (dot) :
    Balanced p.tree p.stack (grammar.Parser.dot_name p dot) := by
  unfold grammar.Parser.dot_name
  repeat' first | apply tildes | apply reference | nest_step

private theorem postfix_spread (p : Parser) (n) :
    Balanced p.tree p.stack (expression.Parser.postfix_spread p n) := by
  unfold expression.Parser.postfix_spread
  repeat' first | apply chained | nest_step

theorem arguments (p : Parser) (supply) :
    Balanced p.tree p.stack (expression.Parser.arguments p supply) := by
  unfold expression.Parser.arguments
  repeat' first | apply delimited | nest_step

theorem dot (p : Parser) (receiver token) :
    Balanced p.tree p.stack (expression.Parser.dot p receiver token) := by
  unfold expression.Parser.dot
  repeat' first | apply dot_name | apply arguments | apply complete_call | nest_step

private theorem postfix_step (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.postfix p) := by
  unfold expression.Parser.postfix
  repeat' first | apply postfix_spread | apply arguments | apply brackets | apply dot | apply
      reject_grace | nest_step



set_option maxHeartbeats 960000 in
private theorem recover_operand (p : Parser) :
    Balanced p.tree p.stack (grammar.Parser.recover_operand p) := by
  intro out run
  rw [grammar.Parser.recover_operand] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨ending,_,run⟩ := returned run
  obtain ⟨begins,_,run⟩ := returned run
  cases begins
  case' false =>
    cases ending
    case' false =>
      obtain ⟨forced,_,run⟩ := returned run
      cases forced
      case' false =>
        obtain ⟨continues,_,run⟩ := returned run
        cases continues
    case' true | false.true | false.false.true =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨bad,_⟩,_,run⟩ := returned run
      cases bad
      case some =>
        obtain ⟨_,hole,run⟩ := returned run
        cases Result.ok_injective run
        have h := placeholder _ _ _ hole
        exact h
  all_goals
    obtain ⟨star,_,run⟩ := returned run
    cases star
    case' true => try cases ending
    all_goals
      first
      | (obtain ⟨_,_,run⟩ := returned run
         obtain ⟨_,hole,run⟩ := returned run
         cases Result.ok_injective run
         have h := after_token _ _ _ hole
         exact h)
      | (obtain ⟨decl,_,run⟩ := returned run
         cases decl
         · cases Result.ok_injective run;exact Funded.refl _ _
         obtain ⟨⟨o,_⟩,_,run⟩ := returned run
         cases o
         · obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,_,run⟩ := returned run
           obtain ⟨_,hole,run⟩ := returned run
           cases Result.ok_injective run
           have h := after_token _ _ _ hole
           exact h
         obtain ⟨_,hole,run⟩ := returned run
         cases Result.ok_injective run
         have h := placeholder _ _ _ hole
         exact h)



set_option maxHeartbeats 960000 in
private theorem primary (p : Parser) : Balanced p.tree p.stack (grammar.Parser.primary p) := by
  intro q run
  rw [grammar.Parser.primary] at run
  obtain ⟨needs,_,run⟩ := returned run
  cases needs
  case' false => have state := Funded.refl p.tree p.stack
  case' true =>
    obtain ⟨⟨b,s⟩,recover,run⟩ := returned run
    have state : Funded p.tree p.stack s.tree s.stack := recover_operand p _ recover
    cases b
    case true => cases Result.ok_injective run;exact state
  all_goals
    refine state.trans ?_
    obtain ⟨t,_,run⟩ := returned run
    cases kind : t.kind <;> rw [kind] at run
    case Number =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      cases h : t.payload <;> rw [h] at run
      · simp at run
      · exact (by have h := yield_node _ _ _ _ _ run; exact h)
      simp at run
    case StringLiteral | KeywordTrue | KeywordFalse =>
      obtain ⟨⟨_,_⟩,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact (by have h := yield_node _ _ _ _ _ run; exact h)
    case Identifier | Tilde => exact identifier _ _ run
    case Star => exact initial_star _ _ _ run
    case KeywordNot =>
      obtain ⟨_,_,run⟩ := returned run
      exact (by have h := prefix_not _ _ run; exact h)
    case LParen | LBrace => exact delimited _ _ _ run
    case LBracket => exact brackets _ _ _ run
    case Equals =>
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨_,_,run⟩ := returned run
      exact junk _ _ _ _ run
    case KeywordOpen | Semicolon | Colon => exact junk _ _ _ _ run
    all_goals exact unexpected _ _ _ run



theorem level (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.level p) := by
  intro result run
  rw [expression.Parser.level] at run
  obtain ⟨⟨b,_⟩,_,run⟩ := returned run
  cases b
  · cases Result.ok_injective run; exact Funded.refl _ _
  obtain ⟨_,push,run⟩ := returned run
  cases Result.ok_injective run
  exact Funded.push push trivial

private theorem power (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.power p) := by
  unfold expression.Parser.power
  repeat' nest_step

theorem operand (p : Parser) (n issue) :
    Balanced p.tree p.stack (expression.Parser.operand p n issue) := by
  unfold expression.Parser.operand
  repeat' nest_step

private theorem negate (p : Parser) (op) :
    Balanced p.tree p.stack (expression.Parser.negate p op) := by
  unfold expression.Parser.negate
  repeat' first | apply operand | apply yield_node | nest_step

private theorem unary (p : Parser) :
    Balanced p.tree p.stack (expression.Parser.unary p) := by
  unfold expression.Parser.unary
  repeat' first | apply level | apply placeholder | apply negate | nest_step

private theorem operators (p : Parser) (min) :
    Balanced p.tree p.stack (expression.Parser.operators p min) := by
  unfold expression.Parser.operators
  repeat' nest_step

private theorem begin_expression (p : Parser) (min) :
    Balanced p.tree p.stack (expression.Parser.begin_expression p min) := by
  unfold expression.Parser.begin_expression
  repeat' first | apply level | apply prefix_not | nest_step

theorem more (p : Parser) (out lines) :
    Balanced p.tree p.stack (expression.Parser.more p out lines) := by
  rw [expression.Parser.more.eq_def]
  repeat' nest_step



set_option maxHeartbeats 960000 in
theorem comparison (p : Parser) (first chain previous op) :
    Balanced p.tree p.stack (expression.Parser.comparison p first chain previous op) := by
  unfold expression.Parser.comparison
  repeat' first | apply operand | apply chained | nest_step

private theorem binary (p : Parser) (left op) :
    Balanced p.tree p.stack (expression.Parser.binary p left op) := by
  unfold expression.Parser.binary
  repeat' first | apply operand | apply chained | nest_step

theorem expressions (p : Parser) (x) :
    Balanced p.tree p.stack (expression.Parser.parse_expression p x) := by
  rw [expression.Parser.parse_expression.eq_def]
  cases x with
  | List => repeat' nest_step
  | More => apply more
  | Expression => apply begin_expression
  | Operators => apply operators
  | Binary => apply binary
  | Compare => apply comparison
  | Unary => apply unary
  | Negate => apply negate
  | Power => apply power
  | Postfix => apply postfix_step
  | Primary => apply primary
  | Body => apply close_body
  | Brackets => apply close_brackets
  | Retired => apply retired




set_option maxHeartbeats 640000 in
theorem row (p : Parser) (text) (scope : ScopeState) :
    Balanced p.tree p.stack (declarations.Parser.row p text scope) := by
  intro q run
  rw [declarations.Parser.row] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨eof,_,run⟩ := returned run
  cases eof
  case true => exact complete_groups p _ q run
  obtain ⟨closer,_,run⟩ := returned run
  cases closer
  case true =>
    obtain ⟨⟨_,root⟩,_,run⟩ := returned run
    cases root
    · exact complete_groups p _ q run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    have next := plan _ _ (by exact trivial) q run
    exact next
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨grace,_,run⟩ := returned run
  obtain ⟨⟨u,t,v,c,s,o⟩,move,run⟩ := returned run
  have mid : Funded p.tree p.stack t s := by
    cases grace
    · cases Result.ok_injective move;exact Funded.refl _ _
    obtain ⟨⟨_,_⟩,_,move⟩ := returned move
    obtain ⟨⟨_,_⟩,suf,move⟩ := returned move
    obtain ⟨_,_,move⟩ := returned move
    obtain ⟨_,_,move⟩ := returned move
    cases Result.ok_injective move
    have applied := consume _ _ _ suf
    exact applied
  obtain ⟨head,_,run⟩ := returned run
  obtain ⟨opening,_,run⟩ := returned run
  cases opening
  case true =>
    have step := begin_open _ _ _ run
    exact mid.trans step
  obtain ⟨p1,schedule,run⟩ := returned run
  have pushed : Funded t s p1.tree p1.stack := plan _ _ (by exact trivial) p1 schedule
  have state := mid.trans pushed
  cases head with
  | None =>
    obtain ⟨_,_,run⟩ := returned run
    exact state.trans (expr p1 _ _ run)
  | Open | GracedProperty => simp at run
  | PublicOpen =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    exact state
  | Property | PublicProperty | Clause | PublicClause =>
    exact state.trans (named p1 _ _ _ _ _ run)
  | Reserved => exact state.trans (reserved_literal p1 _ _ run)
  | Binding =>
    have next := assignment p1 _ _ _ run
    exact state.trans next


theorem bodies (p : Parser) (text task) :
    Balanced p.tree p.stack (declarations.Parser.parse_body p text task) := by
  rw [declarations.Parser.parse_body.eq_def]
  cases task with
  | Assignment => apply finish_assign
  | Scope => apply row
  | Head => apply finish_head
  | Target => apply open_target
  | More => apply more_targets
  | Property => apply property
  | Clause => exact finish_clause _ _


end RustM4.Configured.SourceSettling.Nesting.Pass


namespace RustM4.Configured.SourceSettling.Nesting

open Aeneas.Std katlang_kernel RustM3 parser ParserRoom

private theorem reached {w : Driver.SourceFile} {p : Parser} (path : Reached w p) :
    Valid p.tree ∧ StackOk p.tree.patterns.val.length p.stack := by
  induction path with
  | start =>
    refine ⟨?_,_,w.start.frames,?_⟩
    · rw [w.start.allocated]
      intro i ps read
      simp [Machine.root,Machine.setup,Machine.rootTree,Machine.output,
        Machine.blank,Machine.extend,Arena.addBody,Arena.vacant,Arena.list,alloc.vec.Vec.new,Arena.fresh] at read
    intro x mem
    cases List.mem_singleton.mp mem
    exact trivial
  | @next m a s q _ _ pop step ih =>
    obtain ⟨before,safe⟩ := ih.2.pop pop
    let old := {m with stack := s}
    have move : Funded m.tree s q.tree q.stack := by
      cases a with
      | Expr e => exact Pass.expressions old e q step
      | Body d => exact Pass.bodies old w.text d q step
      | Pattern x => exact Pass.dispatch old w.text x safe q step
      | Exit => cases Result.ok_injective step;exact .refl _ _
    exact ⟨move.tree.valid ih.1,move.frames before⟩

/-- In a parsed document each nested list comes after the list that holds it. -/
theorem parsed {t : Units} {cap : Usize} {profile : reader.Profile} {d : raw.Document}
    (read : parser.parse t cap profile = .ok d) : Valid d.tree := by
  by_cases le : t.val.length ≤ 2097152
  · obtain ⟨_,_,_,_,_,_,seen,_,tree⟩ := actual le read
    rw [← tree]
    exact (reached seen).1
  obtain ⟨l,_,get,lex,_,_⟩ := Lex.tokenize t cap
  simp [Lex.Document,le] at lex
  obtain ⟨empty,_,_⟩ := lex
  simp [parser.parse,get,raw.Tree.new,alloc.vec.Vec.is_empty,empty] at read
  subst d
  intro i ps hit
  simp at hit

end RustM4.Configured.SourceSettling.Nesting
