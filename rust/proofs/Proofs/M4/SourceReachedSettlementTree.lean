import Proofs.M4.JournalTrace
import Proofs.M4.UseSpelling

/-! The parser stores a marked name in one place only. Every other step
keeps the stored expressions and adds no marks, except that a grouped
expression is copied with its form. The steps are followed in the same
order as in the reader journal. -/

namespace RustM4.Configured.SourceReachedSettlement.Marks

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom

/-- Stored expressions stay, and each marked name was stored before. -/
structure Ext (a b : List raw.Expr) : Prop where
  kept : ∀ (i : Nat) e, a[i]? = some e → b[i]? = some e
  same : ∀ e ∈ b, ∀ x g, e.form = .Grace x g → ∃ d ∈ a, d.form = .Grace x g

theorem Ext.refl (a) : Ext a a := ⟨fun _ _ h => h,fun e mem _ _ form => ⟨e,mem,form⟩⟩

theorem Ext.trans {a b c} (ab : Ext a b) (bc : Ext b c) : Ext a c :=
  ⟨fun i e h => bc.kept i e (ab.kept i e h),fun e mem x g form => by
    obtain ⟨d,old,same⟩ := bc.same e mem x g form
    exact ab.same d old x g same⟩

class Read (α : Type) where
  get : α → List raw.Expr

instance : Read raw.Tree := ⟨fun t => t.nodes.val⟩
instance : Read Parser := ⟨fun p => p.tree.nodes.val⟩
instance (priority := high) {α : Type} : Read (raw.Tree × α) := ⟨fun z => z.1.nodes.val⟩
instance (priority := high) {α : Type} : Read (Parser × α) := ⟨fun z => z.1.tree.nodes.val⟩
instance (priority := high) {α : Type} : Read (alloc.vec.Vec raw.Expr × α) := ⟨fun z => z.1.val⟩
instance (priority := low) {α β : Type} [Read β] : Read (α × β) := ⟨fun z => Read.get z.2⟩

variable {a : List raw.Expr} {α β : Type}

abbrev Keeps (a : List raw.Expr) {α : Type} [Read α] (m : Result α) :=
  Returns (fun u => Ext a (Read.get u)) m

/-- A form without marks. -/
def Plain (f : raw.Form) : Prop := ∀ x g, f ≠ .Grace x g

theorem bind [Read α] [Read β] {m : Result α} {k : α → Result β}
    (first : Keeps a m) (thenDo : ∀ u, Keeps (Read.get u) (k u)) :
    Keeps a (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,call,step⟩ := returned get
  exact (first _ call).trans (thenDo u v step)

theorem skip [Read β] {m : Result α} {k : α → Result β}
    (thenDo : ∀ u, Keeps a (k u)) : Keeps a (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,_,step⟩ := returned get
  exact thenDo u v step

theorem text_form [Read β] {t : lexer.Token} {k : raw.Form → Result β}
    (thenDo : ∀ f, Plain f → Keeps a (k f)) :
    Keeps a (Aeneas.Std.bind (grammar.text_form t) k) := by
  intro v get
  obtain ⟨f,call,step⟩ := returned get
  refine thenDo f ?_ v step
  rw [grammar.text_form] at call
  split at call
  · simp at call
  · simp at call
  cases Result.ok_injective call
  intro _ _ h
  cases h

theorem done [Read α] (v : α) (h : Ext a (Read.get v)) : Keeps a (.ok v) := by
  intro _ get
  cases Result.ok_injective get
  exact h

theorem impossible [Read α] (e) : Keeps a (Result.fail e : Result α) := by
  intro v get
  simp at get

/-- A pending change of a clause list leaves the expressions alone. -/
structure Saves (a : List raw.Expr) (back : raw.Clauses → raw.Tree) : Prop where
  same : ∀ x, (back x).nodes.val = a

theorem Saves.close {back x} (h : Saves a back) : Ext a (back x).nodes.val :=
  h.same x ▸ Ext.refl _

theorem clauses_mut [Read β] {t : raw.Tree} {id} {k : raw.Clauses × (raw.Clauses → raw.Tree) → Result β}
    (same : t.nodes.val = a)
    (thenDo : ∀ c back, Saves a back → Keeps a (k (c,back))) :
    Keeps a (Aeneas.Std.bind (declarations.groups.Tree.clauses_mut t id) k) := by
  intro v get
  obtain ⟨⟨c,back⟩,call,step⟩ := returned get
  refine thenDo c back ?_ v step
  unfold declarations.groups.Tree.clauses_mut at call
  simp only [lift,bind_ok] at call
  obtain ⟨⟨o,_⟩,_,call⟩ := returned call
  cases o with
  | none => simp at call
  | some x =>
    cases Result.ok_injective call
    exact ⟨fun _ => same⟩

local macro "tree_step" : tactic => `(tactic|
  first
  | rfl
  | assumption
  | (apply done; exact Ext.refl _)
  | apply impossible
  | (apply text_form; intro _ _)
  | (apply clauses_mut <;> [rfl; (intro _ _ _)])
  | (apply bind <;> [skip; port_arg])
  | (apply skip; port_arg)
  | (show Plain _; intro _ _ h; cases h)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

theorem push_expr {t : raw.Tree} (e : raw.Expr) (same : t.nodes.val = a)
    (known : ∀ x g, e.form = .Grace x g → ∃ d ∈ a, d.form = .Grace x g) :
    Keeps a (raw.Tree.push_expr t e) := by
  subst same
  rintro ⟨_,_⟩ call
  rw [raw.Tree.push_expr] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨fun i d read => ?_,fun d mem x g form => ?_⟩
  · change v.val[i]? = some d
    rw [Host.pushedAny push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose,
      read]
  change d ∈ v.val at mem
  rw [Host.pushedAny push] at mem
  rcases List.mem_append.mp mem with old | new
  · exact ⟨d,old,form⟩
  cases List.mem_singleton.mp new
  exact known x g form

theorem emit {t : raw.Tree} (f pos depth) (same : t.nodes.val = a) (plain : Plain f) :
    Keeps a (raw.Tree.emit t f pos depth) := by
  rw [raw.Tree.emit]
  exact push_expr _ same fun x g form => (plain x g form).elim

theorem group {t : raw.Tree} (id pos) (same : t.nodes.val = a) :
    Keeps a (raw.Tree.group t id pos) := by
  subst same
  rintro z call
  rw [raw.Tree.group] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emit _ _ _ rfl (fun _ _ h => by cases h) z call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emit _ _ _ rfl (fun _ _ h => by cases h) z call
  obtain ⟨o,_,call⟩ := returned call
  cases o
  · exact emit _ _ _ rfl (fun _ _ h => by cases h) z call
  obtain ⟨e,expr,call⟩ := returned call
  obtain ⟨⟨f,spread⟩,copy,call⟩ := returned call
  have same : f = e.form := by
    cases h : e.form <;> simp [h] at copy <;> exact copy.1.symm
  subst f
  cases spread
  case true => exact emit _ _ _ rfl (fun _ _ h => by cases h) z call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  refine push_expr _ rfl ?_ z call
  exact fun x g form => ⟨e,List.mem_of_getElem? (Blocks.read_node expr),form⟩

theorem bundle {t : raw.Tree} (same : t.nodes.val = a) : Keeps a (raw.Tree.bundle t) := by
  subst same
  rw [raw.Tree.bundle]
  repeat' tree_step

theorem body {t : raw.Tree} (output block) (same : t.nodes.val = a) :
    Keeps a (raw.Tree.body t output block) := by
  subst same
  rw [raw.Tree.body]
  repeat' first | apply bundle | tree_step

theorem rebind {t : raw.Tree} (id i b) (same : t.nodes.val = a) :
    Keeps a (raw.Tree.rebind t id i b) := by
  subst same
  rw [raw.Tree.rebind]
  repeat' tree_step

theorem push_pattern {t : raw.Tree} (id item) (same : t.nodes.val = a) :
    Keeps a (raw.Tree.push_pattern t id item) := by
  subst same
  rw [raw.Tree.push_pattern]
  repeat' tree_step

theorem parameters {t : raw.Tree} (same : t.nodes.val = a) :
    Keeps a (raw.Tree.parameters t) := by
  subst same
  rw [raw.Tree.parameters]
  repeat' tree_step

theorem put {t : raw.Tree} (b n) (same : t.nodes.val = a) : Keeps a (raw.Tree.put t b n) := by
  subst same
  rw [raw.Tree.put]
  repeat' tree_step

private theorem extend_loop («to» «from» n) :
    ∀ (t : raw.Tree) i a, t.nodes.val = a → Keeps a (raw.Tree.extend_loop t «to» «from» n i) := by
  apply raw.Tree.extend_loop.fixpoint_induct «to» «from» n
    (motive := fun loop => ∀ (t : raw.Tree) i a, t.nodes.val = a → Keeps a (loop t i))
  · frame_admissible
  intro loop ih t i a same
  subst same
  dsimp only
  repeat' first | apply ih | apply put | tree_step

theorem extend {t : raw.Tree} («to» «from») (same : t.nodes.val = a) :
    Keeps a (raw.Tree.extend t «to» «from») := by
  subst same
  rw [raw.Tree.extend]
  repeat' first | apply extend_loop | tree_step

theorem link {t : raw.Tree} (id op n) (same : t.nodes.val = a) :
    Keeps a (raw.Tree.link t id op n) := by
  subst same
  rw [raw.Tree.link]
  repeat' tree_step

theorem chain {t : raw.Tree} (same : t.nodes.val = a) : Keeps a (raw.Tree.chain t) := by
  subst same
  rw [raw.Tree.chain]
  repeat' tree_step

theorem declare {t : raw.Tree} (id d) (same : t.nodes.val = a) :
    Keeps a (raw.Tree.declare t id d) := by
  subst same
  rw [raw.Tree.declare]
  repeat' tree_step

private theorem level_loop (text numbers items count) :
    ∀ h (t : raw.Tree) i c a, t.nodes.val = a →
      Keeps a (signatures.Head.level_loop h text numbers t items count i c) := by
  apply signatures.Head.level_loop.fixpoint_induct text numbers items count
    (motive := fun loop => ∀ h (t : raw.Tree) i c a, t.nodes.val = a → Keeps a (loop h t i c))
  · frame_admissible
  intro loop ih h t i c a same
  subst same
  dsimp only
  repeat' first | apply ih | apply rebind | tree_step

theorem level {t : raw.Tree} (h text numbers items) (same : t.nodes.val = a) :
    Keeps a (signatures.Head.level h text numbers t items) := by
  subst same
  rw [signatures.Head.level]
  repeat' first | apply level_loop | tree_step

theorem signature_loop0 (v text) :
    ∀ (t : raw.Tree) h i a, t.nodes.val = a →
      Keeps a (signatures.Parser.signature_loop0 t v text h i) := by
  apply signatures.Parser.signature_loop0.fixpoint_induct v text
    (motive := fun loop => ∀ (t : raw.Tree) h i a, t.nodes.val = a → Keeps a (loop t h i))
  · frame_admissible
  intro loop ih t h i a same
  subst same
  dsimp only
  repeat' first | apply ih | apply level | tree_step

private theorem remove_loop (level) :
    ∀ (t : raw.Tree) i a, t.nodes.val = a →
      Keeps a (signatures.remove_level_meta_loop t level i) := by
  apply signatures.remove_level_meta_loop.fixpoint_induct level
    (motive := fun loop => ∀ (t : raw.Tree) i a, t.nodes.val = a → Keeps a (loop t i))
  · frame_admissible
  intro loop ih t i a same
  subst same
  dsimp only
  repeat' first | apply ih | apply rebind | tree_step

theorem signature_loop1 :
    ∀ (t : raw.Tree) j a, t.nodes.val = a → Keeps a (signatures.Parser.signature_loop1 t j) := by
  apply signatures.Parser.signature_loop1.fixpoint_induct
    (motive := fun loop => ∀ (t : raw.Tree) j a, t.nodes.val = a → Keeps a (loop t j))
  · frame_admissible
  intro loop ih t j a same
  subst same
  dsimp only
  repeat' first | apply ih | apply remove_loop | tree_step

theorem recover_targets_loop (targets count) :
    ∀ (t : raw.Tree) o b i a, t.nodes.val = a →
      Keeps a (declarations.assignments.Parser.recover_targets_loop t targets count o b i) := by
  apply declarations.assignments.Parser.recover_targets_loop.fixpoint_induct targets count
    (motive := fun loop => ∀ (t : raw.Tree) o b i a, t.nodes.val = a → Keeps a (loop t o b i))
  · frame_admissible
  intro loop ih t o b i a same
  subst same
  dsimp only
  repeat' first | apply ih | apply rebind | tree_step

theorem tildes {b} (p : Parser) (first) (same : p.tree.nodes.val = b) :
    Keeps b (grammar.Parser.tildes p first) := by
  subst same
  rintro ⟨_,q⟩ run
  have keep := Uses.Expr.tildes run
  change Ext p.tree.nodes.val q.tree.nodes.val
  rw [keep.tree]
  exact Ext.refl _

scoped macro "parse_tree" : tactic => `(tactic|
  first
  | rfl
  | assumption
  | (show Plain _; intro _ _ h; cases h)
  | apply Marks.emit
  | apply Marks.push_expr
  | apply Marks.group
  | apply Marks.bundle
  | apply Marks.body
  | apply Marks.rebind
  | apply Marks.push_pattern
  | apply Marks.parameters
  | apply Marks.put
  | apply Marks.extend
  | apply Marks.link
  | apply Marks.chain
  | apply Marks.declare
  | apply Marks.signature_loop0
  | apply Marks.signature_loop1
  | apply Marks.recover_targets_loop
  | apply Marks.tildes
  | (apply Marks.done; exact Ext.refl _)
  | (apply Marks.done; exact Saves.close ‹Saves _ _›)
  | apply Marks.impossible
  | (apply Marks.text_form; intro _ _)
  | (apply Marks.clauses_mut <;> [rfl; (intro _ _ _)])
  | (apply Marks.bind <;> [skip; port_arg])
  | (apply Marks.skip; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

end RustM4.Configured.SourceReachedSettlement.Marks
