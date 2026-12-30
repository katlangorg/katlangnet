import Proofs.M4.BundleEdits

/-! Follow a row reservation through the reader and tree projections
of the parser. A scope callback owns no additional bundle. It only
refers to a scope record that already paid for both bundles. -/

namespace RustM4.ParserRoom.Bundles

open Aeneas.Std katlang_kernel RustM3 parser Access.Root
open Targets.Pass (View)

abbrev Funded (a : raw.Tree) (s : Stack) (b : raw.Tree) (u : Stack) := Step a s b u none

theorem Step.refl (a s) : Funded a s a s := (Write.refl _).flow _

theorem Step.release {a b s u k} (h : Funded a s b u) : Step a s b u k := by
  intro xs prior
  obtain ⟨ys,final,limit⟩ := h xs prior
  refine ⟨ys,final,?_⟩
  intro i
  specialize limit i
  rw [ticket_none] at limit
  unfold ticket
  omega

theorem unused {a b j} (call : raw.Tree.bundle a = .ok (j,b)) : Fixed a b := by
  intro i
  rw [bundle call,ticket_none]
  unfold ticket
  omega

namespace Pass

variable {a : raw.Tree} {s : Stack} {α β : Type}

abbrev Spending (a : raw.Tree) (s : Stack) (key : Key) {α : Type} [View α] (m : Result α) :=
  Returns (fun p => Step a s (View.tree a p) (View.stack s p) key) m

abbrev Balanced (a : raw.Tree) (s : Stack) {α : Type} [View α] (m : Result α) :=
  Returns (fun p => Funded a s (View.tree a p) (View.stack s p)) m

theorem sequence [View α] [View β] {m : Result α} {k : α → Result β}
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

theorem discard [View β] {m : Result α} {k : α → Result β}
    (tail : ∀ u, Balanced a s (k u)) : Balanced a s (Aeneas.Std.bind m k) := by
  intro v get
  obtain ⟨u,_,step⟩ := returned get
  exact tail u v step

theorem finish [View α] (p : α) (h : Funded a s (View.tree a p) (View.stack s p)) :
    Balanced a s (.ok p) := by
  intro y get
  cases Result.ok_injective get
  exact h

theorem impossible [View α] (e) : Balanced a s ((Result.fail e : Result α)) := by
  intro y get
  simp at get

theorem onTree {m : Result raw.Tree} (h : ∀ {b}, m = .ok b → Fixed a b) :
    Balanced a s m := fun _ get => (h get).flow _

theorem newSlot {m : Result (α × raw.Tree)} (h : ∀ {i b}, m = .ok (i,b) → Fixed a b) :
    Balanced a s m := fun ⟨_,_⟩ get => (h get).flow _

theorem expr (p : Parser) (x) : Balanced p.tree p.stack (Parser.expression p x) := by
  intro q get
  rw [Parser.expression] at get
  obtain ⟨_,step,get⟩ := returned get
  cases Result.ok_injective get
  exact push _ step

theorem plan (p : Parser) (x) (empty : held (.Body x) = .none) :
    Balanced p.tree p.stack (Parser.body p x) := by
  intro q get
  rw [Parser.body] at get
  obtain ⟨_,step,get⟩ := returned get
  cases Result.ok_injective get
  have h := push p.tree step
  rw [empty] at h
  exact h

scoped macro "bundle_step" : tactic => `(tactic|
  first
  | (apply Pass.finish; exact Step.refl _ _)
  | apply Pass.impossible
  | apply Pass.expr
  | (apply Pass.plan; rfl)
  | (apply Pass.onTree; intro; intro hit; first | exact put hit | exact link hit | exact extend hit)
  | (apply Pass.newSlot; intro; intro; intro hit
     first | exact unused hit | exact chain hit
           | exact emit hit | exact group hit | exact push_expr hit)
  | (apply Pass.sequence <;> [skip; port_arg; (intros; rfl); (intros; rfl)])
  | (apply Pass.discard; port_arg)
  | split
  | simp only [Access.Placement.Pass.uncurryPair, Function.uncurry])

theorem scope (p : Parser) (id place) :
    Balanced p.tree p.stack (declarations.Parser.scope p id place) := by
  unfold declarations.Parser.scope
  repeat' bundle_step

theorem begin_block (p : Parser) (id) :
    Balanced p.tree p.stack (declarations.Parser.start_block p id) := scope _ _ _

theorem begin_group (p : Parser) (id) :
    Balanced p.tree p.stack (declarations.Parser.start_parentheses p id) := scope _ _ _

end Pass
end RustM4.ParserRoom.Bundles
