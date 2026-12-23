import Proofs.Driver.ArmFile
import Proofs.OpenFrame
import Proofs.Driver.PatternValues
import Proofs.Driver.Declarations
import Proofs.Driver.Publication

/-! A delimited scope receives fresh slots and a fresh name table. The result owns every completed part of the scope. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v z : Reader}

variable {m q y : Parser} {xs ys : List Action}

def place (block : Bool) : Grammar.Place := if block then .braces else .parenthesis
def context (block : Bool) : parser.declarations.Place := if block then .Block else .Parentheses

structure Scoped (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (block : Bool)
    (q : Parser) (a : Point) (body : Syntax.Scope) : Prop extends Trip w r m p q a where
  result : CompleteScope r q.tree (Arena.fresh m.tree.bodies) body
  written : braced body = block
  paid : Paid m p q a 220 (scopeAmount body)

def Scopes (w : SourceFile) (i : Nat) :=
  ∀ ⦃r p m xs block⦄, i ≤ positionOf p → Live w r p m →
    Allows w m p xs 220 → ∀ room : Machine.Space m,
    Runs w (inside m m.input block room) p
      (.Body (.Scope (localScope m (context block)))::xs)
      (part (.scope (place block) {})) xs (Scoped w r m p block)

theorem Allows.container {fee : Nat} (h : Allows w m p xs fee) (price : 2 ≤ fee) :
    Machine.Space m := by
  unfold Allows bill at h
  constructor <;> omega

def parenOrBrace (block : Bool) : recovery.End :=
  if block then .Brace else .Paren

def afterScope (m : Parser) (what : Delimited) (xs : List Action) :=
  Action.Expr (.Body what (Arena.fresh m.tree.bodies) m.input.at) :: xs

theorem readScope {i : Nat} {start : Parser} {frame : Action} {block : Bool}
    {what : Delimited} {k : Usize} {u : Reader} {op : Token}
    (scopes : Scopes w i) (lo : i ≤ positionOf p)
    (h : Live w r p {m with input := v}) (budget : Allows w m p ys 223)
    (live : start.input.stopped = false)
    (entry : Invokes w start frame xs m ys (fun y => Parser.delimited y what))
    (move : Reader.advance m.input = .ok (op,u))
    (weight : expression.delimiter what = .ok (parenOrBrace block,k))
    (begin' : Reader.begin u (parenOrBrace block) k = .ok (true,v)) :
    Runs w start p (frame::xs) (part (.scope (place block) {})) (afterScope m what ys)
      (Scoped w r {m with input := v} p block) := by
  have room := budget.container (by decide)
  have size := budget.slots (k := 2) (by decide)
  have ready : Allows w {m with input := v} p (afterScope m what ys) 220 := by
    change Allows w m p (afterScope m what ys) 220
    apply budget.small; simp [afterScope]
  apply (scopes (block := block) lo h ready ⟨room.bundles,room.scope,room.table⟩).earlier
  apply entry.step live
  intro s rest
  let id := Arena.fresh m.tree.bodies
  obtain ⟨z,put,stack⟩ := Machine.push rest (.Expr (.Body what id m.input.at)) (by omega)
  let q := {m with input := v,tree := container m room block,stack := z}
  obtain ⟨t,code,next⟩ := Machine.scope (m := q) stack id (context block) room.table (by simp;omega)
  obtain ⟨alloc,make⟩ := allocate m room block
  refine ⟨t,next,?_⟩
  dsimp only [q,id] at code put
  cases block <;> simp [parenOrBrace,context] at weight begin' code
  · simp [Parser.delimited,move,weight,begin',alloc,make,Parser.expression,put,
      declarations.Parser.start_parentheses,code,inside];rfl
  simp [Parser.delimited,move,weight,begin',alloc,make,Parser.expression,put,
    declarations.Parser.start_block,code,inside];rfl

end

/-! The enclosing scope protects its own body, two distinct bundles, and all unfinished groups. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {z : Reader}

variable {i : Nat}

/-- The state before the enclosing production allocated this scope.
A file starts from the empty arena. -/
structure Zone where
  outer : Mask
  parent : Parser
  place : Grammar.Place
  opens : raw.Bundle
  active : ∀ k, outer k → existsAt parent.tree k
  earlier : parent.declarations.families.val.length = parent.tree.groups.val.length
  next : opens.val = parent.tree.bundles.val.length+1

def Zone.body (z : Zone) := Arena.fresh z.parent.tree.bodies
def Zone.rows (z : Zone) := Arena.fresh z.parent.tree.bundles
def Zone.table (z : Zone) := Arena.fresh z.parent.declarations.tables
def Zone.kind (z : Zone) : parser.declarations.Place := match z.place with
  | .file => .Root
  | .braces => .Block
  | .parenthesis => .Parentheses
def Zone.block (z : Zone) : Bool := z.place matches .braces

def Zone.frame (z : Zone) (items : Items) : ScopeState :=
  ⟨z.body,z.table,z.kind,items.seen,items.opened⟩

def Zone.activeMask (z : Zone) (ids : List raw.Group) (k : Slot) : Prop :=
  z.outer k ∨ k = .body z.body ∨ k = .items z.rows ∨ k = .items z.opens ∨
    ∃ i ∈ ids, k = .group i

def Zone.localGroups (z : Zone) (ids : List raw.Group) :=
  ∀ i ∈ ids, z.parent.tree.groups.val.length ≤ i.val

variable {idx : Usize} {ids : List raw.Group} {items : Items}

theorem Zone.different (z : Zone) : z.rows ≠ z.opens := by
  simp [Zone.rows,Arena.index,z.next]

theorem Zone.parentFree (z : Zone) :
    ¬z.outer (.body z.body) ∧ ¬z.outer (.items z.rows) ∧ ¬z.outer (.items z.opens) := by
  have act := z.active
  refine ⟨?_,?_,?_⟩ <;> intro hit <;>
    have h := act _ hit <;>
    simp [existsAt,Zone.body,Zone.rows,Arena.index,z.next] at h

theorem Zone.join (z : Zone) (ids : List raw.Group) (idx : raw.Group) :
    z.activeMask (ids++[idx]) = protect (z.activeMask ids) (.group idx) := by
  funext k
  simp [Zone.activeMask,protect,or_assoc]

theorem Zone.remove (z : Zone) (ids : List raw.Group) (idx : raw.Group) :
    z.activeMask (idx::ids) = protect (z.activeMask ids) (.group idx) := by
  funext k
  simp [Zone.activeMask,protect,or_comm,or_left_comm]

theorem Zone.inScope (z : Zone) (mem : idx ∈ ids) : z.activeMask ids (.group idx) :=
  .inr (.inr (.inr (.inr ⟨_,mem,rfl⟩)))

theorem Zone.retire (z : Zone) (fresh : z.parent.tree.groups.val.length ≤ idx.val)
    (miss : idx ∉ ids) : ¬z.activeMask ids (.group idx) := by
  have unused : ¬z.outer (.group idx) := fun h => (Nat.not_lt.mpr fresh) (z.active _ h)
  simp [Zone.activeMask,unused,miss]

end

/-! Each active scope owns its own declarations, name table, output and open bundles. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v : Reader}

variable {s : Source} {gs : List Group} {ids : List raw.Group} {names : ByName} {m : Parser}
  {ds : List Syntax.Declaration} {zone : Zone} {items : Items}

variable {st : Table} {os es : List Term}

/-- Separate the writable header and declaration vector from the two
writable bundles. A slot never needs to mutate an existing expression. -/
structure Members (zone : Zone) (r : Mask) (t : raw.Tree) (ds : List Syntax.Declaration) : Prop where
  located : ∃ v, t.bodies.val[zone.body.val]? = some v ∧
    v.opens = zone.opens ∧ v.output = zone.rows ∧ v.written_block = zone.block ∧
    Saved r t (.declarations v.declarations.val) (.declarations ds)

structure LinesAt (zone : Zone) (r : Mask) (t : raw.Tree) (os es : List Term)
    (ds : List Syntax.Declaration) : Prop where
  members : Members zone r t ds
  opened : WrittenItems r t zone.opens os
  written : WrittenItems r t zone.rows es

def PendingGroups (s : Source) (r : Mask) (m : Parser)
    (ids : List raw.Group) (gs : List Group) :=
  List.Forall₂ (Joined s r m) ids gs

structure Work (w : SourceFile) (zone : Zone) (m : Parser) (ids : List raw.Group)
    (gs : List Group) (os es : List Term) (ds : List Syntax.Declaration) : Prop
    extends Base zone.parent m, LinesAt zone (zone.activeMask ids) m.tree os es ds where
  fresh : zone.localGroups ids
  distinct : ids.Nodup
  pending : PendingGroups w.s (zone.activeMask ids) m ids gs

def limitFor (ds : List Syntax.Declaration) (gs : List Group) :=
  declaredUnits ds + familyUnits gs

structure State (w : SourceFile) (zone : Zone) (m : Parser) (items : Items)
    (ids : List raw.Group) (names : ByName) : Prop
    extends Work w zone m ids items.groups items.opens items.rows items.declarations where
  aligned : Lineup w.s ids items.groups names
  activeTable : ∃ st, m.declarations.tables.val[zone.table.val]? = some st ∧
    st.order.val = ids ∧ Registry st (properties w.s items.declarations) names
      (limitFor items.declarations items.groups)

def OnRow (w : SourceFile) (zone : Zone) (m : Parser) (p : Point) (items : Items) :=
  ∃ ids names, State w zone m items ids names ∧ Live w (zone.activeMask ids) p m

end

/-! Unchanged headers remain valid as adjacent scope slots are filled. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {r : Mask} {t u : raw.Tree}

variable {x : Pat}

variable {more : List Group} {b : Syntax.Arm} {mask : Mask} {ds : List Syntax.Declaration}
  {zone : Zone} {xs : List Action}

variable {os es : List Term}

theorem Members.weaken (h : Members zone r t ds) (keep : Holds t r u)
    (safe : Preserves r t mask)
    (same : ∀ x, t.bodies.val[zone.body.val]? = some x → u.bodies.val[zone.body.val]? = some x) :
    Members zone mask u ds := by
  obtain ⟨x,hit,opens,output,b,read⟩ := h.located
  exact ⟨x,same x hit,opens,output,b,read.weaken keep safe⟩

theorem WrittenItems.weaken {id : raw.Bundle} (h : WrittenItems r t id es) (keep : Holds t r u)
    (safe : Preserves r t mask)
    (same : ∀ x, t.bundles.val[id.val]? = some x → u.bundles.val[id.val]? = some x) :
    WrittenItems mask u id es := by
  obtain ⟨x,hit,read⟩ := h
  exact ⟨x,same x hit,read.weaken keep safe⟩

theorem LinesAt.weaken (h : LinesAt zone r t os es ds)
    (keep : Holds t r u) (safe : Preserves r t mask)
    (body : ∀ x, t.bodies.val[zone.body.val]? = some x → u.bodies.val[zone.body.val]? = some x)
    (opens : ∀ x, t.bundles.val[zone.opens.val]? = some x → u.bundles.val[zone.opens.val]? = some x)
    (rows : ∀ x, t.bundles.val[zone.rows.val]? = some x → u.bundles.val[zone.rows.val]? = some x) :
    LinesAt zone mask u os es ds :=
  ⟨h.members.weaken keep safe body,h.opened.weaken keep safe opens,h.written.weaken keep safe rows⟩

theorem LinesAt.grow (h : LinesAt zone r t os es ds)
    (big : Extends t u) : LinesAt zone r u os es ds :=
  h.weaken (supports big _) (Preserves.refl _ _) (fun _ x => big.bodies x)
    (fun _ x => big.bundles x) (fun _ x => big.bundles x)

theorem declsCount {xs} (h : Reads t (.declarations xs) (.declarations ds)) :
    xs.length = ds.length := by
  induction xs generalizing ds with
  | nil => cases h;rfl
  | cons _ xs ih =>
    cases h with
    | decls_cons _ more => rw [List.length_cons,List.length_cons,ih more]

end

end RustM3.Driver
