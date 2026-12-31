import Proofs.M4.JournalOpen

/-! An open target is corrected by rebuilding its dots at the end of
the node table. Every written node keeps its address, so one final
table holds the written path and the rebuilt one. A property that
passes between a dot and its receiver passes between the two paths,
and no rebuilt dot has to be matched with the dot it replaces.

A removed Grace marker and a dropped argument list are both reported.
A clean reader excludes them, and the property then passes both ways.
After a report, a body inside dropped arguments can be out of reach. -/

namespace RustM4.SourceAdmission.SourceOpenPaths

open Aeneas.Std katlang_kernel parser.declarations ParserRoom Access.Root
open Journal (Clean stamp)

variable {p q : parser.Parser} {n i j : raw.Node} {r s u : reader.Reader} {a b c : raw.Tree}

/-- How `P` passes between a stored node and its receiver or operand. -/
private structure Rules (P : raw.Node → Prop) (a : raw.Tree) : Prop where
  dot : ∀ (k : raw.Node) e r x args fb, a.nodes.val[k.val]? = some e →
    e.form = .Dot r x args fb → P r → P k
  «only» : ∀ (k : raw.Node) e r x fb, a.nodes.val[k.val]? = some e →
    e.form = .Dot r x none fb → P k → P r
  grace : ∀ (k : raw.Node) e r marker, a.nodes.val[k.val]? = some e →
    e.form = .Grace r marker → P r → P k

/-- Every node of `a` keeps its address and contents in `b`. -/
private def Extends (a b : raw.Tree) :=
  ∀ (k : Nat) e, a.nodes.val[k]? = some e → b.nodes.val[k]? = some e

private theorem Rules.back {P : raw.Node → Prop} (rules : Rules P b) (grow : Extends a b) :
    Rules P a :=
  ⟨fun k _ _ _ _ _ get => rules.dot k _ _ _ _ _ (grow _ _ get),
   fun k _ _ _ _ get => rules.«only» k _ _ _ _ (grow _ _ get),
   fun k _ _ _ get => rules.grace k _ _ _ (grow _ _ get)⟩

/-- One part of the correction, from an expression to the expression
that replaces it. Its rules are read in the later table. -/
private structure Moves (r : reader.Reader) (a : raw.Tree) (n : raw.Node)
    (s : reader.Reader) (b : raw.Tree) (i : raw.Node) : Prop where
  clean : Clean (stamp s) → Clean (stamp r)
  grow : Extends a b
  reach : ∀ P, Rules P b → (P i → P n) ∧ (Clean (stamp s) → P n → P i)

private theorem Moves.trans (one : Moves r a n s b j) (two : Moves s b j u c i) :
    Moves r a n u c i := by
  refine ⟨one.clean ∘ two.clean,fun k e get => two.grow k e (one.grow k e get),?_⟩
  intro P rules
  have first := one.reach P (rules.back two.grow)
  have last := two.reach P rules
  exact ⟨first.1 ∘ last.1,fun ok => last.2 ok ∘ first.2 (two.clean ok)⟩

private theorem Moves.keep (clean : Clean (stamp s) → Clean (stamp r)) (grow : Extends a b) :
    Moves r a n s b n := ⟨clean,grow,fun _ _ => ⟨id,fun _ => id⟩⟩

private theorem Moves.refl : Moves r a n r a n := .keep id fun _ _ => id

/-- No reader is clean after a report. One that had already stopped
drops the report, but was not clean before it. -/
private theorem reported {reason} (run : opens.Parser.open_error p reason n = .ok q) :
    q.tree = p.tree ∧ ¬Clean (stamp q.input) := by
  rw [opens.Parser.open_error.eq_def] at run
  obtain ⟨e,_,run⟩ := returned run
  cases loc : e.span <;> rw [loc] at run <;> obtain ⟨_,report,run⟩ := returned run <;>
    cases Result.ok_injective run
  · obtain ⟨_,_,report⟩ := returned report
    exact ⟨rfl,Journal.refused report⟩
  exact ⟨rfl,Journal.refused report⟩

private theorem ungrace (run : opens.Parser.ungrace p n = .ok (i,q)) :
    Moves p.input p.tree n q.input q.tree i := by
  rw [opens.Parser.ungrace.eq_def] at run
  obtain ⟨e,get,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Grace =>
    obtain ⟨_,report,run⟩ := returned run
    cases Result.ok_injective run
    obtain ⟨same,stop⟩ := reported report
    refine ⟨fun ok => absurd ok stop,fun _ _ => by rw [same];exact id,fun P rules => ?_⟩
    rw [same] at rules
    exact ⟨rules.grace _ _ _ _ (Blocks.read_node get) form,fun ok => absurd ok stop⟩
  all_goals cases Result.ok_injective run;exact .refl

/-- The descent stores nothing. It reports each dot with arguments. -/
private theorem to_root : ∀ (p : parser.Parser) path n,
    Returns (fun out => Moves p.input p.tree n out.1 out.2.1 out.2.2.2.2.2.2.2)
      (opens.Parser.normalize_open_loop0 p path n) := by
  apply opens.Parser.normalize_open_loop0.fixpoint_induct
    (motive := fun loop => ∀ (p : parser.Parser) path n,
      Returns (fun out => Moves p.input p.tree n out.1 out.2.1 out.2.2.2.2.2.2.2) (loop p path n))
  · frame_admissible
  intro loop ih p path n out run
  dsimp only at run
  obtain ⟨e,get,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Dot receiver x args fallback =>
    obtain ⟨v,prepare,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    refine Moves.trans ?_ (ih v _ receiver out run)
    have read := Blocks.read_node get
    cases args with
    | none =>
      cases Result.ok_injective prepare
      exact ⟨id,fun _ _ => id,fun P rules => ⟨rules.dot _ _ _ _ _ _ read form,
        fun _ => rules.«only» _ _ _ _ _ read form⟩⟩
    | some args =>
      obtain ⟨same,stop⟩ := reported prepare
      refine ⟨fun ok => absurd ok stop,fun _ _ => by rw [same];exact id,fun P rules => ?_⟩
      rw [same] at rules
      exact ⟨rules.dot _ _ _ _ _ _ read form,fun ok => absurd ok stop⟩
  all_goals cases Result.ok_injective run;exact .refl

/-- The ascent appends dots without arguments. Each has the property
exactly when its receiver, the target so far, has it. A fallback is
no child here, so removing a marker from one only adds a report. -/
private theorem from_root (path) : ∀ (p : parser.Parser) n k,
    Returns (fun out => Moves p.input p.tree n out.2.input out.2.tree out.1)
      (opens.Parser.normalize_open_loop1 p path n k) := by
  apply opens.Parser.normalize_open_loop1.fixpoint_induct path
    (motive := fun loop => ∀ (p : parser.Parser) n k,
      Returns (fun out => Moves p.input p.tree n out.2.input out.2.tree out.1) (loop p n k))
  · frame_admissible
  intro loop ih p n k out run
  dsimp only at run
  split at run
  case isFalse =>
    cases Result.ok_injective run
    exact .refl
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  cases o
  · simp at run
  obtain ⟨e,_,run⟩ := returned run
  cases form : e.form <;> rw [form] at run
  case Dot =>
    obtain ⟨⟨_,v⟩,strip,run⟩ := returned run
    obtain ⟨⟨target,t⟩,emit,run⟩ := returned run
    have fallback := ungrace strip
    rw [raw.Tree.emit] at emit
    obtain ⟨step,read⟩ := Blocks.push emit
    have new : Moves v.input v.tree n v.input t target :=
      ⟨id,step.nodes,fun P rules => ⟨rules.«only» _ _ _ _ _ read rfl,
        fun _ => rules.dot _ _ _ _ _ _ read rfl⟩⟩
    exact ((Moves.keep fallback.clean fallback.grow).trans new).trans (ih _ target _ out run)
  all_goals simp at run

end SourceOpenPaths

open Aeneas.Std katlang_kernel

/-- Read `P` as reaching one raw body. What the corrected target
reaches, the written target reached. The converse needs a clean reader. -/
theorem source_open_paths {p q : parser.Parser} {n i : raw.Node}
    (call : parser.declarations.opens.Parser.normalize_open p n = .ok (i,q))
    (P : raw.Node → Prop)
    (dot : ∀ (k : raw.Node) e r x args fb, q.tree.nodes.val[k.val]? = some e →
      e.form = .Dot r x args fb → P r → P k)
    («only» : ∀ (k : raw.Node) e r x fb, q.tree.nodes.val[k.val]? = some e →
      e.form = .Dot r x none fb → P k → P r)
    (grace : ∀ (k : raw.Node) e r marker, q.tree.nodes.val[k.val]? = some e →
      e.form = .Grace r marker → P r → P k) :
    (P i → P n) ∧ (ParserRoom.Journal.Clean (ParserRoom.Journal.stamp q.input) → P n → P i) := by
  rw [parser.declarations.opens.Parser.normalize_open.eq_def] at call
  obtain ⟨⟨r,t,v,d,s,o,path,root⟩,down,call⟩ := returned call
  obtain ⟨⟨mid,u⟩,strip,call⟩ := returned call
  have first := (SourceOpenPaths.to_root p _ n _ down).trans (SourceOpenPaths.ungrace strip)
  exact (first.trans (SourceOpenPaths.from_root path u mid _ _ call)).reach P ⟨dot,«only»,grace⟩

end RustM4.SourceAdmission
