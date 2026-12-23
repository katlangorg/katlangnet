import Proofs.Driver.TermDepth
import Proofs.Driver.ArmResult

/-! Recording an open-target diagnostic chooses the exact syntax extent or the current token. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.opens

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {z : Reader}

variable {x : Pat} {i j : Nat}

variable {m q : Parser} {e : Term} {n : raw.Node} {site : Syntax.Site}

/-- Unused space for both the retained tree and the full report list. -/
def Slack (w : SourceFile) (m : Parser) (p : Point) (k : Nat) :=
  w.ds.length + bill m p + k ≤ Usize.max

theorem Slack.room (h : Slack w m p i) (le : j ≤ i) : Space w p j := by
  unfold Slack bill at h
  unfold Space;omega

theorem Slack.still (h : Slack w m p i) (le : j ≤ i) : Slack w m p j := by
  unfold Slack at *;omega

theorem Slack.after (h : Slack w m p i)
    (le : bill q a+j ≤ bill m p+i) : Slack w q a j := by
  unfold Slack at *;omega

def locAt (w : SourceFile) (p : Point) := (w.s.word p.index).span

theorem noteTarget (h : Live w r p m)
    (saved : Saved r m.tree (.node n) (.term e)) (space : Space w p)
    {why : Problem} {detail : Detail}
    (payload : Stable r m.tree (fun u => Refers u why detail))
    (usual : reserved ⟨detail,some (e.site.extent.getD (locAt w p)),.Error⟩ = false) :
    let msg : Message := ⟨detail,some (e.site.extent.getD (locAt w p)),.Error⟩
    ∃ z, (∀ t, Parser.open_error {m with stack := t} why n =
        .ok {m with input := z,stack := t}) ∧ Live w r (said p msg) {m with input := z} := by
  obtain ⟨x,hit,eq,_⟩ := saved.cell
  obtain ⟨n',run,ok⟩ := h.report space _ payload usual
  refine ⟨_,?_,h.reading ok rfl rfl⟩
  have same : x.span = e.site.extent := congrArg Syntax.Site.extent eq
  intro t
  cases site : e.site.extent <;> simp only [site,locAt,Option.getD] at run <;>
    simp [Parser.open_error,hit,same,site,Reader.here,h.current,run]

end

/-! Grace recovery returns the original receiver and accounts for its report. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {z : Reader}

variable {m : Parser} {e : Term} {f : Syntax.Form} {n target : raw.Node} {site : Syntax.Site}

structure Ungraced (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (e : Term)
    (n : raw.Node) (z : Reader) : Prop where
  active : At w r m.tree (logged p (ungrace (locAt w p) e).1) z
  saved : Saved r m.tree (.node n) (.term (ungrace (locAt w p) e).2)
  count : (ungrace (locAt w p) e).1.length ≤ 1
  price : (ungrace (locAt w p) e).1.length + amount (ungrace (locAt w p) e).2 ≤ amount e

theorem stripGrace (h : Live w r p m)
    (saved : Saved r m.tree (.node n) (.term e)) (space : Space w p) :
    ∃ target z, (∀ t, Parser.ungrace {m with stack := t} n =
      .ok (target,{m with input := z,stack := t})) ∧ Ungraced w r m p e target z := by
  obtain ⟨f,s⟩ := e
  obtain ⟨⟨form,span,written,d⟩,hit,site,read⟩ := saved.cell
  change Saved r m.tree (.form form) (.form f) at read
  cases read.read with
  | @grace next inner g _ =>
    have sub : Saved r m.tree (.node next) (.term inner) := by
      intro u hold
      cases read hold with
      | grace below => exact below
    obtain ⟨z,run,ok⟩ := noteTarget h saved space (why := .GraceOpen)
      (fun _ _ => .plain (p := .GraceOpen) trivial) rfl
    refine ⟨next,z,?_,?_,sub,le_rfl,?_⟩
    · intro t;simp [Parser.ungrace,hit,run]
    · exact ok.toAt
    change 1 + amount inner ≤ amount (.mk (.grace inner g.prefix.val g.suffix.val) s)
    rw [termAmount]
    simp [beneath,bulk_cons,bulk_nil,amount]
  | _ =>
    refine ⟨n,m.input,?_,?_,saved,Nat.zero_le _,?_⟩
    · intro t;simp [Parser.ungrace,hit]
    · simpa [ungrace,Syntax.Expression.form,logged] using h.toAt
    simp [ungrace,Syntax.Expression.form]

end

/-! Rebuilding an argumentless member path preserves the original member and both extents. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point}

variable {x : Pat}

variable {m q : Parser} {e b : Term} {n : raw.Node} {loc id : source.Span} {site : Syntax.Site}

variable {args : Option (List Term)} {recv fb : raw.Node} {arg : Option raw.Bundle} {d : Usize}

theorem dotParts (h : Saved r t (.node n) (.term (.mk (.dot e id args b) site))) :
    ∃ recv arg fb span written d,
      raw.Tree.expr t n = .ok ⟨.Dot recv id arg fb,span,written,d⟩ ∧
      site = ⟨span,written,d.val⟩ ∧ arg.isSome = args.isSome ∧
      Saved r t (.node recv) (.term e) ∧ Saved r t (.node fb) (.term b) := by
  obtain ⟨⟨form,span,written,d⟩,hit,site,read⟩ := h.unpack
  dsimp only at read
  cases read.read with
  | @dot recv _ arg fb _ _ _ a opt _ =>
    refine ⟨recv,arg,fb,span,written,d,Arena.expr hit,site.symm,?_,?_,?_⟩
    · cases opt <;> rfl
    · intro u hold
      cases read hold with
      | dot x _ _ => exact x
    intro u hold
    cases read hold with
    | dot _ _ x => exact x

def savedDot (m : Parser) (recv : raw.Node) (id : source.Span) (fb : raw.Node)
    (loc : Option source.Span) (d : Usize) (room : m.tree.nodes.val.length < Usize.max) : Parser :=
  {m with tree := {m.tree with
    nodes := Arena.snoc m.tree.nodes ⟨.Dot recv id none fb,loc,loc,d⟩ room}}

theorem saveDot (h : Live w r p m)
    (receiver : Saved r m.tree (.node recv) (.term e))
    (fallback : Saved r m.tree (.node fb) (.term b))
    (id : source.Span) (loc : Option source.Span) (d : Usize)
    (room : m.tree.nodes.val.length < Usize.max) :
    let q := savedDot m recv id fb loc d room
    Live w r p q ∧ Base m q ∧ bill q p = bill m p+1 ∧
    Saved r q.tree (.node (Arena.fresh m.tree.nodes)) (.term (.mk (.dot e id none b) ⟨loc,loc,d.val⟩)) := by
  let x : raw.Expr := ⟨.Dot recv id none fb,loc,loc,d⟩
  have grown := nodeGrowth x room
  have keep := supports grown r
  refine ⟨h.transport keep (Preserves.refl _ _) rfl ?_,
    ⟨grown,fun _ _ h => h,fun _ _ h => h⟩,?_,?_⟩
  · intro k active
    have old := h.ownedSlots k active
    cases k <;> exact old
  · simp [savedDot,bill,Arena.list];omega
  intro u hold
  exact .node (hold.nodes (Arena.newest m.tree.nodes x room))
    (.dot (receiver.grow grown hold) .absent (fallback.grow grown hold))

end

/-! A paired invariant for the descending and returning traversals of the same path. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point} {v z : Reader}

variable {m q : Parser} {e : Term} {f : Syntax.Form} {es : List Term} {n target : raw.Node}
  {path : Vec raw.Node} {site : Syntax.Site}

variable {args : Option (List Term)} {recv fb : raw.Node} {span written : Option source.Span}
  {d : Usize} {future : Vec raw.Node}

def advancePath (m : Parser) (path : Vec raw.Node) (n : raw.Node) :
    Result (raw.Node × Parser) := do
  let (r,t,v,d,s,o,trail,root) ← Parser.normalize_open_loop0 m path n
  let (target,q) ← Parser.ungrace ⟨r,t,v,d,s,o⟩ root
  Parser.normalize_open_loop1 q trail target (Arena.fresh trail)

/-- A traversal of the outer dot edges pays for each rebuilt dot and
at most one call error per edge. An erased Grace node pays for its
report. The prefix of the caller's traversal is preserved. -/
structure Simplified (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (path : Vec raw.Node)
    (n : raw.Node) (es : List Message × Term)
    (q : Parser) (target : raw.Node) (future : Vec raw.Node) : Prop
    extends Live w r (logged p es.1) q where
  toBase : Base m q
  saved : Saved r q.tree (.node target) (.term es.2)
  earlier : Includes path future
  run : ∀ stack, advancePath {m with stack := stack} path n =
    Parser.normalize_open_loop1 {q with stack := stack} future target (Arena.fresh path)

def Reduced (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (path : Vec raw.Node)
    (n : raw.Node) (e : Term) :=
  let pair := normalized (locAt w p) e
  ∃ q target future, Simplified w r m p path n pair q target future ∧
    bill q (logged p pair.1) + amount pair.2 ≤ bill m p + amount e + 2 * dotSteps e

theorem reachedBase (h : Live w r p m)
    (saved : Saved r m.tree (.node n) (.term e))
    (end' : ∀ stack, Parser.normalize_open_loop0 {m with stack := stack} path n =
      .ok (m.input,m.tree,m.numbers,m.declarations,stack,m.result,path,n))
    (base : normalized (locAt w p) e = ungrace (locAt w p) e) (space : Space w p) :
    Reduced w r m p path n e := by
  obtain ⟨next,z,run,ok⟩ := stripGrace h saved space
  unfold Reduced
  rw [base]
  refine ⟨{m with input := z},next,path,⟨h.reading ok.active rfl rfl,
    {(Base.refl m) with },ok.saved,fun _ _ h => h,?_⟩,?_⟩
  · intro stack
    simp [advancePath,end',run]
  have pay := ok.price
  simp only [bill,logged,List.length_append]
  omega

theorem nonDot (h : Live w r p m)
    (saved : Saved r m.tree (.node n) (.term (.mk f site)))
    (ne : ∀ recv s args fb, f ≠ .dot recv s args fb)
    (space : Space w p) : Reduced w r m p path n (.mk f site) := by
  apply reachedBase h saved _ _ space
  · intro stack
    obtain ⟨⟨form,span,written,d⟩,hit,_,read⟩ := saved.cell
    dsimp only at read
    rw [Parser.normalize_open_loop0,hit,bind_ok]
    cases read.read <;> first | rfl | exact (ne _ _ _ _ rfl).elim
  cases f <;> first | rfl | exact (ne _ _ _ _ rfl).elim

end

end RustM3.Driver
