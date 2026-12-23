import Proofs.Driver.ArmFile

/-! Singleton grouping widens the recovered expression without changing a name or rewriting the child node. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {a : Point}

variable {y : Parser} {b : Point} {e : Term}

open Arena

def Grouped (r : Mask) (t : raw.Tree) (b : raw.Body) (loc : source.Span)
    (room : t.nodes.val.length < Usize.max) (e : Term) :=
  ∃ x : raw.Expr,
    raw.Tree.group t b loc = .ok (fresh t.nodes,{t with nodes := snoc t.nodes x room}) ∧
    Saved r {t with nodes := snoc t.nodes x room} (.node (fresh t.nodes)) (.term e)

variable {id : raw.Body} {loc : source.Span} {s : raw.Scope} {n : raw.Node}

theorem groupedEmission {f : raw.Form} {g : Syntax.Form} (room : t.nodes.val.length < Usize.max)
    (step : raw.Tree.group t id loc = raw.Tree.emit t f (some loc) 0#usize)
    (form : Saved r t (.form f) (.form g)) : Grouped r t id loc room (located g loc) := by
  refine ⟨⟨f,some loc,some loc,0#usize⟩,step.trans (Arena.emit _ _ _ _ room),?_⟩
  intro u hold
  exact .node (hold.nodes (newest t.nodes ⟨f,some loc,some loc,0#usize⟩ room))
    (form.grow (nodeGrowth _ room) hold)

theorem widenedTerm {x : raw.Expr} (read : Saved r t (.form x.form) (.form e.form))
    (site : location x = e.site) (g : source.Span) (regular : Syntax.isSpread e = false) :
    Redundant x.form ∧ location (widened x g) = (Syntax.widen g e).site := by
  cases e with
  | mk f loc =>
    cases x with
    | mk form s w d =>
      simp only [Syntax.Expression.form] at read
      simp only [Syntax.Expression.site] at site
      subst loc
      cases read.read <;> first | exact ⟨trivial,rfl⟩ | contradiction

theorem singleGrouped (get : t.bodies.val[id.val]? = some s)
    (os : Fragment.Fields t s.opens []) (nil : s.declarations.val = [])
    (one : Fragment.Fields t s.output [n]) (node : Saved r t (.node n) (.term e))
    (items : Saved r t (.bundle s.output) (.rows [e])) (loc : source.Span)
    (room : t.nodes.val.length < Usize.max) :
    Grouped r t id loc room (Syntax.group loc [e]) := by
  rw [Syntax.group]
  split
  next spread =>
    have shape : ∃ a b, e.form = .spread a b := by
      cases e with
      | mk f site => cases f <;> first | contradiction | exact ⟨_,_,rfl⟩
    obtain ⟨a,b,eq⟩ := shape
    obtain ⟨x,cell,_,read⟩ := node.cell
    rw [eq] at read
    apply groupedEmission (f := .Capture s.output) room _ (fun _ hold => .capture (items hold))
    have index : t.nodes.val[n.val]? = some x := by
      cases e with
      | mk f site =>
        obtain ⟨y,pos,_,_⟩ := node.unpack
        rw [Arena.expr pos] at cell
        simp at cell;subst x;exact pos
    cases x with
    | mk f loc' written d =>
      simp only at read
      cases read.read
      exact onlySpread get os nil one index loc
  next regular =>
    have normal := Bool.eq_false_iff.mpr regular
    cases e with
    | mk form site =>
      obtain ⟨x,here,pos,read⟩ := node.unpack
      obtain ⟨notSpread,eq⟩ := widenedTerm (e := .mk form site) read pos loc normal
      refine ⟨widened x loc,redundant get os nil one here notSpread loc room,?_⟩
      intro u hold
      have result := Reads.node (hold.nodes (newest t.nodes (widened x loc) room))
        (read.grow (nodeGrowth _ room) hold)
      rw [eq] at result
      exact result

end

/-! The presence of local declarations or opens takes precedence over singleton grouping. -/

section

variable {r : Mask} {t u : raw.Tree} {v : Reader}

variable {e : Term}

open Arena

variable {id : raw.Body} {s : Syntax.Scope} {scope : raw.Scope} {es : List Term}

theorem loneRow {ns : List raw.Node} (h : Saved r t (.nodes ns) (.rows [e])) :
    ∃ n, ns = [n] ∧ Saved r t (.node n) (.term e) := by
  cases h.read with
  | @rows_cons n ns' _ _ head tail =>
    cases tail
    refine ⟨n,rfl,?_⟩
    intro u hold
    cases h hold with
    | rows_cons node _ => exact node

theorem plainGrouping (get : t.bodies.val[id.val]? = some scope)
    (os : Fragment.Fields t scope.opens []) (nil : scope.declarations.val = [])
    (rows : Saved r t (.bundle scope.output) (.rows es))
    (loc : source.Span) (room : t.nodes.val.length < Usize.max) :
    Grouped r t id loc room (Syntax.group loc es) := by
  obtain ⟨_,v,out,read⟩ := sealedItems rows
  match es with
  | [] =>
    have zero := items_equal read.read
    exact groupedEmission room (noSlots get os nil ⟨v,out,List.eq_nil_of_length_eq_zero zero⟩ loc)
      (fun _ _ => .empty)
  | [e] =>
    obtain ⟨n,sole,node⟩ := loneRow read
    exact singleGrouped get os nil ⟨v,out,sole⟩ node rows loc room
  | e::f::es =>
    have size := items_equal read.read
    apply groupedEmission (f := .Capture scope.output) room _ (fun _ hold => .capture (rows hold))
    match pos : v.val with
    | [] | [_] => simp [pos] at size
    | _::_::_ => exact many get os nil ⟨v,out,pos⟩ loc

theorem groupScope (h : CompleteScope r t id s) (ordinary : braced s = false)
    (loc : source.Span) (room : t.nodes.val.length < Usize.max) :
    Grouped r t id loc room (groupTerm loc s) := by
  have body := h.saved
  cases h with
  | @closed scope os ds rows get free opens decls out =>
    obtain ⟨_,v,site,read⟩ := sealedItems opens
    have length := items_equal read.read
    have osFields : Fragment.Fields t scope.opens v.val := ⟨v,site,rfl⟩
    have eq := declsEmpty decls.read
    have block : scope.written_block = false := ordinary
    cases os with
    | nil =>
      cases ds with
      | nil =>
        have empty' : v.val = [] := List.eq_nil_of_length_eq_zero length
        rw [block,groupTerm]
        exact plainGrouping get (by rw [←empty'];exact osFields) (eq.mpr rfl) out loc room
      | cons d ds =>
        exact groupedEmission room (Arena.block get osFields (.inl (by simp [eq])) loc)
          (fun _ hold => .block (body hold))
    | cons o os =>
      exact groupedEmission room (Arena.block get osFields (.inr (by intro h;simp [h] at length)) loc)
        (fun _ hold => .block (body hold))

end

/-! Complete either a grouped expression or an explicit block at its written extent. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point}

variable {m q : Parser} {b : Point}

variable {id : raw.Body} {s : Syntax.Scope}

/-- The closing action itself has already released its closer and restored
the inherited depth. -/
theorem finishGrouping (h : Live w r p m)
    (body : CompleteScope r m.tree id s)
    (room : m.tree.nodes.val.length < Usize.max) (g : source.Span)
    (plain : braced s = false) :
    ∃ n t, raw.Tree.group m.tree id g = .ok (n,t) ∧
      ResultOf w r m p (scopeAmount s+3) 0 {m with tree := t,result := some n} p (groupTerm g s) := by
  obtain ⟨x,step,node⟩ := groupScope body plain g room
  have grow := nodeGrowth x room
  let q := {m with tree := {m.tree with nodes := Arena.snoc m.tree.nodes x room},result := some (Arena.fresh m.tree.nodes)}
  have live : Live w r p q := by
    have old := supports grow r
    refine ⟨h.toAt.change old,h.numbers,h.holes,h.assignments,h.groups,h.cert.change old rfl,?_⟩
    intro i active
    have := h.ownedSlots i active
    cases i <;> exact this
  have bound : Base m q := ⟨grow,fun _ _ h => h,fun _ _ h => h⟩
  have price : bill q p = bill m p+1 := by simp [bill,q,Arena.list];omega
  refine ⟨_,_,step,⟨live,bound,le_rfl,le_rfl,rfl,rfl⟩,⟨_,rfl,node⟩,?_⟩
  change Paid m p q p _ _
  have := groupingSize g s
  simp [Paid,bonus,price];omega

theorem finishBlock (h : Live w r p m)
    (body : CompleteScope r m.tree id s)
    (room : m.tree.nodes.val.length < Usize.max) (g : source.Span)
    (block : braced s = true) :
    ResultOf w r m p (scopeAmount s+3) 0 (yieldAt m (.Block id) g 0#usize room) p
      (groupTerm g s) := by
  have form : Saved r m.tree (.form (.Block id)) (.form (.block s)) :=
    fun _ hold => .block (body.saved hold)
  have size := blockSize g s
  have eq : groupTerm g s = located (.block s) g := by
    cases s with
    | mk os ds es b =>
      change b = true at block
      subst b
      cases os <;> cases ds <;> rfl
  rw [eq]
  refine ⟨(Trip.refl h).emitted _ _ _ _,Saved.emit form g 0#usize room,?_⟩
  simp [Paid,postedCost,bonus,size];omega

end

end RustM3.Driver
