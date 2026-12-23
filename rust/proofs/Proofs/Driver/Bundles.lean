import Proofs.Driver.Operators
import Proofs.Driver.PatternValues
import Proofs.Driver.OpenSlots
import Proofs.Driver.ArmFile

/-! Each taken postfix consumes its own marker before repeating. The caller retains its continuation. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {w : SourceFile} {r : Mask} {p a : Point} {v : Reader}

variable {m q y : Parser} {xs : List Action} {b : Point} {e : Term}

abbrev post : Action := .Expr .Postfix

abbrev Suffix (w : SourceFile) (r : Mask) (m : Parser) (p : Point) (xs : List Action)
    (e : Term) (op : Judgement Term) :=
  Runs w m p (post :: xs) op (post :: xs) (Advanced w r m p (amount e+10) 500)

theorem repeatPost {i : Nat} {rule : Judgement Term}
    (rec' : Postfix w (i+1)) (lo : i ≤ positionOf p)
    (budget : Allows w m p xs (amount e+12)) (first : Suffix w r m p xs e rule) :
    Runs w m p (post::xs) (rule >>= fun value => part (.postfix value)) xs
      (ResultOf w r m p (amount e+12) 400) := by
  apply first.seq
  intro q a x got
  have next : Allows w q a xs (amount x+12) := by
    apply got.allow budget
    rw [bonus,ite_eq_left got.moved];omega
  have cont := rec' (toNext lo got.moved) got.toLive got.placed next
  apply cont.map
  intro y b e done
  refine ⟨got.toTrip.trans done.toTrip,done.placed,?_⟩
  apply got.credit.trans done.paid got.forward done.forward
  unfold bonus;split_ifs <;> omega

theorem suffixKept (h : Live w r p m)
    (left : Ready r m e) (g : At w r m.tree a v) (ends : Ends p a)
    (strict : positionOf p < positionOf a) :
    Advanced w r m p (amount e+10) 500 {m with input := v} a e := by
  have trip := Trip.fromReader h g ends
  refine ⟨⟨trip,left,?_⟩,strict⟩
  rw [bonus,ite_eq_left strict]
  apply trip.incurs strict
  have cost := ends.cost
  simp only [bill,ends.holes,ends.assignments];omega

theorem suffixPaid (h : Live w r p m) (k : (w.s.word p.index).kind ≠ .EndOfFile) {x : Term} {fee : Nat}
    (g : ResultOf w r (Machine.take m (w.s.word p.index)) (advancePoint w p) (amount e+fee) 0 q a x)
    (low : fee ≤ 260) : Advanced w r m p (amount e+10) 500 q a x := by
  have trip := fromWord h k
  have adv : positionOf p < positionOf (advancePoint w p) := by rw [progression k];omega
  have forward := adv.trans_le g.forward
  refine ⟨⟨trip.trans g.toTrip,g.placed,?_⟩,forward⟩
  have used : Paid m p _ _ (amount e+10) (amount e+fee+500) :=
    trip.incurs adv (by change bill m p + _ ≤ _;omega)
  apply used.trans g.paid adv.le g.forward
  rw [bonus,ite_eq_left forward];omega

end

/-! Construct a one-element selector or single recovered argument and preserve the original reader context. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p a : Point} {v : Reader}

variable {m : Parser} {xs : List Action} {e : Term}

theorem oneItem {n : raw.Node} (h : Live w r p m)
    (room : m.tree.bundles.val.length < Usize.max) (node : Saved r m.tree (.node n) (.term e)) :
    ∃ i u t, raw.Tree.bundle m.tree = .ok (i,u) ∧ raw.Tree.put u i n = .ok t ∧
      Live w r p {m with tree := t} ∧ Base m {m with tree := t} ∧
      Saved r t (.bundle i) (.rows [e]) ∧ bill {m with tree := t} p = bill m p+1 ∧
      t.nodes = m.tree.nodes := by
  obtain ⟨after,base,fresh,empty,price⟩ := openItems h room
  have large := platform
  obtain ⟨t,put,live,_,bound,items,cost,nodes⟩ := extendItems after base fresh (.inr rfl) empty
    (by simp [totalAmount];omega) ((node.openFresh fresh).grow base.toExtends)
  exact ⟨_,_,t,Arena.bundle _ room,put,live.close,bound,
    items.seal (fun active => fresh (h.ownedSlots _ active)),cost.trans price,nodes⟩

theorem Allows.bundles {fee : Nat} (h : Allows w m p xs fee) (price : 0 < fee) :
    m.tree.bundles.val.length < Usize.max := by unfold Allows bill at h;omega

theorem sealBase {n : raw.Node} (h : Live w r p m) (node : Saved r m.tree (.node n) (.term e))
    (picked : At w r m.tree a v) (ends : Ends p a) :
    ResultOf w r m p (amount e+1) 0 {m with input := v,result := some n} a e := by
  have trip := Trip.fromReader h picked ends
  refine ⟨⟨{trip.toLive with },{trip.toBase with },trip.progress,trip.filled,trip.opensBack,trip.depthBack⟩,
    ⟨n,rfl,node⟩,?_⟩
  have bound := ends.cost
  simp [Paid,bill,bonus,ends.holes,ends.assignments];omega

end

/-! An argument enclosure with declarations or an explicit block supplies exactly one written slot. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {v : Reader}

variable {m q : Parser} {b : Point}

structure Packed (r : Mask) (m : Parser) (p : Point) (es : List Term)
    (id : raw.Bundle) (u : raw.Tree) (w : SourceFile) : Prop where
  live : Live w r p {m with tree := u}
  big : Base m {m with tree := u}
  read : Saved r u (.bundle id) (.rows es)
  nodes : u.nodes.val.length ≤ m.tree.nodes.val.length+1
  bundles : u.bundles.val.length ≤ m.tree.bundles.val.length+1
  price : bill {m with tree := u} p ≤ bill m p+2

def makeBlock (t : raw.Tree) (b : raw.Body) (g : source.Span) : Result (raw.Tree × raw.Bundle) := do
  let (n,u) ← raw.Tree.emit t (.Block b) (some g) 0#usize
  let (i,v) ← raw.Tree.bundle u
  let full ← raw.Tree.put v i n
  Result.ok (full,i)

theorem packBlock {s : Syntax.Scope} {id : raw.Body} (h : Live w r p m)
    (body : CompleteScope r m.tree id s)
    (nodes : m.tree.nodes.val.length < Usize.max) (room : m.tree.bundles.val.length < Usize.max)
    (g : source.Span) :
    ∃ b t, makeBlock m.tree id g = .ok (t,b) ∧
      Packed r m p [located (.block s) g] b t w := by
  let q := yieldAt m (.Block id) g 0#usize nodes
  have next : Live w r p q := h.emit _ _ _ _
  have form : Saved r m.tree (.form (.Block id)) (.form (.block s)) :=
    fun _ hold => .block (body.saved hold)
  obtain ⟨n,current,node⟩ := Saved.emit (m := m) form g 0#usize nodes
  cases current
  obtain ⟨b,v,t,alloc,put,ok,base,sealed,price,same⟩ := oneItem next room node
  have bound : t.bundles.val.length = q.tree.bundles.val.length+1 := by
    rw [Arena.bundle q.tree room] at alloc
    simp at alloc
    obtain ⟨rfl,rfl⟩ := alloc
    rw [Arena.put (Arena.newest _ _ room) _ (by have := platform;simp [alloc.vec.Vec.new];omega)] at put
    simp at put
    rw [←put]
    simp [write_val]
    exact (congrArg List.length (Arena.list q.tree.bundles (alloc.vec.Vec.new raw.Node) room)).trans (by simp)
  have result : Live w r p {m with tree := t} := {ok with }
  refine ⟨b,t,?_,result,{(posted _ _ _ nodes).trans base with },sealed,?_,bound.le,?_⟩
  · rw [makeBlock,Arena.emit _ _ _ _ nodes,bind_ok]
    change (do let (i,u) ← raw.Tree.bundle q.tree
               let t ← raw.Tree.put u i (Arena.fresh m.tree.nodes)
               Result.ok (t,i)) = _
    simp [alloc,put]
  · rw [same];simp [q,yieldAt,Arena.list]
  unfold q at price
  rw [postedCost] at price
  exact price.le

end

/-! Parenthesized call arguments reuse the output bundle exactly for a body without declarations or opens. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v : Reader}

variable {m : Parser} {b : Point}

variable {id : raw.Body} {s : Syntax.Scope}

def makeArgs (t : raw.Tree) (b : raw.Body) (g : source.Span) : Result (raw.Tree × raw.Bundle) := do
  let nested ← raw.Tree.declares t b
  if nested then makeBlock t b g
  else
    let a ← raw.Tree.scope t b
    Result.ok (t,a.output)

def pack (block : Bool) (t : raw.Tree) (id : raw.Body) (g : source.Span) :=
  if block then makeBlock t id g else makeArgs t id g

theorem packItems (h : Live w r p m)
    (body : CompleteScope r m.tree id s)
    (nodes : m.tree.nodes.val.length < Usize.max) (room : m.tree.bundles.val.length < Usize.max)
    (g : source.Span) :
    ∃ b t, pack (braced s) m.tree id g = .ok (t,b) ∧
      Packed r m p (groupItems g s) b t w := by
  obtain ⟨b,t,wrap,full⟩ := packBlock h body nodes room g
  by_cases block : braced s = true
  · have eq : groupItems g s = [located (.block s) g] := by
      cases s with
      | mk os ds es x =>
        change x = true at block
        subst x
        cases os <;> cases ds <;> rfl
    rw [eq]
    exact ⟨b,t,by simp [pack,block,wrap],full⟩
  cases body with
  | @closed scope os ds es get _ opens declarations rows =>
    have plain : scope.written_block = false := Bool.eq_false_iff.mpr block
    obtain ⟨_,v,site,read⟩ := sealedItems opens
    have length := items_equal read.read
    have osFields : Fragment.Fields m.tree scope.opens v.val := ⟨v,site,rfl⟩
    have eq := declsEmpty declarations.read
    have check := Arena.declaration get osFields
    have mark : v.val.isEmpty = os.isEmpty := by
      rw [Bool.eq_iff_iff];simp [←List.length_eq_zero_iff,length]
    have members : scope.declarations.val.isEmpty = ds.isEmpty := by
      rw [Bool.eq_iff_iff]; simp [eq]
    rw [mark,members] at check
    cases os with
    | nil =>
      cases ds with
      | nil =>
        rw [plain,groupItems]
        exact ⟨scope.output,m.tree,by simp [pack,braced,makeArgs,check,Arena.scope get],
          {h with },{(Base.refl m) with },rows,Nat.le_succ _,Nat.le_succ _,Nat.le_add_right _ _⟩
      | cons d ds => exact ⟨b,t,by simp [pack,braced,plain,makeArgs,check,wrap],full⟩
    | cons o os => exact ⟨b,t,by simp [pack,braced,plain,makeArgs,check,wrap],full⟩

end

end RustM3.Driver
