import Proofs.Driver.Bundles
import Proofs.Driver.ScopeState
import Proofs.Projection.Terms
import Proofs.Driver.ArmFile

/-! Connect the packer to both generated call completions without moving the callee or the receiver. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar Machine expression grammar

section

variable {t u : raw.Tree} {a : Point} {v : Reader}

variable {m y : Parser} {b : Point}

def enclosureKind (block : Bool) (supply : Supply) : Delimited :=
  if block then .Trailing supply else .Arguments supply

theorem packedCall {supply : Supply} {id : raw.Body} {arg : raw.Bundle} {a : Usize}
    {block : Bool} {g : source.Span} {op : Token} {k : Usize} {u : raw.Tree}
    (weight : expression.delimiter (enclosureKind block supply) = .ok (parenOrBrace block,k))
    (end' : Reader.finish m.input (parenOrBrace block) k = .ok v)
    (open' : layout.Tape.at v.tape a = .ok op)
    (loc : Reader.from v op.span = .ok g)
    (result : pack block m.tree id g = .ok (u,arg)) :
    Parser.close_body m (enclosureKind block supply) id a =
      Parser.complete_call {m with input := v,tree := u} supply (some arg) op.span := by
  simp [Parser.close_body,weight,end',open',loc]
  cases block <;> simp only [enclosureKind,pack,Bool.false_eq_true,ite_true,ite_false] at result ⊢
  · unfold makeArgs at result
    obtain ⟨b,get,rest⟩ := Projection.bind_value result
    simp only [get,bind_ok]
    change (Aeneas.Std.bind (if b then makeBlock m.tree id g else
      (do let s ← raw.Tree.scope m.tree id; Result.ok (m.tree,s.output))) _) = _
    rw [rest,bind_ok];rfl
  unfold makeBlock at result
  obtain ⟨⟨n,t⟩,emitted,rest⟩ := Projection.bind_value result
  obtain ⟨⟨i,x⟩,bundle,more⟩ := Projection.bind_value rest
  obtain ⟨y,put,done⟩ := Projection.bind_value more
  simp at done
  obtain ⟨rfl,rfl⟩ := done
  simp [emitted,bundle,put]

end

/-! A call carries either its original callee or the receiver, spelling and fallback of a parsed member. -/

section

variable {r : Mask} {t u : raw.Tree} {a : Point}

variable {b : Point} {e : Term}

def dotForm (e : Term) (id : source.Span) (f : Term) (args : Option (List Term)) :=
  (Syntax.dot e.site e id args f).form

inductive Dotted (r : Mask) (t : raw.Tree) (e : Term) (id : source.Span) (f : Term)
    (dot : source.Span) : Supply → Prop where
  | ordinary {n k} : Saved r t (.node n) (.term e) → Saved r t (.node k) (.term f) →
      Syntax.isSpread e = false → Dotted r t e id f dot (.Member n id k dot)
  | spread {n k} : Saved r t (.node n) (.term e) → Saved r t (.node k) (.term f) →
      Syntax.isSpread e = true → Dotted r t e id f dot (.SpreadReceiver n k dot)

inductive Calling (r : Mask) (t : raw.Tree) (e : Term) : Supply →
    (source.Span → source.Span) → (List Term → Syntax.Form) → Nat → Prop where
  | callee {n} : Saved r t (.node n) (.term e) → Calling r t e (.Call n) id (.call e) 0
  | member {id f dot supply} : Dotted r t e id f dot supply →
      Calling r t e supply (fun _ => dot) (fun es => dotForm e id f (some es)) (amount f)

variable {id dot : source.Span} {cost : Nat} {f : Term} {supply : Supply}
  {loc : source.Span → source.Span} {g : List Term → Syntax.Form}

theorem Dotted.grow (h : Dotted r t e id f dot supply)
    (big : Extends t u) : Dotted r u e id f dot supply := by
  cases h with
  | ordinary a b k => exact .ordinary (a.grow big) (b.grow big) k
  | spread a b k => exact .spread (a.grow big) (b.grow big) k

theorem Calling.grow (h : Calling r t e supply loc g cost)
    (big : Extends t u) : Calling r u e supply loc g cost := by
  cases h with
  | callee x => exact .callee (x.grow big)
  | member x => exact .member (x.grow big)

def optionalCost (items : Option (List Term)) := amounts (items.getD [])

theorem dotCost (e : Term) (id : source.Span) (f : Term) (items : Option (List Term)) :
    bulk (beneath (dotForm e id f items)) = amount e + amount f + optionalCost items := by
  cases k : Syntax.isSpread e <;> cases items <;>
    simp [dotForm,Syntax.dot,k,Syntax.Expression.form,optionalCost,amounts,amount,beneath,terms,
      bulk_nil,bulk_cons] <;> omega

end

/-! The regular call and the ordinary member preserve separate written argument lists. -/

section

variable {w : SourceFile} {r : Mask} {u : raw.Tree} {p : Point}

variable {m y : Parser} {e : Term}

variable {id dot : source.Span} {f : Term} {g : List Term → Syntax.Form}
  {arg : Option raw.Bundle} {items : Option (List Term)} {n k : raw.Node}

abbrev toMember (w : SourceFile) (e : Term) (id : source.Span) (f : Term)
    (dot : source.Span) (items : Option (List Term)) :=
  Grammar.chained w.s (dotForm e id f items) e e.site.depth dot

theorem regularDot (h : Live w r p m)
    (room : m.tree.nodes.val.length < Usize.max) (space : Space w p)
    (left : Saved r m.tree (.node n) (.term e)) (fallback : Saved r m.tree (.node k) (.term f))
    (ok : Syntax.isSpread e = false) (args : Saved r m.tree (.optional arg) (.optional items))
    (id dot op : source.Span) :
    Makes w r m p (fun y => Parser.complete_call y (.Member n id k dot) arg op)
      (toMember w e id f dot items) 2 (amount e+amount f+optionalCost items+1) := by
  obtain ⟨x,get,site,read⟩ := left.cell
  have form : Saved r m.tree (.form (.Dot n id arg k)) (.form (dotForm e id f items)) := by
    intro u hold
    simp [dotForm,Syntax.dot,ok,Syntax.Expression.form]
    exact .dot (left hold) (args hold) (fallback hold)
  have built := formChain h room space left form x.chain dot
  have depth : x.chain.val = e.site.depth := by rw [←site];rfl
  rw [depth] at built
  refine built.before (Trip.refl h) rfl (by omega) (by rw [dotCost];omega) ?_ ?_
  · intro s
    simp [Parser.complete_call,get]
  intro out g
  exact g

theorem directCall {id : raw.Bundle} {es : List Term} (h : Live w r p m)
    (room : m.tree.nodes.val.length < Usize.max) (space : Space w p)
    (callee : Saved r m.tree (.node n) (.term e)) (args : Saved r m.tree (.bundle id) (.rows es))
    (op : source.Span) :
    Makes w r m p (fun y => Parser.complete_call y (.Call n) (some id) op)
      (Grammar.chained w.s (.call e es) e e.site.depth op) 2 (amount e+0+amounts es+1) := by
  obtain ⟨x,get,site,read⟩ := callee.cell
  have form : Saved r m.tree (.form (.Call n id)) (.form (.call e es)) :=
    fun _ hold => .call (callee hold) (args hold)
  have built := formChain h room space callee form x.chain op
  have depth : x.chain.val = e.site.depth := by rw [←site];rfl
  rw [depth] at built
  refine built.before (Trip.refl h) rfl (by omega) (by simp [beneath,amount,amounts,bulk_cons];omega) ?_ ?_
  · intro s
    simp [Parser.complete_call,get]
  intro out g
  exact g

end

/-! A spread receiver supplies the initial written argument even when the member has no argument list. -/

section

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {v z : Reader}

variable {m y : Parser} {b : Point} {e : Term}

variable {id dot : source.Span} {f : Term} {arg : Option raw.Bundle}
  {items : Option (List Term)} {n k : raw.Node}

def addReceiver (t : raw.Tree) (n : raw.Node) (args : Option raw.Bundle) : Result (raw.Bundle × raw.Tree) := do
  let (b,v) ← raw.Tree.bundle t
  let u ← raw.Tree.put v b n
  let y ← match args with
    | none => Result.ok u
    | some src => raw.Tree.extend u b src
  Result.ok (b,y)

theorem prependReceiver (h : Live w r p m)
    (room : m.tree.bundles.val.length < Usize.max) (node : Saved r m.tree (.node n) (.term e))
    (args : Saved r m.tree (.optional arg) (.optional items))
    (count : optionalCost items < Usize.max) :
    ∃ i t, addReceiver m.tree n arg = .ok (i,t) ∧
      Live w r p {m with tree := t} ∧ Base m {m with tree := t} ∧
      Saved r t (.bundle i) (.rows (e::items.getD [])) ∧ bill {m with tree := t} p = bill m p+1 ∧
      t.nodes = m.tree.nodes := by
  cases args.read with
  | absent =>
    obtain ⟨i,u,v,alloc,put,ok,base,read,price,nodes⟩ := oneItem h room node
    exact ⟨i,v,by simp [addReceiver,alloc,put],ok,base,read,price,nodes⟩
  | @present src es actual =>
    have tail : Saved r m.tree (.bundle src) (.rows es) := by
      intro t hold
      cases args hold with
      | present sub => exact sub
    obtain ⟨i,u,v,t,alloc,put,copy,ok,base,read,price,nodes⟩ := receiverArgs h room node tail count
    exact ⟨i,t,by simp [addReceiver,alloc,put,copy],ok,base,read,price,nodes⟩

theorem spreadDot (h : Live w r p m)
    (nodes : m.tree.nodes.val.length < Usize.max) (room : m.tree.bundles.val.length < Usize.max)
    (space : Space w p) (left : Saved r m.tree (.node n) (.term e))
    (fallback : Saved r m.tree (.node k) (.term f))
    (ok : Syntax.isSpread e = true) (args : Saved r m.tree (.optional arg) (.optional items))
    (count : optionalCost items < Usize.max) (id dot op : source.Span) :
    Makes w r m p (fun y => Parser.complete_call y (.SpreadReceiver n k dot) arg op)
      (toMember w e id f dot items) 2 (amount e+amount f+optionalCost items+1) := by
  obtain ⟨b,t,code,live,base,read,price,same⟩ := prependReceiver h room left args count
  have form : Saved r t (.form (.Call k b)) (.form (dotForm e id f items)) := by
    intro u hold
    simp [dotForm,Syntax.dot,ok,Syntax.Expression.form]
    exact .call (fallback.grow base.toExtends hold) (read hold)
  have prev := left.grow base.toExtends
  obtain ⟨x,get,site,reader⟩ := Saved.cell prev
  have built := formChain live (by rw [same];exact nodes) space prev form x.chain dot
  have depth : x.chain.val = e.site.depth := by rw [←site];rfl
  rw [depth] at built
  have trip : Trip w r m p {m with tree := t} p := ⟨live,base,le_rfl,le_rfl,rfl,rfl⟩
  refine built.before trip rfl (by rw [price]) (by rw [dotCost];omega) ?_ (fun _ x => x)
  intro s
  unfold addReceiver at code
  rw [Parser.complete_call]
  generalize z : raw.Tree.bundle m.tree = res at code
  cases res <;> simp at code ⊢
  rename_i pair
  rcases pair with ⟨i,u⟩
  generalize w' : raw.Tree.put u i n = out at code
  cases out <;> simp [w'] at code ⊢
  cases arg <;> simp at code ⊢
  · obtain ⟨rfl,rfl⟩ := code
    simp [get]
  generalize c : raw.Tree.extend _ _ _ = ans at code
  cases ans <;> simp at code ⊢
  obtain ⟨rfl,rfl⟩ := code
  simp [get]

end

/-! Calls preserve the receiver and its written extent across both argument delimiters. -/

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p : Point}

variable {m y : Parser} {e : Term}

variable {id dot : source.Span} {cost : Nat} {f : Term} {supply : Supply}
  {loc : source.Span → source.Span} {g : List Term → Syntax.Form} {arg : Option raw.Bundle}
  {items : Option (List Term)} {n k : raw.Node}

theorem completeMember (h : Live w r p m)
    (nodes : m.tree.nodes.val.length < Usize.max) (room : m.tree.bundles.val.length < Usize.max)
    (space : Space w p) (d : Dotted r m.tree e id f dot supply)
    (args : Saved r m.tree (.optional arg) (.optional items))
    (count : optionalCost items < Usize.max) (op : source.Span) :
    Makes w r m p (fun y => Parser.complete_call y supply arg op)
      (toMember w e id f dot items) 2 (amount e+amount f+optionalCost items+1) := by
  cases d with
  | ordinary left fallback ok => exact regularDot h nodes space left fallback ok args id dot op
  | spread left fallback ok => exact spreadDot h nodes room space left fallback ok args count id dot op

theorem callReady {id : raw.Bundle} {es : List Term} (h : Live w r p m)
    (nodes : m.tree.nodes.val.length < Usize.max) (room : m.tree.bundles.val.length < Usize.max)
    (space : Space w p) (call : Calling r m.tree e supply loc g cost)
    (args : Saved r m.tree (.bundle id) (.rows es))
    (count : amounts es < Usize.max) (op : source.Span) :
    Makes w r m p (fun y => Parser.complete_call y supply (some id) op)
      (Grammar.chained w.s (g es) e e.site.depth (loc op)) 2 (amount e+cost+amounts es+1) := by
  cases call with
  | callee node => exact directCall h nodes space node args op
  | member member =>
    exact completeMember h nodes room space member (arg := some id) (items := some es)
      (fun _ hold => .present (args hold)) count op

theorem startsCall (h : Cursor w p m.input) :
    Parser.call_start m = .ok (supplyStart (w.s.word p.index).kind && w.s.canContinue p.index) := by
  rw [Parser.call_start,h.current,bind_ok]
  cases (w.s.word p.index).kind <;> simp [supplyStart,h.follows]

def memberSupply (e : Term) (n k : raw.Node) (id dot : source.Span) : Supply :=
  if Syntax.isSpread e then .SpreadReceiver n k dot else .Member n id k dot

theorem dotted (left : Saved r t (.node n) (.term e)) (fallback : Saved r t (.node k) (.term f))
    (id dot : source.Span) : Dotted r t e id f dot (memberSupply e n k id dot) := by
  cases eq : Syntax.isSpread e with
  | true => rw [memberSupply,eq,ite_eq_left rfl]; exact .spread left fallback eq
  | false => simp only [memberSupply,eq,Bool.false_eq_true,ite_false];exact .ordinary left fallback eq

end

end RustM3.Driver
