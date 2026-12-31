import Proofs.M4.ParserEntries
import Proofs.M4.AssignmentWalk
import Proofs.M4.ShellTree

/-! The parser sets the name after a dot aside. No row, no operand and
no suspended call takes such a name as a value. -/

namespace RustM4.Configured.SourceScheduledResolution.Aside

open RustM4 RustM4.ParserRoom Aeneas.Std katlang_kernel RustM3 parser RustM2 Access.Root
open expression

variable {F : Nat → Prop}
variable {a b c : raw.Tree} {s u v : parser.Stack} {x : Action} {p q : Parser}
  {n : raw.Node} {out : raw.Bundle} {id : raw.Chain}

/-- A stored expression outside `F`, the names that the parser has set aside for dots. -/
def Inside (F : Nat → Prop) (a : raw.Tree) (n : raw.Node) := n.val < a.nodes.val.length ∧ ¬F n.val

/-- A name, or one Grace over a name that stands aside as well. -/
def Spare (F : Nat → Prop) (a : raw.Tree) (k : Nat) := ∃ e, a.nodes.val[k]? = some e ∧
  ((∃ i, e.form = .Resolve i) ∨ ∃ (j : raw.Node) (side : _) (w : raw.Expr) (i : _),
    e.form = .Grace j side ∧ F j.val ∧
    a.nodes.val[j.val]? = some w ∧ w.form = .Resolve i)

def Children (F : Nat → Prop) (a : raw.Tree) : raw.Form → Prop
  | .Grace n _ | .Select n _ | .Spread n _ | .Unary _ n | .Comparison n _ => Inside F a n
  | .Binary _ i j => Inside F a i ∧ Inside F a j
  | .Dot i _ _ j => Inside F a i ∧ F j.val
  | _ => True

structure Safe (F : Nat → Prop) (a : raw.Tree) : Prop where
  nodes : ∀ (i : Nat) e, a.nodes.val[i]? = some e → ¬F i → Children F a e.form
  rows : ∀ vs ∈ a.bundles.val, ∀ n ∈ vs.val, Inside F a n
  links : ∀ vs ∈ a.links.val, ∀ l ∈ vs.val, Inside F a l.operand
  apart : ∀ k, F k → Spare F a k

structure Change (F : Nat → Prop) (a b : raw.Tree) : Prop where
  grows : a.nodes.val <+: b.nodes.val
  safe : Safe F a → Safe F b

theorem Inside.later (h : Inside F a n) (le : a.nodes.val <+: b.nodes.val) :
    Inside F b n := ⟨Nat.lt_of_lt_of_le h.1 le.length_le,h.2⟩

theorem Children.later {f} (h : Children F a f) (le : a.nodes.val <+: b.nodes.val) :
    Children F b f := by
  cases f <;> simp only [Children] at h ⊢ <;>
    first | exact h.later le | exact ⟨h.1.later le,h.2.later le⟩ | exact ⟨h.1.later le,h.2⟩

theorem kept {i : Nat} {e} (le : a.nodes.val <+: b.nodes.val)
    (hit : a.nodes.val[i]? = some e) : b.nodes.val[i]? = some e := by
  obtain ⟨t,eq⟩ := le
  rw [← eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose]
  exact hit

theorem Spare.later {k} (h : Spare F a k) (le : a.nodes.val <+: b.nodes.val) : Spare F b k := by
  obtain ⟨e,hit,shape⟩ := h
  refine ⟨e,kept le hit,shape.imp id ?_⟩
  exact fun ⟨j,side,w,i,form,also,low,last⟩ => ⟨j,side,w,i,form,also,kept le low,last⟩

theorem Change.same (nodes : b.nodes = a.nodes) (rows : b.bundles = a.bundles)
    (links : b.links = a.links) : Change F a b := by
  have le : a.nodes.val <+: b.nodes.val := by rw [nodes]
  refine ⟨le,fun ok => ⟨?_,?_,?_,fun k aside => (ok.apart k aside).later le⟩⟩
  · intro i e hit out
    rw [nodes] at hit
    exact (ok.nodes i e hit out).later le
  · rw [rows]
    exact fun _ h _ m => (ok.rows _ h _ m).later le
  rw [links]
  exact fun _ h _ m => (ok.links _ h _ m).later le

theorem Change.refl (a) : Change F a a := ⟨List.prefix_rfl,fun ok => ok⟩

theorem Change.trans (ab : Change F a b) (bc : Change F b c) : Change F a c :=
  ⟨ab.grows.trans bc.grows,bc.safe ∘ ab.safe⟩

theorem read {e} (get : raw.Tree.expr a n = .ok e) : a.nodes.val[n.val]? = some e := by
  simp only [raw.Tree.expr,fetch,deref_val,bind_ok] at get
  cases hit : a.nodes.val[n.val]? with
  | none => simp [hit] at get
  | some value =>
    rw [hit] at get
    rw [Result.ok_injective get]

/-- No dot stands aside, so every stored dot has a value and a spare name. -/
theorem Safe.dot (h : Safe F a) {i : Nat} {e m k x f} (hit : a.nodes.val[i]? = some e)
    (form : e.form = .Dot m k x f) : Inside F a m ∧ F f.val := by
  by_cases out : F i
  · obtain ⟨_,same,shape⟩ := h.apart i out
    cases Option.some.inj (hit.symm.trans same)
    rcases shape with ⟨_,other⟩ | ⟨_,_,_,_,other,_⟩ <;> cases form.symm.trans other
  have := h.nodes i e hit out
  rwa [form] at this

theorem item {i} (h : Safe F a) (get : raw.Tree.item a out i = .ok (some n)) : Inside F a n := by
  simp only [raw.Tree.item,fetch,deref_val,bind_ok] at get
  cases hit : a.bundles.val[out.val]? with
  | none => simp [hit] at get
  | some vs =>
    rw [hit] at get
    dsimp only at get
    cases atId : vs.val[i.val]? with
    | none => simp [atId] at get
    | some m =>
      rw [atId] at get
      cases Result.ok_injective get
      exact h.rows _ (List.mem_of_getElem? hit) _ (List.mem_of_getElem? atId)

theorem lone (h : Safe F a) (get : raw.Tree.only a out = .ok (some n)) : Inside F a n := by
  rw [raw.Tree.only] at get
  obtain ⟨_,_,get⟩ := returned get
  split at get
  · exact item h get
  cases Result.ok_injective get

theorem appended {e} (call : raw.Tree.push_expr a e = .ok (n,b)) :
    n.val = a.nodes.val.length ∧ b.nodes.val = a.nodes.val ++ [e] ∧
      b.bundles = a.bundles ∧ b.links = a.links := by
  rw [raw.Tree.push_expr] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  exact ⟨by simp,Host.pushedAny push,rfl,rfl⟩

theorem pushed {e} (call : raw.Tree.push_expr a e = .ok (n,b))
    (ok : Safe F a → Children F a e.form) : Change F a b ∧ (Safe F a → Inside F b n) := by
  obtain ⟨place,nodes,rows,links⟩ := appended call
  have le : a.nodes.val <+: b.nodes.val := ⟨_,nodes.symm⟩
  have fresh : Safe F a → ¬F n.val := fun safe aside => by
    obtain ⟨_,hit,_⟩ := safe.apart _ aside
    have := (List.getElem?_eq_some_iff.mp hit).choose
    omega
  refine ⟨⟨le,fun safe => ⟨?_,?_,?_,fun k aside => (safe.apart k aside).later le⟩⟩,
    fun safe => ⟨by simp [nodes,place],fresh safe⟩⟩
  · intro i x hit out
    rw [nodes] at hit
    by_cases low : i < a.nodes.val.length
    · rw [List.getElem?_append_left low] at hit
      exact (safe.nodes i x hit out).later le
    rw [List.getElem?_append_right (Nat.le_of_not_gt low)] at hit
    cases List.mem_singleton.mp (List.mem_of_getElem? hit)
    exact (ok safe).later le
  · rw [rows]
    exact fun _ h _ m => (safe.rows _ h _ m).later le
  rw [links]
  exact fun _ h _ m => (safe.links _ h _ m).later le

theorem emitted {f pos k} (call : raw.Tree.emit a f pos k = .ok (n,b))
    (ok : Safe F a → Children F a f) : Change F a b ∧ (Safe F a → Inside F b n) :=
  pushed (e := ⟨f,pos,pos,k⟩) call ok

def SupplyOk (F : Nat → Prop) (a : raw.Tree) : Supply → Prop
  | .Call i => Inside F a i
  | .Member i _ j _ | .SpreadReceiver i j _ => Inside F a i ∧ F j.val

def DelimitedOk (F : Nat → Prop) (a : raw.Tree) : Delimited → Prop
  | .Arguments how | .Trailing how => SupplyOk F a how
  | _ => True

def Saved (F : Nat → Prop) (a : raw.Tree) : Action → Prop
  | .Expr (.Binary i _) | .Expr (.Compare i ..) | .Expr (.Retired i _) => Inside F a i
  | .Expr (.Brackets lhs ..) => ∀ n ∈ lhs, Inside F a n
  | .Expr (.Body how ..) => DelimitedOk F a how
  | _ => True

theorem Change.supply {how} (h : Change F a b) (old : SupplyOk F a how) : SupplyOk F b how := by
  cases how with
  | Call => exact Inside.later old h.grows
  | Member | SpreadReceiver => exact ⟨old.1.later h.grows,old.2⟩

theorem Change.delimited {how} (h : Change F a b) (old : DelimitedOk F a how) :
    DelimitedOk F b how := by
  cases how <;> first | exact trivial | exact h.supply old

theorem Change.saved (h : Change F a b) (old : Saved F a x) : Saved F b x := by
  cases x with
  | Expr e =>
    cases e with
    | Body => exact h.delimited old
    | Brackets => exact fun _ mem => Inside.later (old _ mem) h.grows
    | _ => first | exact trivial | exact Inside.later old h.grows
  | _ => exact trivial

structure State (F : Nat → Prop) (a : raw.Tree) (s : parser.Stack) (o : Option raw.Node) : Prop where
  tree : Safe F a
  result : ∀ n ∈ o, Inside F a n
  frames : ∃ xs, Machine.Pending s xs ∧ ∀ x ∈ xs, Saved F a x

abbrev Valid (F : Nat → Prop) (p : Parser) := State F p.tree p.stack p.result

variable {o : Option raw.Node}

theorem State.push (ok : State F a s o) (step : parser.Stack.push s x = .ok u)
    (safe : Saved F a x) : State F a u o := by
  obtain ⟨_,prior,all⟩ := ok.frames
  exact ⟨ok.tree,ok.result,_,Targets.pushed prior step,List.forall_mem_cons.mpr ⟨safe,all⟩⟩

theorem State.pop (ok : State F a s o) (step : parser.Stack.pop s = .ok (some x,u)) :
    State F a u o ∧ Saved F a x := by
  obtain ⟨xs,prior,all⟩ := ok.frames
  cases xs with
  | nil => rw [Machine.done prior] at step;cases Result.ok_injective step
  | cons y ys =>
    obtain ⟨_,get,next⟩ := Machine.pop prior
    cases Result.ok_injective (get.symm.trans step)
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp all
    exact ⟨⟨ok.tree,ok.result,ys,next,rest⟩,first⟩

theorem State.move (ok : State F a s o) (h : Change F a b) : State F b s o := by
  obtain ⟨xs,stack,all⟩ := ok.frames
  exact ⟨h.safe ok.tree,fun _ m => (ok.result _ m).later h.grows,
    xs,stack,fun _ m => h.saved (all _ m)⟩

theorem State.store (ok : State F a s o) (h : Change F a b ∧ (Safe F a → Inside F b n)) :
    State F b s (some n) := by
  have next := ok.move h.1
  exact ⟨next.tree,by simpa using h.2 ok.tree,next.frames⟩

theorem last (ok : Valid F p) (answer : Parser.last p = .ok n) : Inside F p.tree n := by
  rw [Parser.last] at answer
  cases h : p.result with
  | none => simp [h] at answer
  | some i =>
    rw [h] at answer
    cases Result.ok_injective answer
    exact ok.result _ h

theorem expr {e} (ok : Valid F p) (safe : Saved F p.tree (.Expr e))
    (run : Parser.expression p e = .ok q) : Valid F q := by
  rw [Parser.expression] at run
  obtain ⟨_,step,run⟩ := returned run
  cases Result.ok_injective run
  exact ok.push step safe

theorem bundle (call : raw.Tree.bundle a = .ok (out,b)) : Change F a b := by
  rw [raw.Tree.bundle] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨List.prefix_rfl,fun ok => ⟨ok.nodes,?_,ok.links,ok.apart⟩⟩
  intro ys mem
  change ys ∈ v.val at mem
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
  rcases mem with seen | rfl
  · exact ok.rows _ seen
  simp [alloc.vec.Vec.new]

theorem chain (call : raw.Tree.chain a = .ok (id,b)) : Change F a b := by
  rw [raw.Tree.chain] at call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  refine ⟨List.prefix_rfl,fun ok => ⟨ok.nodes,ok.rows,?_,ok.apart⟩⟩
  intro ys mem
  change ys ∈ v.val at mem
  rw [Host.pushedAny push,List.mem_append,List.mem_singleton] at mem
  rcases mem with seen | rfl
  · exact ok.links _ seen
  simp [alloc.vec.Vec.new]

theorem put (call : raw.Tree.put a out n = .ok b) (inside : Safe F a → Inside F a n) :
    Change F a b := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (Vec raw.Node)) a.bundles.slice out =
      .ok (a.bundles.val[out.val]?,a.bundles.slice.set_opt out) := RustM3.update _ _
  simp only [raw.Tree.put,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.bundles.val[out.val]? with
  | none => simp [hit] at call
  | some v =>
    rw [hit] at call
    obtain ⟨u,push,call⟩ := returned call
    cases Result.ok_injective call
    refine ⟨List.prefix_rfl,fun ok => ⟨ok.nodes,?_,ok.links,ok.apart⟩⟩
    apply slot_update (i := out) (x := u) ok.rows
    rw [Host.pushedAny push]
    exact List.forall_mem_append.mpr ⟨ok.rows _ (List.mem_of_getElem? hit),by simpa using inside ok⟩

theorem link {op} (call : raw.Tree.link a id op n = .ok b)
    (inside : Safe F a → Inside F a n) : Change F a b := by
  have access : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
      (Vec raw.Link)) a.links.slice id =
      .ok (a.links.val[id.val]?,a.links.slice.set_opt id) := RustM3.update _ _
  simp only [raw.Tree.link,lift,alloc.vec.Vec.deref_mut,access,bind_ok,uncurry_apply_pair] at call
  cases hit : a.links.val[id.val]? with
  | none => simp [hit] at call
  | some v =>
    rw [hit] at call
    obtain ⟨u,push,call⟩ := returned call
    cases Result.ok_injective call
    refine ⟨List.prefix_rfl,fun ok => ⟨ok.nodes,ok.rows,?_,ok.apart⟩⟩
    apply slot_update (i := id) (x := u) ok.links
    rw [Host.pushedAny push]
    exact List.forall_mem_append.mpr ⟨ok.links _ (List.mem_of_getElem? hit),by simpa using inside ok⟩

private theorem extended (dst src n) :
    ∀ a i, Returns (Change F a) (raw.Tree.extend_loop a dst src n i) := by
  apply raw.Tree.extend_loop.fixpoint_induct dst src n
    (motive := fun loop => ∀ a i, Returns (Change F a) (loop a i))
  · frame_admissible
  intro loop ih a i b run
  dsimp only at run
  split at run
  · obtain ⟨o,get,run⟩ := returned run
    obtain ⟨mid,step,run⟩ := returned run
    obtain ⟨j,_,run⟩ := returned run
    refine Change.trans ?_ (ih mid j b run)
    cases o with
    | none => cases Result.ok_injective step;exact .refl _
    | some => exact put step (fun safe => item safe get)
  cases Result.ok_injective run
  exact .refl _

theorem extend {dst src} (call : raw.Tree.extend a dst src = .ok b) : Change F a b := by
  rw [raw.Tree.extend] at call
  obtain ⟨_,_,call⟩ := returned call
  exact extended _ _ _ a _ b call

theorem group {key span} (call : raw.Tree.group a key span = .ok (n,b)) :
    Change F a b ∧ (Safe F a → Inside F b n) := by
  rw [raw.Tree.group] at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emitted call (fun _ => trivial)
  obtain ⟨_,_,call⟩ := returned call
  split at call
  · exact emitted call (fun _ => trivial)
  obtain ⟨o,first,call⟩ := returned call
  cases o
  · exact emitted call (fun _ => trivial)
  obtain ⟨e,get,call⟩ := returned call
  obtain ⟨⟨f,spread⟩,copy,call⟩ := returned call
  have same : f = e.form := by
    cases h : e.form <;> simp [h] at copy <;> exact copy.1.symm
  subst f
  cases spread
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    exact pushed call (fun safe => by exact safe.nodes _ e (read get) (lone safe first).2)
  exact emitted call (fun _ => trivial)

end RustM4.Configured.SourceScheduledResolution.Aside
