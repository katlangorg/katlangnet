import Proofs.Driver.OpenSlots
import Proofs.Grouping
import Proofs.Driver.Families
import Proofs.GroupTag

/-! Copying a bundle preserves the original references and order. The source and destination are always distinct. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {t u : raw.Tree}

open Arena

variable {src dst : raw.Bundle} {input initial : Vec raw.Node}

theorem sizeOfBundle (get : t.bundles.val[src.val]? = some input) :
    raw.Tree.size t src = .ok (fresh input) := by
  simp [raw.Tree.size,readAt,get,fresh]

theorem bundleAt {i : Usize} {n} (get : t.bundles.val[src.val]? = some input)
    (elem : input.val[i.val]? = some n) :
    raw.Tree.item t src i = .ok (some n) := by
  simp [raw.Tree.item,readAt,get,elem]

theorem copyFrom (t : raw.Tree) (initial : Vec raw.Node) (i : Usize)
    (get : t.bundles.val[src.val]? = some input)
    (old : t.bundles.val[dst.val]? = some initial)
    (ne : src.val ≠ dst.val)
    (room : initial.val.length + (input.val.length - i.val) ≤ Usize.max) (limit : i.val ≤ input.val.length) :
    ∃ c : Vec raw.Node,
      raw.Tree.extend_loop t dst src (fresh input) i =
        .ok {t with bundles := write t.bundles dst c} ∧
      c.val = initial.val ++ input.val.drop i.val := by
  rw [raw.Tree.extend_loop]
  by_cases lt : i.val < input.val.length
  · have fit : initial.val.length < Usize.max := by omega
    let x := input.val[i.val]
    let next := snoc initial x fit
    let u := {t with bundles := write t.bundles dst next}
    have copied : u.bundles.val[src.val]? = some input := by
      simp only [u,untouched _ _ _ _ ne,get]
    have big : i.val < Usize.max := lt.trans_le input.property
    have step := Layout.inc_val i big
    obtain ⟨c,run,final⟩ := copyFrom u next (Layout.inc i) copied (written old next) ne
      (by simp [next,list,step];omega) (by omega)
    have same : write u.bundles dst c = write t.bundles dst c := by
      apply alloc.vec.Vec.ext
      simp [u,write_val]
    refine ⟨c,?_,?_⟩
    · have item : raw.Tree.item t src i = .ok (some x) := bundleAt get (List.getElem?_eq_getElem lt)
      rw [same] at run
      simp [UScalar.lt_equiv,index,lt,item,Arena.put old x fit,lift]
      exact run
    rw [final,step,List.drop_eq_getElem_cons lt]
    simp [next,list,x]
  have eq := Nat.le_antisymm limit (Nat.ge_of_not_lt lt)
  have same : write t.bundles dst initial = t.bundles := by
    apply alloc.vec.Vec.ext
    have site := List.getElem?_eq_some_iff.mp old
    obtain ⟨pos,eq⟩ := site
    simp [write_val,←eq]
  exact ⟨initial,by simp [UScalar.lt_equiv,index,lt,same],by simp [eq]⟩
termination_by input.val.length-i.val
decreasing_by omega

end

/-! A spread receiver precedes the optional written tail. A completed argument bundle is never still open for updates. -/

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {w : SourceFile} {r : Mask} {t u : raw.Tree} {p : Point} {v : Reader}

variable {m y : Parser} {e : Term}

open Arena

variable {src : raw.Bundle} {es : List Term}

theorem sealedItems (h : Saved r t (.bundle src) (.rows es)) :
    ¬r (.items src) ∧ WrittenItems r t src es := by
  cases h.read with
  | @bundle _ items _ get read =>
    have free : ¬r (.items src) := by
      intro active
      let no := alloc.vec.Vec.new raw.Node
      let one := snoc no 0#usize (by have := platform;simp [no,alloc.vec.Vec.new];omega)
      have zeroRows := h (write_bundle_holds (v := no) active)
      have full := h (write_bundle_holds (v := one) active)
      cases zeroRows with
      | bundle get' rows =>
        rw [written get no] at get'
        cases get'
        have zero := items_equal rows
        cases full with
        | bundle get'' rows' =>
          rw [written get one] at get''
          cases get''
          have unit := items_equal rows'
          rw [←zero,show one.val = _ from list _ _ _] at unit
          simp at unit
    refine ⟨free,items,get,?_⟩
    intro u hold
    cases h hold with
    | bundle site rows =>
      rw [hold.bundles get free] at site
      cases site
      exact rows

theorem receiverArgs {n : raw.Node} (h : Live w r p m)
    (room : m.tree.bundles.val.length < Usize.max) (node : Saved r m.tree (.node n) (.term e))
    (args : Saved r m.tree (.bundle src) (.rows es))
    (count : amounts es < Usize.max) :
    ∃ i u t v, raw.Tree.bundle m.tree = .ok (i,u) ∧ raw.Tree.put u i n = .ok t ∧
      raw.Tree.extend t i src = .ok v ∧
      Live w r p {m with tree := v} ∧ Base m {m with tree := v} ∧
      Saved r v (.bundle i) (.rows (e::es)) ∧ bill {m with tree := v} p = bill m p+1 ∧
      v.nodes = m.tree.nodes := by
  let i := fresh m.tree.bundles
  have fresh' : ¬existsAt m.tree (.items i) := by simp [existsAt,i,index]
  have outside : ¬r (.items i) := fun bound => fresh' (h.ownedSlots _ bound)
  obtain ⟨_,input,get,rest⟩ := sealedItems args
  obtain ⟨after,base,fresh,empty,price⟩ := openItems h room
  have large := platform
  obtain ⟨v,put,live,_,bound,selected,cost,nodes⟩ := extendItems after base fresh (.inr rfl) empty
    (by simp [totalAmount];omega) ((node.openFresh fresh).grow base.toExtends)
  obtain ⟨initial,atHead,exactHead⟩ := selected
  have ne : src.val ≠ i.val := by
    have := (List.getElem?_eq_some_iff.mp get).choose
    simp [i,index];omega
  have length : initial.val.length = 1 := items_equal exactHead.read
  have enough : initial.val.length + (input.val.length - (0#usize).val) ≤ Usize.max := by
    rw [length,items_equal rest.read];have := itemCount es;simp;omega
  have pos := bound.bundles get
  obtain ⟨copied,run,final⟩ := copyFrom v initial 0#usize pos atHead ne enough (by simp)
  let t := {v with bundles := write v.bundles i copied}
  have hold : Holds v (protect r (.items i)) t := write_bundle_holds (.inr rfl)
  have next : Live w (protect r (.items i)) p {m with tree := t} := by
    apply live.transport hold (.refl _ _) rfl
    intro k active
    have ok := live.ownedSlots k active
    cases k <;> simp [t,existsAt,write_val] at ok ⊢ <;> exact ok
  have full : Base m {m with tree := t} := write_bundle_base bound fresh'
  refine ⟨i,_,v,t,Arena.bundle _ room,put,?_,next.close,full,?_,?_,nodes⟩
  · rw [raw.Tree.extend,sizeOfBundle pos,bind_ok];exact run
  · intro y keeps
    apply Reads.bundle (keeps.bundles (written atHead copied) outside)
    rw [final]
    have head := (exactHead.after hold).close keeps
    generalize initial.val = ns at head ⊢
    cases head with
    | rows_cons first tail =>
      cases tail
      simpa using Reads.rows_cons first (rest.grow full.toExtends keeps)
  rw [←price,←cost]
  simp only [bill,t,write_val,List.length_set,extraItems]

end

/-! A completed scope owns stable opening targets, ordered declarations and its output bundle. Grouping adds at most one block. -/

section

open diagnostics lexer reader Grammar Machine expression grammar

variable {r : Mask} {t u : raw.Tree} {a : Point} {v : Reader}

variable {b : Point} {e : Term}

variable {id : raw.Body} {s : Syntax.Scope}

inductive CompleteScope (r : Mask) (t : raw.Tree) (id : raw.Body) : Syntax.Scope → Prop where
  | closed {v : raw.Scope} {os ds rows} : t.bodies.val[id.val]? = some v →
    ¬r (.body id) →
    Saved r t (.bundle v.opens) (.rows os) →
    Saved r t (.declarations v.declarations.val) (.declarations ds) →
    Saved r t (.bundle v.output) (.rows rows) →
    CompleteScope r t id (.mk os ds rows v.written_block)

theorem CompleteScope.saved (h : CompleteScope r t id s) : Saved r t (.body id) (.scope s) := by
  cases h with
  | closed get free opens decls rows =>
    exact fun _ hold => .body (hold.bodies get free) (opens hold) (decls hold) (rows hold)

theorem CompleteScope.grow (h : CompleteScope r t id s) (big : Extends t u) :
    CompleteScope r u id s := by
  cases h with
  | closed get free opens decls rows =>
    exact .closed (big.bodies get) free (opens.grow big) (decls.grow big) (rows.grow big)

def braced : Syntax.Scope → Bool
  | .mk _ _ _ claimed => claimed

theorem declsEmpty {ds members}
    (h : Reads t (.declarations ds) (.declarations members)) :
    ds = [] ↔ members = [] := by cases h <;> simp

theorem plainScopeAmount (es : List Term) :
    scopeAmount (.mk [] [] es false) = amounts es := by
  simp [scopeAmount,contents,terms,Grammar.declarations,amounts]

theorem blockSize (a : source.Span) (s : Syntax.Scope) :
    amount (located (.block s) a) = scopeAmount s+2 := by
  simp [located,termAmount,beneath,bulk_cons,bulk_nil,branch,join_mass,scopeAmount];omega

theorem groupingSize (a : source.Span) (s : Syntax.Scope) :
    amount (groupTerm a s) ≤ scopeAmount s+2 := by
  have bound : ∀ es : List Term, amount (Syntax.group a es) ≤ amounts es + 1 := by
    intro es
    match es with
    | [] => simp [Syntax.group,termAmount,beneath,amounts,terms,bulk_nil]
    | [e] =>
      rw [Syntax.group]
      split
      · simp [termAmount,beneath,amounts];omega
      cases e; simp [Syntax.widen,termAmount,totalAmount,Syntax.Expression.form]
    | _::_::_ => simp [Syntax.group,termAmount,beneath,amounts];omega
  cases s with
  | mk os ds es b =>
    cases os <;> cases ds <;> cases b <;>
      first | exact (blockSize a _).le | rw [groupTerm,plainScopeAmount];exact (bound es).trans (by omega)

theorem groupItemsBound (a : source.Span) (s : Syntax.Scope) :
    amounts (groupItems a s) ≤ scopeAmount s+2 := by
  cases s with
  | mk os ds es b =>
    cases os <;> cases ds <;> cases b <;> simp [groupItems,show ∀ x, amounts [x] = amount x from fun x => by simp [totalAmount],blockSize,plainScopeAmount]

end

/-! All indexed accesses for family checks and both arities are defined. -/

section

open diagnostics lexer reader Grammar parser signatures parser.declarations parser.declarations.groups

variable {r : Mask} {t : raw.Tree}

variable {ps : List Pat} {x : Pat} {i : Nat}

variable {s : Source} {arms : List Syntax.Arm} {body : Syntax.Scope} {idx : Usize}
  {b : Syntax.Arm} {n : Nat} {cs : raw.Clauses} {f : Family} {tag : Bool} {m : Parser}
  {g : Group}

open Fragment (clausesAt)

theorem readBranch {i : Usize} {c : raw.Clause} (get : t.groups.val[idx.val]? = some cs)
    (pos : cs.branches.val[i.val]? = some c) :
    Tree.branch t idx i = .ok c := by simp [Tree.branch,clausesAt get,readAt,pos]

theorem readFamily {d : Declarations} (get : d.families.val[idx.val]? = some f) :
    Declarations.family d idx = .ok f := by simp [Declarations.family,readAt,get]

theorem readFact {i : Usize} {x : Facts} (get : f.facts.val[i.val]? = some x) :
    Family.impl.facts f i = .ok x := by simp [Family.impl.facts,readAt,get]

theorem Assembled.file (h : Assembled s r m.tree cs f g.arms tag)
    (atGroup : m.tree.groups.val[idx.val]? = some cs)
    (atFacts : m.declarations.families.val[idx.val]? = some f) :
    Clauses.File m idx cs g.first g.rest := by
  refine ⟨atGroup,h.kind,h.stored.read.read,?_⟩
  intro _
  obtain ⟨c,k,_,get,item⟩ := h.stored.nth (n := 0) (b := g.first) rfl
  obtain ⟨_,fact⟩ := item.summary
  refine ⟨_,_,atFacts,get,fact.eligible.trans ?_⟩
  cases g.first; rfl

theorem levelLength {xs} (h : Reads t (.patterns xs) (.patterns ps)) : xs.length = ps.length := by
  induction xs generalizing ps with
  | nil => cases h;rfl
  | cons _ xs ih =>
    cases h with
    | patterns_cons _ more => rw [List.length_cons,List.length_cons,ih more]

theorem levelArity (h : Reads t (.level idx) (.patterns ps)) :
    ∃ n, raw.Tree.arity t idx = .ok n ∧ n.val = ps.length := by
  cases h with
  | level get read =>
    rename_i val
    exact ⟨val.deref.len,by simp [raw.Tree.arity,raw.Tree.pattern_list,readAt,get],by simpa using levelLength read⟩

theorem bodyOutputs {id : raw.Body} (h : Reads t (.body id) (.scope body)) :
    ∃ scope n, raw.Tree.scope t id = .ok scope ∧ raw.Tree.size t scope.output = .ok n ∧
      n.val = (output body).length := by
  cases h with
  | body get _ _ rows =>
    cases rows with
    | bundle row read =>
      rename_i scope os ds es _ _ val
      exact ⟨scope,Arena.fresh val,by simp [raw.Tree.scope,readAt,get],
        by simp [raw.Tree.size,readAt,row,Arena.fresh],items_equal read⟩

theorem Field.arity {c : raw.Clause} {fact : Facts} (h : Field s r m.tree c fact b)
    (out : Bool) : ∃ n, Parser.branch_count m c out = .ok n ∧ n.val = Grammar.arity out b := by
  cases out with
  | false =>
    obtain ⟨n,get,eq⟩ := levelArity h.parameters.read
    exact ⟨n,by simp [Parser.branch_count,get],eq⟩
  | true =>
    obtain ⟨scope,n,get,read,eq⟩ := bodyOutputs h.contents.read
    exact ⟨n,by simp [Parser.branch_count,get,read],eq⟩

end

end RustM3.Driver
