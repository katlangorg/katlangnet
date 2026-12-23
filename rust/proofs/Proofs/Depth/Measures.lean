import Relations.SyntaxLanguage
import Proofs.Survey

/-! One scheduled part per subtree. Reverse scheduling visits the children in source order without depending on inactive work slots. -/

namespace RustM3.Depth

open Aeneas.Std katlang_kernel RustM2 parser parser.measure Grammar Storage

section

def groupTree (tag : raw.Grouping) (a : Syntax.Arm) (more : List Syntax.Arm) : Spine :=
  match a with
  | .mk h s => match tag with
    | .Ordinary => .join 1 none (anchor h s) (contents s ++ [parameters h.parameters])
    | .Conditional => branch 1 (alternatives (.mk h s::more))

inductive Represents (t : raw.Tree) : Part → Spine → Prop where
  | expr {n e} : Reads t (.node n) (.term e) → Represents t (.Expression n) (walk e)
  | body {b s} : Reads t (.body b) (.scope s) → Represents t (.Body b) (branch 1 (contents s))
  | group {i g a more} :
    Reads t (.declaration (.Clauses i)) (.declaration (.clauses g a more)) →
    Represents t (.Group i) (groupTree g.kind a more)
  | level {i ps} : Reads t (.level i) (.patterns ps) → Represents t (.Parameters i) (parameters ps)
  | head {i ps} : Reads t (.level i) (.patterns ps) →
    Represents t (.ConditionalHead i) (branch (patternWeight ps) [parameters ps])
  | unused : Represents t .Projections (branch 7 [])

abbrev Operation := Work → Result Work

def combine (first second : Operation) : Operation := fun w => Aeneas.Std.bind (first w) second

abbrev Jobs := List (Path × Part)

def Builds (t : raw.Tree) (p : Path) (op : Operation) (nodes : List Spine) : Prop :=
  ∀ (w : Work) (xs : Jobs), Slots w.tasks w.pending xs → xs.length + nodes.length ≤ Usize.max →
    ∃ (q : Work) (ps : List Part), op w = .ok q ∧
      Slots q.tasks q.pending ((ps.map (p,·)) ++ xs) ∧ List.Forall₂ (Represents t) ps nodes ∧
      q.height = w.height ∧ q.missing = w.missing

variable {p : Path} {t : raw.Tree} {a b : Operation} {ys zs : List Spine}

theorem nil (t : raw.Tree) (p : Path) : Builds t p Result.ok [] :=
  fun w _ pending _ => ⟨w,[],rfl,pending,.nil,rfl,rfl⟩

theorem concatenate {α β} {R : α → β → Prop} {aa cs bs ds}
    (l : List.Forall₂ R aa bs) (r : List.Forall₂ R cs ds) :
    List.Forall₂ R (aa ++ cs) (bs ++ ds) := by
  induction l with
  | nil => exact r
  | cons h _ ih => exact .cons h ih

theorem Builds.compose (x : Builds t p a ys) (y : Builds t p b zs) :
    Builds t p (combine a b) (zs ++ ys) := by
  intro w xs h room
  rw [List.length_append] at room
  obtain ⟨v,is₁,one,active,match₁,high,miss⟩ := x w xs h (by omega)
  obtain ⟨q,is₂,two,last,match₂,high',miss'⟩ :=
    y v _ active (by simp [match₁.length_eq];omega)
  exact ⟨q,is₂++is₁,by simp [combine,one,two],by simpa using last,concatenate match₂ match₁,
    high'.trans high,miss'.trans miss⟩

theorem pushed {a n} (r : Represents t a n) (p : Path) :
    Builds t p (fun w => Work.push w p a) [n] := by
  intro w xs h space
  obtain ⟨v,store,kept⟩ := Slots.more h (p,a) (by simpa using space)
  refine ⟨{w with tasks := v, pending := Layout.inc w.pending},[a],?_,kept,.cons r .nil,rfl,rfl⟩
  simp only [Work.push,lift,bind_ok]
  simp [alloc.vec.Vec.deref_mut,core.slice.Slice.get_mut,core.slice.index.Usize.get_mut]
  simp only [Slots.store,write,alloc.vec.Vec.val] at store
  cases eq : w.tasks.slice.val[w.pending.val]? <;> simp only [eq] at store
  · simp [store,Layout.inc]
  · simp at store
    simp [Layout.inc,store]

theorem reverse {α : Type} (ls : List α) (view : α → List Spine) (loop : Usize → Operation)
    (base : loop 0#usize = Result.ok)
    (step : ∀ i : Usize, 0 < i.val → ∀ x, ls[i.val-1]? = some x →
      ∃ op, Builds t p op (view x) ∧ loop i = combine op (loop (Slots.dec i)))
    (i : Usize) (len : i.val = ls.length) : Builds t p (loop i) (ls.flatMap view) := by
  have sub (front tail : List α) (eq : ls = front ++ tail) (j : Usize) (n : j.val = front.length) :
      Builds t p (loop j) (front.flatMap view) := by
    induction front using List.reverseRecOn generalizing tail j with
    | nil =>
      have zero : j = 0#usize := by simp [eqval,n]
      rw [zero,base]
      exact nil _ _
    | append_singleton pre x ih =>
      have curr : j.val = pre.length + 1 := by simpa using n
      obtain ⟨op,push,next⟩ := step j (by omega) x (by rw [eq,List.append_assoc];simp [curr])
      have rest := ih (x :: tail) (by simpa using eq) (Slots.dec j) (by simp [Slots.dec,sub_val,curr])
      simpa [next] using push.compose rest
  exact sub ls [] (by simp) i len

end

/-! Read the children of each arena sequence in parallel with its logical terms. -/

section

variable {t : raw.Tree} {α β : Type} {R : α → β → Prop}

theorem item {xs ys} {j : Nat} {el} (h : List.Forall₂ R xs ys) (get : ys[j]? = some el) :
    ∃ x, xs[j]? = some x ∧ R x el := by
  induction h generalizing j with
  | nil => simp at get
  | cons a _ ih =>
    cases j
    · simp at get; cases get; exact ⟨_,rfl,a⟩
    exact ih get

theorem nodePairs {xs ys} (h : Reads t (.nodes xs) (.rows ys)) :
    List.Forall₂ (fun x y => Reads t (.node x) (.term y)) xs ys := by
  induction xs generalizing ys with
  | nil => cases h;exact .nil
  | cons _ _ ih => cases h with | rows_cons x y => exact .cons x (ih y)

theorem linkPairs {xs ys} (h : Reads t (.links xs) (.links ys)) :
    List.Forall₂ (fun x y => Reads t (.node x.operand) (.term y.2)) xs ys := by
  induction xs generalizing ys with
  | nil => cases h;exact .nil
  | cons _ _ ih => cases h with | links_cons x y => exact .cons x (ih y)

theorem patternPairs {xs ys} (h : Reads t (.patterns xs) (.patterns ys)) :
    List.Forall₂ (fun x y => Reads t (.pattern x) (.pattern y)) xs ys := by
  induction xs generalizing ys with
  | nil => cases h;exact .nil
  | cons _ _ ih => cases h with | patterns_cons x y => exact .cons x (ih y)

theorem branchPairs {xs ys} (h : Reads t (.branches xs) (.branches ys)) :
    List.Forall₂ (fun x y => Reads t (.clause x) (.arm y)) xs ys := by
  induction xs generalizing ys with
  | nil => cases h;exact .nil
  | cons _ _ ih => cases h with | branches_cons x y => exact .cons x (ih y)

theorem declPairs {xs ys} (h : Reads t (.declarations xs) (.declarations ys)) :
    List.Forall₂ (fun x y => Reads t (.declaration x) (.declaration y)) xs ys := by
  induction xs generalizing ys with
  | nil => cases h;exact .nil
  | cons _ _ ih => cases h with | decls_cons x y => exact .cons x (ih y)

def paramsFor : Pat → List Spine
  | .seq ps _ | .list ps _ => [parameters ps]
  | _ => []

def forDecl : Syntax.Declaration → List Spine
  | .single _ s .. => [branch 1 (contents s)]
  | .assignment _ _ _ s => [branch 1 (contents s),branch 7 []]
  | .clauses g a more => [groupTree g.kind a more]

def forArm : Syntax.Arm → List Spine
  | .mk h s => [branch (patternWeight h.parameters) [parameters h.parameters],branch 1 (contents s)]

theorem nestedMap (ps : List Pat) : nested ps = ps.flatMap paramsFor := by
  induction ps with
  | nil => simp [nested]
  | cons p _ ih => cases p <;> simp [nested,paramsFor,ih]

theorem declaredMap (ds : List Syntax.Declaration) : declarations ds = ds.flatMap forDecl := by
  induction ds with
  | nil => rfl
  | cons d _ ih =>
    cases d with
    | single | assignment => simp [declarations,forDecl,ih]
    | clauses g a more => cases a; cases eq : g.kind <;> simp [declarations,forDecl,ih,groupTree,alternatives,eq]

theorem armsMap (xs : List Syntax.Arm) : alternatives xs = xs.flatMap forArm := by
  induction xs with
  | nil => rfl
  | cons a _ ih => cases a; simp [alternatives,forArm,ih]

theorem termMap (xs : List Term) : terms xs = xs.flatMap (fun x => [walk x]) := by
  induction xs <;> simp [terms, *]

theorem chainMap (xs : List Link) : chain xs = xs.flatMap (fun x => [walk x.2]) := by
  induction xs with
  | nil => rfl
  | cons x _ ih => cases x; simp [chain,ih]

end

/-! The argument and comparison loops respect source order, including for empty argument lists. -/

section

variable {t : raw.Tree} {p : Path}

theorem rows {b es} (r : Reads t (.bundle b) (.rows es)) :
    Builds t p (fun w => Work.rows w t p b) (terms es) := by
  cases r with
  | @bundle _ v _ get elems =>
    have data : Fragment.Fields t b v.val := ⟨v,get,rfl⟩
    obtain ⟨i,size,len⟩ := data.size
    simp only [Work.rows,size,bind_ok,termMap]
    refine reverse es (fun x => [walk x]) (fun i w => Work.rows_loop w t p b i) ?_ ?_ i
      (len.trans (nodePairs elems).length_eq)
    · funext w
      rw [Work.rows_loop]
      simp
    intro j lt e atE
    obtain ⟨n,index,term⟩ := item (nodePairs elems) atE
    refine ⟨_,pushed (.expr term) p,?_⟩
    have pos : 0#usize < j := by simpa [UScalar.lt_equiv] using lt
    funext w
    rw [Work.rows_loop]
    simp [pos,lift,data.item,Slots.dec,sub_val,index,combine]

theorem comparisons {v : Vec raw.Link} {es} (r : Reads t (.links v.val) (.links es)) :
    Builds t p (fun w => Work.expression_loop w p v (alloc.vec.Vec.len v)) (chain es) := by
  rw [chainMap]
  refine reverse es (fun x => [walk x.2]) (fun i w => Work.expression_loop w p v i) ?_ ?_ _
    (by simpa using (linkPairs r).length_eq)
  · funext w
    rw [Work.expression_loop]
    simp
  intro j lt e atE
  obtain ⟨n,index,term⟩ := item (linkPairs r) atE
  refine ⟨_,pushed (.expr term) p,?_⟩
  have pos : 0#usize < j := by simpa [UScalar.lt_equiv] using lt
  funext w
  rw [Work.expression_loop]
  simp [pos,lift,readAt,Slots.dec,sub_val,index,combine]

theorem count {id ps} (r : Reads t (.level id) (.patterns ps)) :
    ∃ i, raw.Tree.arity t id = .ok i ∧ i.val = ps.length := by
  cases r with
  | @level _ v _ get elems =>
    exact ⟨alloc.vec.Vec.len v,by simp [raw.Tree.arity,raw.Tree.pattern_list,readAt,get,eqval],
      by simpa using (patternPairs elems).length_eq⟩

theorem atPattern {id ps} (r : Reads t (.level id) (.patterns ps)) {j : Usize} {x}
    (h : ps[j.val]? = some x) :
    ∃ a, raw.Tree.pattern t id j = .ok a ∧ Reads t (.pattern a) (.pattern x) := by
  cases r with
  | level get elems =>
    obtain ⟨a,pos,read⟩ := item (patternPairs elems) h
    exact ⟨a,by simp [raw.Tree.pattern,raw.Tree.pattern_list,readAt,get,pos],read⟩

theorem patterns {b ps} (r : Reads t (.level b) (.patterns ps)) :
    Builds t p (fun w => Work.parameters w t p b) (nested ps) := by
  obtain ⟨i,size,len⟩ := count r
  simp only [Work.parameters,size,bind_ok,nestedMap]
  refine reverse ps paramsFor (fun i w => Work.parameters_loop w t p b i) ?_ ?_ i len
  · funext w
    rw [Work.parameters_loop]
    simp
  intro j lt e atE
  have pos : 0#usize < j := by simpa [UScalar.lt_equiv] using lt
  obtain ⟨a,get,read⟩ := atPattern r (j := Slots.dec j) (by simpa [Slots.dec,sub_val] using atE)
  cases read with
  | seq_pattern sub | list_pattern sub =>
    refine ⟨_,pushed (.level sub) p,?_⟩
    funext w
    rw [Work.parameters_loop]
    simp [pos,lift,←Slots.dec.eq_def,get,combine]
  | _ =>
    refine ⟨_,nil _ _,?_⟩
    funext w
    rw [Work.parameters_loop]
    simp [pos,lift,←Slots.dec.eq_def,get,combine]

theorem order (a b c : Operation) : combine (combine a b) c = combine a (combine b c) := by
  funext w
  exact Aeneas.Std.bind_assoc (a w) b c

theorem decls {v : Vec raw.Declaration} {ds} (r : Reads t (.declarations v.val) (.declarations ds)) :
    Builds t p (fun w => Work.body_loop w p v (alloc.vec.Vec.len v)) (Grammar.declarations ds) := by
  rw [declaredMap]
  refine reverse ds forDecl (fun i w => Work.body_loop w p v i) ?_ ?_ _
    (by simpa using (declPairs r).length_eq)
  · funext w
    rw [Work.body_loop]
    simp
  intro j lt e atE
  obtain ⟨d,index,read⟩ := item (declPairs r) atE
  have pos : j ≠ 0#usize := by simp [eqval];omega
  cases read with
  | property sub =>
    refine ⟨_,pushed (.body sub) p,?_⟩
    funext w
    rw [Work.body_loop]
    simp [pos,lift,readAt,Slots.dec,sub_val,index,combine]
  | assignment _ sub =>
    refine ⟨_,(pushed .unused p).compose (pushed (.body sub) p),?_⟩
    rw [order]
    funext w
    rw [Work.body_loop]
    simp [pos,lift,readAt,Slots.dec,sub_val,index,combine]
    rfl
  | group get arms =>
    refine ⟨_,pushed (.group (.group get arms)) p,?_⟩
    funext w
    rw [Work.body_loop]
    simp [pos,lift,readAt,Slots.dec,sub_val,index,combine]

theorem body {b s} (r : Reads t (.body b) (.scope s)) :
    Builds t p (fun w => Work.body w t p b) (contents s) := by
  cases r with
  | body get opens ds es =>
    have h := (rows (p := p) es).compose ((decls ds).compose (rows opens))
    simp only [Work.body,Arena.scope get,bind_ok,contents]
    exact h

end

/-! Scheduling all expression forms preserves order. Every conditional branch schedules its own head before its body. -/

section

variable {t : raw.Tree} {p : Path}

theorem expression {n f site} (r : Reads t (.node n) (.term (.mk f site))) :
    Builds t p (fun w => Work.expression w t p n) (beneath f) := by
  cases r with
  | @node _ e _ get form =>
    cases e with
    | mk x loc src depth =>
      simp only [Work.expression,Arena.expr get,bind_ok]
      cases form with
      | num | string | boolean | empty | resolve | load | placeholder =>
        simp only [beneath]
        exact nil t p
      | grace sub | spread sub | unary sub =>
        simp only [beneath]
        exact pushed (.expr sub) p
      | block sub =>
        simp only [beneath]
        exact pushed (.body sub) p
      | list sub | capture sub =>
        simp only [beneath]
        exact rows sub
      | call first args | project first args =>
        simp only [beneath]
        exact (rows args).compose (pushed (.expr first) p)
      | binary left right =>
        simp only [beneath]
        exact (pushed (.expr right) p).compose (pushed (.expr left) p)
      | dot receiver opt fallback =>
        have spine := (pushed (.expr fallback) p).compose (pushed (.expr receiver) p)
        cases opt with
        | absent =>
          simp only [beneath,bind_ok]
          exact spine
        | present args =>
          simp only [beneath]
          exact (rows args).compose spine
      | comparison first items =>
        cases items with
        | chain atC links =>
          simp only [readAt,deref_val,atC,bind_ok,beneath]
          exact (comparisons links).compose (pushed (.expr first) p)

open parser.declarations.groups

theorem onBranch {id : raw.Group} {g : raw.Clauses} {as' a} {i : Usize}
    (stored : t.groups.val[id.val]? = some g)
    (r : Reads t (.branches g.branches.val) (.branches as')) (whereAt : as'[i.val]? = some a) :
    ∃ c, Tree.branch t id i = .ok c ∧ Reads t (.clause c) (.arm a) := by
  obtain ⟨c,pos,read⟩ := item (branchPairs r) whereAt
  exact ⟨c,by simp [Tree.branch,Tree.clauses,readAt,stored,pos],read⟩

theorem branches {id : raw.Group} {g : raw.Clauses} {ls}
    (stored : t.groups.val[id.val]? = some g)
    (r : Reads t (.branches g.branches.val) (.branches ls)) :
    Builds t p (fun w => Work.group_loop w p id t (alloc.vec.Vec.len g.branches)) (alternatives ls) := by
  rw [armsMap]
  refine reverse ls forArm (fun i w => Work.group_loop w p id t i) ?_ ?_ _
    (by simpa using (branchPairs r).length_eq)
  · funext w
    rw [Work.group_loop]
    simp
  intro j lt e atE
  have pos : j ≠ 0#usize := by simp [eqval];omega
  obtain ⟨c,get,view⟩ := onBranch stored r (i := Slots.dec j) (by simpa [Slots.dec,sub_val] using atE)
  cases view with
  | clause params contents =>
    refine ⟨_,(pushed (.body contents) p).compose (pushed (.head params) p),?_⟩
    rw [order]
    funext w
    rw [Work.group_loop]
    simp [pos,lift,←Slots.dec.eq_def,get,combine]
    rfl

end

end RustM3.Depth
