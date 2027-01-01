import Proofs.M4.SourceSheetProgramsScene

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 Lowering
open RustM3

variable {t : Text} {p : Parsed} {d : raw.Document} {g h : graph.Graph}

namespace Source

open SourceAdmission.SourceFormJobs SourceAdmission.SourceDeclaredJobs
open SourceAdmission.SourceBranches
open SourceImage.Discovery (Job)

variable {base : lower.Region}

/-- An expression whose parts are again expressions, never a block. -/
private inductive Calm (a : raw.Tree) : raw.Node → Prop where
  | intro {n : raw.Node} : (∀ e, a.nodes.val[n.val]? = some e → ∀ m, Job.row m ∈ uses a e.form → Calm a m) →
      (∀ e, a.nodes.val[n.val]? = some e → ∀ j, Job.body j ∉ uses a e.form) → Calm a n

private theorem mem_rows {a : raw.Tree} {b : raw.Bundle} {xs} (h : Fragment.Fields a b xs) :
    SourceAdmission.SourceFormJobs.rows a b = xs.map Job.row := by
  obtain ⟨v,get,rfl⟩ := h
  simp [rows,get]

private theorem calm_leaf {a : raw.Tree} {n : raw.Node} {f s e}
    (h : Fragment.Node a n f s e) (none : uses a f = []) : Calm a n := by
  obtain ⟨_,get⟩ := h
  refine .intro ?_ ?_ <;> intro e read <;> cases Option.some.inj (get.symm.trans read) <;>
    simp [none]

private theorem calm_constant {a : raw.Tree} {n : raw.Node} {v s e}
    (h : Fragment.Node a n (Fragment.constant v) s e) : Calm a n :=
  calm_leaf h (by cases v <;> rfl)

private theorem calm_call {a : raw.Tree} {n callee : raw.Node} {args s e u xs}
    (h : Fragment.Node a n (.Call callee args) s e) (f : Fragment.Name a callee u)
    (r : Fragment.Fields a args xs) (each : ∀ x ∈ xs, Calm a x) : Calm a n := by
  obtain ⟨_,get⟩ := h
  refine .intro ?_ ?_ <;> intro e read <;> cases Option.some.inj (get.symm.trans read)
  · intro m mem
    simp only [uses,mem_rows r,List.mem_cons,List.mem_map] at mem
    rcases mem with eq|⟨x,hit,eq⟩
    · cases eq
      exact calm_leaf f rfl
    cases eq
    exact each _ hit
  · intro j mem
    simp [uses,mem_rows r] at mem

private theorem calm_expression {a : raw.Tree} {n : raw.Node} {b w}
    (h : Fragment.Expression a b n w) : Calm a n := by
  cases h with
  | literal node => exact calm_constant node
  | param node => exact calm_leaf node rfl
  | call node f args => exact calm_call node f args (by simp)

private theorem calm_argument {a : raw.Tree} {n : raw.Node} {w}
    (h : Fragment.Argument a n w) : Calm a n := by
  cases h with
  | one e => exact calm_expression e
  | spread e node =>
    obtain ⟨_,get⟩ := node
    refine .intro ?_ ?_ <;> intro x read <;> cases Option.some.inj (get.symm.trans read)
    · intro m mem
      simp only [uses,List.mem_cons,List.not_mem_nil,or_false] at mem
      cases mem
      exact calm_expression e
    · intro j mem
      simp [uses] at mem

private theorem every {α β : Type} {r : α → β → Prop} {xs ys} (h : List.Forall₂ r xs ys) :
    ∀ x ∈ xs, ∃ y, r x y := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,one⟩
    exact ih x mem

private theorem calm_invocation {a : raw.Tree} {n : raw.Node} {w}
    (h : Fragment.Invocation a n w) : Calm a n := by
  obtain ⟨callee,args,node,f,ns,fields,pairs⟩ := h
  refine calm_call node f fields ?_
  intro x mem
  obtain ⟨_,one⟩ := every pairs x mem
  exact calm_argument one

/-- A scope without declarations whose row is a calm expression. -/
private def Simple (a : raw.Tree) (j : raw.Body) : Prop :=
  ∃ m, Fragment.Scope a j [] m ∧ Calm a m

private theorem scope_rows {a : raw.Tree} {i : raw.Body} {ds n s}
    (h : Fragment.Scope a i ds n) (get : a.bodies.val[i.val]? = some s) :
    s.declarations.val = ds ∧ source_rows a s = [Job.row n] := by
  obtain ⟨x,read,_,opens,decls,out⟩ := h
  cases Option.some.inj (get.symm.trans read)
  exact ⟨decls,by simp [source_rows,mem_rows opens,mem_rows out]⟩

/-- Every pursued scope is the root or has no declarations. -/
private theorem reached {i : raw.Body} {ds n} (root : d.root = some i)
    (top : Fragment.Scope d.tree i ds n) (row : Calm d.tree n)
    (inner : ∀ q ∈ ds, ∀ x ∈ destinations d.tree q, Simple d.tree x) {x}
    (path : Pursued d x) :
    (∀ j, x = .body j → j = i ∨ Simple d.tree j) ∧ ∀ m, x = .row m → Calm d.tree m := by
  induction path with
  | start hit =>
    cases Option.some.inj (root.symm.trans hit)
    exact ⟨fun j eq => .inl (by cases eq; rfl),by simp⟩
  | @field b s j _ get mem ih =>
    have rows : ∃ m, source_rows d.tree s = [Job.row m] ∧ Calm d.tree m := by
      rcases ih.1 b rfl with rfl|⟨m,low,calm⟩
      · exact ⟨n,(scope_rows top get).2,row⟩
      exact ⟨m,(scope_rows low get).2,calm⟩
    obtain ⟨m,eq,calm⟩ := rows
    rw [eq,List.mem_singleton] at mem
    subst j
    exact ⟨by simp,fun k eq => by cases eq; exact calm⟩
  | @member b s q k _ get mem hit ih =>
    refine ⟨fun j eq => .inr ?_,by simp⟩
    cases eq
    rcases ih.1 b rfl with rfl|⟨m,low,_⟩
    · rw [(scope_rows top get).1] at mem
      exact inner q mem k hit
    rw [(scope_rows low get).1] at mem
    simp at mem
  | @operand k e j _ get mem ih =>
    cases ih.2 k rfl with
    | intro parts blocks =>
      refine ⟨fun m eq => ?_,fun m eq => ?_⟩
      · subst eq
        exact (blocks e get m mem).elim
      · subst eq
        exact parts e get m mem

private theorem declared_once {cap profile} {i : raw.Body} {ds n}
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (root : d.root = some i) (top : Fragment.Scope d.tree i ds n) (row : Calm d.tree n)
    (inner : ∀ q ∈ ds, ∀ x ∈ destinations d.tree q, Simple d.tree x) :
    ∀ (j : raw.Body) s, d.tree.bodies.val[j.val]? = some s → s.declarations.val ≠ [] → j = i := by
  intro j s get some
  have path := Expansion.ParserJobs.source_documents.2.2 t cap profile d read clean j s get some
  rcases (reached root top row inner path).1 j rfl with eq|⟨m,low,_⟩
  · exact eq
  exact (some (scope_rows low get).1).elim

private theorem root_free {cap profile} {i : raw.Body} {ds n}
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (root : d.root = some i) (top : Fragment.Scope d.tree i ds n) (row : Calm d.tree n)
    (inner : ∀ q ∈ ds, ∀ x ∈ destinations d.tree q, Simple d.tree x)
    (apart : ∀ q ∈ ds, ∀ x ∈ destinations d.tree q, x ≠ i) :
    i.val ∉ ParserRoom.Registry.assigned d.tree := by
  intro mem
  obtain ⟨k,posted,hit⟩ := List.mem_flatMap.mp mem
  obtain ⟨s,stored,filed⟩ := List.mem_flatMap.mp posted
  obtain ⟨q,decl,same⟩ := List.mem_flatMap.mp filed
  obtain ⟨j,low,rfl⟩ := List.getElem_of_mem stored
  have fits : j ≤ Usize.max := by have := d.tree.bodies.property; omega
  obtain ⟨u,val⟩ : ∃ u : raw.Body, u.val = j := ⟨Usize.ofNatCore j (by scalar_tac),by simp⟩
  have get : d.tree.bodies.val[u.val]? = some d.tree.bodies.val[j] := by
    rw [val]; exact List.getElem?_eq_getElem low
  have eq := declared_once read clean root top row inner u _ get (List.ne_nil_of_mem decl)
  rw [eq] at get
  rw [(scope_rows top get).1] at decl
  cases q with
  | Clauses g =>
    simp only [ParserRoom.Registry.posted,List.mem_singleton] at same
    subst k
    simp only [ParserRoom.Registry.bodies] at hit
    cases at_ : d.tree.groups.val[g.val]? with
    | none => simp [at_] at hit
    | some y =>
      simp only [at_,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil] at hit
      obtain ⟨c,branch,eq⟩ := List.mem_map.mp hit
      exact apart _ decl c.body (by simp [destinations,at_]; exact ⟨c,branch,rfl⟩)
        (UScalar.eq_of_val_eq eq)
  | _ => simp [ParserRoom.Registry.posted] at same

variable {base : lower.Region}

private theorem atom {v x} (h : Lowering.Image base t d g.names (Fragment.constant v) x) :
    Atom x v := by
  cases v <;> cases h <;> constructor

/-- A name of the same spelling has the key of the clause. -/
private theorem reads {n j k u s} (keys : Words.Identifies g.names)
    (linked : CoreView.Linked base t d g) (raw : Fragment.Name d.tree n u)
    (pos : Edge base.nodes n j) (word : Word t g k s) (left : NameAt t u)
    (right : NameAt t s) (same : ident t u = ident t s) : Reads g j k := by
  obtain ⟨x,node,kind,_,_⟩ := nodeRead linked raw pos
  generalize eq : x.term = form at kind
  cases kind with
  | @resolve _ id spelled =>
    have := (Word.equal keys spelled word left right).mpr same
    exact ⟨x,node,by rw [eq,this]⟩

private theorem inner {n j k s w} (keys : Words.Identifies g.names)
    (linked : CoreView.Linked base t d g) (unit : base.unit = 0#usize)
    (raw : Fragment.Expression d.tree true n w)
    (pos : Edge base.nodes n j) (word : Word t g k s) (right : NameAt t s)
    (valid : Elab.ArgAt t w.term)
    (same : ∀ u, w.term = .Nullary u → ident t u = ident t s) : Inner g k j w := by
  cases raw with
  | literal node =>
    obtain ⟨x,at_,kind,_,extent⟩ := nodeRead linked node pos
    exact .constant at_ (atom kind) ⟨_,extent,unit,rfl⟩
  | @call _ callee args u s node named row =>
    obtain ⟨x,at_,kind,_,extent⟩ := nodeRead linked node pos
    generalize eq : x.term = form at kind
    cases kind with
    | call edge bundle =>
      exact .nested at_ eq ⟨_,extent,unit,rfl⟩
        (reads keys linked named edge word valid right (same u rfl)) (noRows linked row bundle)

private theorem slot {n j k s w} (keys : Words.Identifies g.names)
    (linked : CoreView.Linked base t d g) (unit : base.unit = 0#usize)
    (raw : Fragment.Argument d.tree n w)
    (pos : Edge base.nodes n j) (word : Word t g k s) (right : NameAt t s)
    (valid : Elab.ArgAt t w.expression.term)
    (same : ∀ u, w.expression.term = .Nullary u → ident t u = ident t s) : Slot g k j w := by
  cases raw with
  | one e => exact .plain (inner keys linked unit e pos word right valid same)
  | spread e node =>
    obtain ⟨x,at_,kind,_,_⟩ := nodeRead linked node pos
    generalize eq : x.term = form at kind
    cases kind with
    | spread edge => exact .spread at_ eq (inner keys linked unit e edge word right valid same)

private theorem slots {ns js k s ws} (keys : Words.Identifies g.names)
    (linked : CoreView.Linked base t d g) (unit : base.unit = 0#usize)
    (raw : List.Forall₂ (Fragment.Argument d.tree) ns ws)
    (pos : List.Forall₂ (Edge base.nodes) ns js) (word : Word t g k s) (right : NameAt t s)
    (valid : ∀ w ∈ ws, Elab.ArgAt t w.expression.term)
    (same : ∀ w ∈ ws, ∀ u, w.expression.term = .Nullary u → ident t u = ident t s) :
    List.Forall₂ (Slot g k) js ws := by
  induction raw generalizing js with
  | nil => cases pos; exact .nil
  | cons one _ ih =>
    cases pos with
    | cons edge rest =>
      exact .cons (slot keys linked unit one edge word right (valid _ (by simp)) (same _ (by simp)))
        (ih rest (fun w m => valid w (by simp [m])) (fun w m => same w (by simp [m])))

private theorem heads {k n xs ys ws} (unit : base.unit = 0#usize)
    (raw : List.Forall₂ Fragment.Parameter xs ws)
    (slots : Heads.Placed base t d g.names k n xs ys) :
    List.Forall₂ (Binder t g) ys ws ∧ ∀ m q, ys[m]? = some q → Plain k (n+m) q := by
  induction raw generalizing ys n with
  | nil => cases slots; exact ⟨.nil,by simp⟩
  | @cons x w _ _ written _ ih =>
    cases slots with
    | @cons _ _ _ _ q i eq copy rest =>
      obtain ⟨binders,plain⟩ := ih rest
      have one : Binder t g q w ∧ Plain k n q := by
        cases written <;>
          simp only [Heads.Corresponds,Heads.attributes] at copy <;>
          obtain ⟨_,word,rfl⟩ := copy <;>
          exact ⟨⟨_,rfl,⟨_,rfl,unit,rfl⟩,word,rfl⟩,⟨_,_,_,i,eq,rfl,rfl,by simp⟩⟩
      refine ⟨.cons one.1 binders,?_⟩
      intro m r hit
      cases m with
      | zero => cases hit; exact one.2
      | succ m =>
        have := plain m r hit
        rwa [show n+1+m = n+(m+1) by omega] at this

private theorem partner {α β : Type} {r : α → β → Prop} {xs ys} (h : List.Forall₂ r xs ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, r x y := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,by simp,one⟩
    obtain ⟨x,hit,pair⟩ := ih y mem
    exact ⟨x,by simp [hit],pair⟩

private theorem item {n j w ps ws} (keys : Words.Identifies g.names)
    (linked : CoreView.Linked base t d g) (unit : base.unit = 0#usize)
    (raw : Fragment.Expression d.tree false n w) (pos : Edge base.nodes n j)
    (binders : List.Forall₂ (Binder t g) ps ws) (well : Elab.WellNamed t ws)
    (valid : Elab.BodyAt t w.term)
    (bound : ∀ s, w.term = .Reference s → ident t s ∈ names t ws) : Item t g ps j w := by
  cases raw with
  | literal node =>
    obtain ⟨x,at_,kind,_,extent⟩ := nodeRead linked node pos
    exact .constant at_ (atom kind) ⟨_,extent,unit,rfl⟩
  | @param _ u s node =>
    obtain ⟨x,at_,kind,_,extent⟩ := nodeRead linked node pos
    generalize eq : x.term = form at kind
    cases kind with
    | @resolve _ id spelled =>
      obtain ⟨y,mem,same⟩ := List.mem_map.mp (bound u rfl)
      obtain ⟨q,inside,b,bind,_,word,_⟩ := partner binders y mem
      have := (Word.equal keys word spelled (well y mem) valid).mpr same
      exact .read at_ eq ⟨_,extent,unit,rfl⟩ spelled inside bind this

/-- The lowered graph holds the worksheet at the root's address. -/
theorem scene {i w program} {j : graph.Instance} {cap profile} {b : graph.Graph}
    (keys : Words.Identifies g.names) (index : Words.Indexed b.names)
    (fit : Budget 0#usize b t d) (call : lower.append 0#usize t d b = .ok (baseOf 0#usize b,g))
    (linked : CoreView.Linked (baseOf 0#usize b) t d g)
    (read : parser.parse t cap profile = .ok d) (clean : d.diagnostics.errors.val = 0)
    (root : d.root = some i) (form : Fragment.Root d.tree i w)
    (pos : Edge (baseOf 0#usize b).bodies i j) (plan : Elab.Prepared t w program) :
    ∃ x row c, Scene t g j x row c w := by
  obtain ⟨links,rootFree⟩ := ParserRoom.Shells.links read
  have whole : ∀ (x : raw.Body) (y : graph.Instance) a, ParserRoom.Shells.Free d.tree x.val →
      Edge (baseOf 0#usize b).bodies x y → g.bodies.val[y.val]? = some a → a.assignment = none := by
    intro x y a free edge get
    obtain ⟨u,at_,none⟩ := SourceAdmission.source_free_holder index fit call free edge
    cases Option.some.inj (get.symm.trans at_)
    exact none
  have unit : (baseOf 0#usize b).unit = 0#usize := rfl
  have main : ∀ ds n, Fragment.Scope d.tree i ds n → i.val ∉ ParserRoom.Registry.assigned d.tree →
      ∃ x row, g.bodies.val[j.val]? = some x ∧ Edge (baseOf 0#usize b).nodes n row ∧
        CoreView.Declarations (baseOf 0#usize b) t d.tree g j ds x.properties.val ∧
        Main g x x.properties.val row := by
    intro ds n top free
    obtain ⟨x,at_,block,pending,module,opens,decls,row,out,edge⟩ := scopeRead linked top pos
    obtain ⟨s,get,_⟩ := top
    obtain ⟨y,same,kind,params,arms⟩ := linked.untouched _ _ get _ pos
      (fun mem => free (ParserRoom.Registry.mem_touched.mp mem))
    cases Option.some.inj (at_.symm.trans same)
    exact ⟨x,row,at_,edge,decls,⟨⟨pending,block,module,opens,whole i j x (rootFree i root) pos at_⟩,
      kind,params,arms,rfl,out⟩⟩
  cases form with
  | @literal n v s top node =>
    have free := root_free read clean root top (calm_constant node) (by simp) (by simp)
    obtain ⟨x,row,at_,edge,decls,out⟩ := main _ _ top free
    obtain ⟨y,seen,kind,_,_⟩ := nodeRead linked node edge
    have empty : x.properties.val = [] := by
      generalize h : x.properties.val = ms at decls
      cases decls; rfl
    exact ⟨x,row,none,.literal at_ (empty ▸ out) seen (atom kind)⟩
  | @call k n w top group written =>
    cases program with
    | Literal => exact plan.elim
    | Call _ _ _ =>
    have source : Elab.SourceFacts t w := plan.1.source
    have closed : Closed t w none := plan.1.closed
    obtain ⟨y,c,get,ordinary,mark,hidden,branches,branch⟩ := group
    obtain ⟨m,under,body⟩ := branch.row
    have target : ∀ q ∈ [raw.Declaration.Clauses k], ∀ x ∈ destinations d.tree q, x = c.body := by
      intro q mem x hit
      cases List.mem_singleton.mp mem
      simpa [destinations,get,branches] using hit
    have apart : c.body ≠ i := by
      intro eq
      obtain ⟨s,at_,_,_,decls,_⟩ := top
      obtain ⟨u,atU,_,_,none,_⟩ := under
      rw [eq,at_] at atU
      cases Option.some.inj atU
      rw [decls] at none
      contradiction
    have free := root_free read clean root top (calm_invocation written)
      (fun q mem x hit => by rw [target q mem x hit]; exact ⟨m,under,calm_expression body⟩)
      (fun q mem x hit => by rw [target q mem x hit]; exact apart)
    obtain ⟨x,row,at_,edge,decls,out⟩ := main _ _ top free
    generalize props : x.properties.val = ms at decls out
    cases decls with
    | @cons _ member _ _ head tail =>
    cases tail
    cases head with
    | @group _ _ _ _ _ word id a stored front entry spelled seen layout _ =>
    cases Option.some.inj (get.symm.trans stored)
    rw [branches] at front
    cases front
    obtain ⟨arms,shape⟩ := layout
    rw [ordinary] at shape
    obtain ⟨kind,arm,one,self,params⟩ := shape
    rw [branches,one] at arms
    cases arms with
    | cons pair rest =>
    have place : Edge (baseOf 0#usize b).bodies c.body id := by rw [←self]; exact pair.1
    obtain ⟨b',at',block,pending,module,opens,none,item_,lone,atItem⟩ :=
      scopeRead linked under place
    cases Option.some.inj (seen.symm.trans at')
    have empty : a.properties.val = [] := by
      generalize h : a.properties.val = ms at none
      cases none; rfl
    obtain ⟨ps,atPs,pairs⟩ := branch.parameters
    obtain ⟨k',ys,where_,values,placed⟩ := linked.tables.heads _ _ atPs
    have same : k' = a.parameters := by
      apply UScalar.eq_of_val_eq
      rw [where_,←params]
      exact pair.2.1.symm
    subst same
    obtain ⟨binders,plain⟩ := heads unit pairs placed
    obtain ⟨f,args,call_,named,ns,fields,each⟩ := written
    obtain ⟨z,atRow,form,site,_⟩ := nodeRead linked call_ edge
    generalize eq : z.term = term at form
    cases form with
    | @call _ _ callee rows toCallee toRows =>
    obtain ⟨js,bundle,order⟩ := rowRead linked fields toRows
    have spelledAt : Word t g word w.name := by rw [←branch.id]; exact spelled
    refine ⟨x,row,some ⟨member,⟨j,word,some ⟨(baseOf 0#usize b).unit,c.name⟩,id,y.public,
      Heads.At (baseOf 0#usize b) y.marker⟩,a,ys.val,item_,callee,rows,js⟩,.call at_ out ?_⟩
    exact {
      member := entry, owner := rfl, site := ⟨_,rfl,rfl,branch.id⟩, hidden := hidden,
      mark := by simp [Heads.At,mark], word := spelledAt, body := seen,
      proc := ⟨⟨pending,block,module,opens,whole _ _ a (links.arms _ (List.mem_of_getElem? get) c
        (by simp [branches])) place seen⟩,kind,⟨arm,one,self,params⟩,empty,lone⟩,
      head := ⟨⟨ys,values,rfl⟩,binders,fun n q hit => by simpa using plain n q hit⟩,
      item := item keys linked unit body atItem binders source.parameters source.body closed.bound,
      call := ⟨⟨z,atRow,eq,⟨_,site,unit,rfl⟩⟩,
        reads keys linked named toCallee spelledAt source.useSite source.decl closed.callee,bundle,
        slots keys linked unit each order spelledAt source.decl source.args closed.nested⟩,
      apart := fun eq => apart (UScalar.eq_of_val_eq (by
        have one := place; have two := pos
        simp only [Edge] at one two
        have := congrArg UScalar.val eq
        simp only at this
        omega)) }

end Source

end RustM4.Sheet.SourceSheetPrograms
