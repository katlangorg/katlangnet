import Proofs.M4.SourceSheetProgramsOrder
import Proofs.M4.SourceSheetProgramsFinal
import Proofs.M4.ResolutionPlacement
import Proofs.M4.CompletedIndex
import Proofs.M4.LiftIndex

/-! The capture index after `Scopes.complete`. It records the final head
of the clause, so a rewritten parameter use finds its binder. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 Ownership

variable {t : Text} {p : Parsed} {d : raw.Document} {g h : graph.Graph} {l : Loaded}
  {m : budget.Meter} {s r : Analysis} {u v : scope.Scopes} {w : syntax.Worksheet}

private theorem flat_expansion {xs : List graph.Pattern} (bare : ∀ q ∈ xs, Patterns.child q = none) :
    Patterns.Expansion h xs xs := by
  induction xs with
  | nil => exact .empty
  | cons q qs ih =>
    have one := Patterns.Expansion.node (g := h) (p := q) (ps := qs) (children := []) (below := [])
      (by simp [Patterns.Contents,bare q List.mem_cons_self]) .empty
      (ih fun z hit => bare z (List.mem_cons_of_mem _ hit))
    simpa using one

private theorem found {i : Usize} {n : Usize} {b : graph.Capture} {ps : List graph.Pattern} {q}
    (hit : q ∈ ps) (kind : q.kind = .Bind b) (same : b.name = n) :
    ∃ x, Ownership.pick i i n (ps.filterMap named) = some x := by
  induction ps with
  | nil => simp at hit
  | cons z zs ih =>
    rcases List.mem_cons.mp hit with rfl|rest
    · exact ⟨⟨b,q.written,q.origin⟩,by simp [named,kind,Ownership.pick,same]⟩
    cases form : named z with
    | none => simpa [form] using ih rest
    | some pair =>
      obtain ⟨k,y⟩ := pair
      obtain ⟨x,eq⟩ := ih rest
      by_cases this : n = k
      · exact ⟨y,by simp [form,Ownership.pick,this]⟩
      exact ⟨x,by simpa [form,Ownership.pick,this] using eq⟩

section

variable {a : Analysis} {n : graph.Node} {k : graph.Member}

private theorem expr_moves {w} (x : Expr t g {a with scopes := u} k true n w) :
    Expr t g {a with scopes := v} k true n w := by
  obtain ⟨x,read,site,leaf⟩ := x
  refine ⟨x,read,site,?_⟩
  generalize x.term = term at leaf ⊢
  generalize w.term = expected at leaf ⊢
  generalize role : true = flag at leaf ⊢
  cases leaf with
  | constant a => exact .constant a
  | read => cases role
  | nested callee row => exact .nested callee row

private theorem supply_moves {w} (x : Supply t g {a with scopes := u} k n w) :
    Supply t g {a with scopes := v} k n w := by
  unfold Supply at x ⊢
  split at x
  next yes =>
    rw [ite_eq_left yes]
    obtain ⟨x,child,site,read,term,below⟩ := x
    exact ⟨x,child,site,read,term,expr_moves below⟩
  next no => rw [ite_eq_right no]; exact expr_moves x

/-- Only the parameter use in the clause reads the scopes. -/
private theorem body_moves {w} (x : Expr t g {a with scopes := u} k false n w)
    (bound : ∀ p proc i s, a.program.members.val[k.val]? = some p →
      a.program.bodies.val[p.body.val]? = some proc → w.term = .Reference s → Word t g i s →
      ∃ l hit, v.levels.val[p.body.val]? = some l ∧ Entry v.captures (Access.binderHead l proc) i hit) :
    Expr t g {a with scopes := v} k false n w := by
  obtain ⟨x,read,site,leaf⟩ := x
  refine ⟨x,read,site,?_⟩
  generalize x.term = term at leaf ⊢
  generalize w.term = expected at leaf bound ⊢
  generalize role : false = flag at leaf ⊢
  cases leaf with
  | constant a => exact .constant a
  | nested => cases role
  | read use =>
    obtain ⟨p,proc,i,x,_,_,member,body,origin,get,form,word,_⟩ := use
    obtain ⟨l,hit,at_,entry⟩ := bound p proc _ _ member body rfl word
    exact .read ⟨p,proc,i,x,l,hit,member,body,origin,get,form,word,at_,entry⟩

end
/-- Settlement moves no level and rewrites no head. -/
theorem settled_levels {s o : scope.Scopes} (u : Settlement.Updates s o) :
    s.order = o.order ∧ s.captures = o.captures ∧ s.indexed = o.indexed ∧
      ∀ i j e, Stands o i j e → Stands s i j e := by
  induction u with
  | refl => exact ⟨rfl,rfl,rfl,fun _ _ _ h => h⟩
  | promoted _ _ ih | excluded _ _ ih => exact ih
  | @flag s _ id old _ read ih =>
    refine ⟨ih.1,ih.2.1,ih.2.2.1,?_⟩
    intro i j e h
    obtain ⟨l',at_,up,way⟩ := ih.2.2.2 i j e h
    have inside := (List.getElem?_eq_some_iff.mp read).1
    by_cases same : id.val = i.val
    · rw [← same] at at_
      cases Option.some.inj (read.symm.trans at_)
      refine ⟨{old with uncertain_open := true},?_,up,way⟩
      simp only [locate,RustM3.write_val]
      rw [← same]
      exact List.getElem?_set_self inside
    refine ⟨l',?_,up,way⟩
    simp only [locate,RustM3.write_val]
    rw [List.getElem?_set_ne same]
    exact at_

private theorem indexed_size (start : Started l m s) (root : l.root = some 0#usize) :
    s.scopes.indexed.val.length = l.program.patterns.val.length := by
  obtain ⟨base,math,initial,entered,_,first,_,_,_,path,_,_,same,_⟩ := start.look.owners
  rw [root] at path
  obtain ⟨_,_,path⟩ := path
  rw [same,stable_size path,first.flags]

private theorem binders_bare {ps : List graph.Pattern} {ws : List syntax.Parameter}
    (x : List.Forall₂ (Binder t g) ps ws) : ∀ q ∈ ps, Patterns.child q = none := by
  induction x with
  | nil => simp
  | cons one _ ih =>
    intro q hit
    rcases List.mem_cons.mp hit with rfl|later
    · obtain ⟨b,kind,_⟩ := one
      simp [Patterns.child,kind]
    exact ih q later

/-- The completed index finds the binder of the use in the clause. -/
theorem Started.covered {y row c} (e : Loads t p d g l y row c) (start : Started l m s)
    (settle : Settlement.Updates r.scopes s.scopes)
    (stable : Access.Placement.Stable l.program r.program) (rooted : r.root = l.root)
    (grown : l.program.patterns.val <+: r.program.patterns.val)
    (drawn : ∃ u, Presents t g {r with scopes := u} p.worksheet)
    (done : scope.Scopes.complete r.scopes r.program = .ok u) :
    Presents t g {r with scopes := u} p.worksheet ∧
      (c.isSome → Aligned u.captures ∧ Directory r.program u) := by
  obtain ⟨u0,embeds,id,root,ps,row',rootAt,body,pending,opens,params,none_,out,content⟩ := drawn
  have scene := e.scene
  have plan := e.plan
  have narrow := e.narrow
  generalize p.worksheet = ws at content scene plan narrow ⊢
  cases scene with
  | literal =>
    exact ⟨⟨embeds,id,root,ps,row',rootAt,body,pending,opens,params,none_,out,content⟩,by simp⟩
  | @call d' w at_ main clause =>
  obtain ⟨m',members,p',proc,params',item,call,callee,args,nodes,member,bodyAt,site,word,mark,kind,
    pend,block,props,opens',mod,head,binders,output,expr,rest⟩ := content
  obtain ⟨rowAt,callSite,form,target,argsAt,each⟩ := rest
  have zero : id = 0#usize := by
    have := rootAt.symm.trans (rooted.trans e.root)
    exact Option.some.inj this
  subst zero
  -- The clause keeps its place.
  have same : root.properties = y.properties := by
    have fields := congrArg (fun xs => xs[(0#usize : Usize).val]?) stable.fields
    simp only [List.getElem?_map] at fields
    rw [at_,show r.program.bodies.val[(0#usize : Usize).val]? = some root from body,Option.map_some,
      Option.map_some] at fields
    have eq := congrArg (fun b : graph.Algorithm => b.properties) (Option.some.inj fields)
    exact eq
  have here : m' = d'.member := by
    have := members.symm.trans ((congrArg (fun v => v.val) same).trans main.members)
    exact (List.cons.inj this).1
  subst here
  have prop : p' = d'.prop := by
    have : l.program.members.val[d'.member.val]? = some p' := by rw [← stable.members]; exact member
    exact Option.some.inj (this.symm.trans clause.member)
  subst prop
  have level := start.leveled e.root (Scene.route (k := d'.prop.name) (.call at_ main clause)
    (by intro d h; cases h; rfl)) e.blank
  obtain ⟨order,captures,indexed,stands⟩ := settled_levels settle
  have bare := binders_bare binders
  have few : params'.val.length ≤ 1000000 := by rw [binders.length_eq]; exact narrow w rfl
  have big : 4294967295 ≤ Usize.max := by scalar_tac
  have top : HeadWidth r.program 0#usize 0 :=
    ⟨root,[],body,⟨ps,params,by rw [none_]; exact .empty⟩,rfl,by omega⟩
  have low : HeadWidth r.program d'.prop.body params'.val.length :=
    ⟨proc,params'.val,bodyAt,⟨params',head,flat_expansion bare⟩,rfl,by omega⟩
  have names : r.scopes.captures.entries.val.length ≤ 1000000 := by
    rw [captures]
    refine level.names.trans ?_
    simp only [Cast.count,Option.map_some,Option.getD_some]
    rw [clause.head.binders.length_eq]
    exact narrow w rfl
  obtain ⟨u',again,aligned,up⟩ := Ownership.update (g := r.program) (s := r.scopes)
    (sizes := [0,params'.val.length])
    (by rw [captures]; exact start.look.tables.binders)
    (by
      have old := Directory.grow start.look.directory grown
      intro i
      have := old i
      unfold Recorded at this ⊢
      rw [captures,indexed]
      exact this)
    (by rw [indexed,indexed_size start e.root]; exact grown.length_le)
    (by
      rw [order,level.order]
      exact .cons top (.cons low .nil))
    (by simp only [List.sum_cons,List.sum_nil]; omega)
  cases Result.ok_injective (again.symm.trans done)
  refine ⟨⟨embeds,_,root,ps,row',rootAt,body,pending,opens,params,none_,out,_,members,_,proc,params',
    item,call,callee,args,nodes,member,bodyAt,site,word,mark,kind,pend,block,props,opens',mod,head,
    binders,output,body_moves expr ?_,rowAt,callSite,form,target,argsAt,
    each.imp fun _ _ => supply_moves⟩,fun _ => ⟨aligned,up.index.directory⟩⟩
  intro p'' proc' i s' member' body' reads spelled
  cases Option.some.inj (member.symm.trans member')
  cases Option.some.inj (bodyAt.symm.trans body')
  obtain ⟨l',placed,_,way⟩ := stands _ _ _ (level.inner _ rfl)
  have kept : u.levels.val[d'.prop.body.val]? = some l' := by
    rw [up.levels,List.getElem?_append_left (List.getElem?_eq_some_iff.mp placed).1]
    exact placed
  have marked := up.index.current d'.prop.body proc (by rw [order,level.order]; simp) bodyAt
  have record := up.index.directory proc.parameters
  rw [ite_eq_left marked] at record
  obtain ⟨qs,at',exact_⟩ := record
  cases flat_names head bare at'
  obtain ⟨program,plan⟩ := plan
  cases program with
  | Literal => exact plan.elim
  | Call =>
  obtain ⟨ready,_⟩ := plan
  obtain ⟨z,mem,eq⟩ := List.mem_map.mp (ready.closed.bound s' reads)
  obtain ⟨q,hit,b,bind,_,title,_⟩ := partner binders z mem
  have valid := ready.source.body
  rw [reads] at valid
  have one := (Word.equal e.keys title spelled (ready.source.parameters z mem) valid).mpr eq
  obtain ⟨x,chosen⟩ := found hit bind one
  refine ⟨l',x,kept,?_⟩
  have mine : Access.binderHead l' proc = proc.parameters := by simp [Access.binderHead,way]
  rw [mine]
  exact (exact_ i x).mp chosen

section

open Structural

variable {a : Analysis} {m : graph.Member} {n : graph.Node}

private theorem target_low {k} (x : Target a m n) : Low a.program (.Expr n) k := by
  obtain ⟨_,y,_,_,read,form,_⟩ := x
  exact bare_leaf read (by rw [form]; exact .read _)

private theorem expr_low {role w} (x : Expr t g a m role n w) : Low a.program (.Expr n) 2 := by
  obtain ⟨y,read,_,leaf⟩ := x
  generalize form : y.term = e at leaf
  generalize w.term = e' at leaf
  cases leaf with
  | constant atom => exact bare_leaf read (by rw [form]; exact flat_atom atom)
  | read =>
    refine .leaf read fun xs eq => ?_
    rw [form] at eq ⊢
    cases Option.some.inj eq
    rfl
  | nested callee row =>
    exact .call read form (target_low callee) (bundle_low row (by simp))

private theorem supply_low {w} (x : Supply t g a m n w) : Low a.program (.Expr n) 3 := by
  unfold Supply at x
  split at x
  · obtain ⟨y,_,_,read,form,below⟩ := x
    exact .spread read form (expr_low below)
  exact (expr_low x).mono (by omega)

private theorem supplies_low {ns ws} (x : List.Forall₂ (Supply t g a m) ns ws) :
    ∀ n ∈ ns, Low a.program (.Expr n) 3 := by
  induction x with
  | nil => simp
  | cons head _ ih =>
    intro n hit
    rcases List.mem_cons.mp hit with rfl|later
    · exact supply_low head
    · exact ih n later

/-- A presented worksheet lies close to its root. -/
theorem presented_low (x : Presents t g a w) (root : a.root = some 0#usize)
    (blank : ∃ u, a.program.patterns.val[0]? = some u ∧ u.val = [])
    (kind : ∀ y, a.program.bodies.val[(0#usize : Usize).val]? = some y → y.kind = .Inferred) :
    Low a.program (.Body 0#usize) 7 := by
  obtain ⟨_,id,y,ps,row,rootAt,body,_,opens,params,none_,out,content⟩ := x
  cases Option.some.inj (rootAt.symm.trans root)
  obtain ⟨u,zero,nil⟩ := blank
  have empty : ∀ k, Low a.program (.Patterns 0#usize) (k+1) := fun k =>
    .patterns (v := u) (by simpa using zero) (by simp [nil])
  have below : (∀ m ∈ y.properties.val, ∀ p, a.program.members.val[m.val]? = some p →
      Low a.program (.Body p.body) 6) ∧ Low a.program (.Expr row) 5 := by
    cases w with
    | Literal v =>
      obtain ⟨props,z,read,atom⟩ := content
      exact ⟨by rw [props]; simp,bare_leaf read (flat_atom atom)⟩
    | Application w =>
      obtain ⟨m',members,p',proc,params',item,call,callee,args,nodes,member,bodyAt,_,_,_,sort,
        _,_,props,opens',_,head,binders,output,expr,rowAt,_,form,target,argsAt,each⟩ := content
      refine ⟨?_,.call (k := 4) rowAt form (target_low target) (bundle_low ⟨nodes,argsAt,rfl⟩
        (supplies_low each))⟩
      rw [members]
      intro m hit p read
      cases List.mem_singleton.mp hit
      cases Option.some.inj (read.symm.trans member)
      refine .body bodyAt (by simp [payload,sort]) (by rw [props]; simp)
        (bundle_low (k := 4) opens' (by simp)) (bundle_low (k := 4) output ?_)
        (.patterns head fun q hit => ?_)
      · intro n hit
        cases List.mem_singleton.mp hit
        exact (expr_low expr).mono (by omega)
      · obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp hit
        obtain ⟨b,bind⟩ : ∃ b, q.kind = .Bind b := by
          clear get
          generalize params'.val = qs at hit binders
          generalize w.parameters.val = ws at binders
          induction binders with
          | nil => simp at hit
          | cons one _ ih =>
            rcases List.mem_cons.mp hit with rfl|later
            · obtain ⟨b,bind,_⟩ := one; exact ⟨b,bind⟩
            exact ih later
        simp only [subgroup,bind,bare]
        exact empty _
  refine .body body (by simp [payload,kind y body]) below.1 (bundle_low (k := 5) opens (by simp))
    (bundle_low (k := 5) out ?_) (.patterns params (by simp [none_]))
  intro n hit
  cases List.mem_singleton.mp hit
  exact below.2

end

end RustM4.Sheet.SourceSheetPrograms
