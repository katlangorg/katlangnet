import Proofs.M4.SourceSheetProgramsOpening

/-! The lexical levels of a worksheet. The traversal enters the root and
then the clause. Nothing below their rows is an algorithm. -/

namespace RustM4.Sheet.SourceSheetPrograms

open Aeneas.Std katlang_kernel RustM2 Ownership

variable {t : Text} {g : graph.Graph} {p : prelude.Prelude} {s u v : scope.Scopes} {k : graph.Name}
  {n : graph.Node} {x : graph.Algorithm} {row : graph.Node} {c : Option Cast} {w : syntax.Worksheet}

theorem paired {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} {i : Nat} {x}
    (pairs : List.Forall₂ R xs ys) (at_ : xs[i]? = some x) : ∃ y, ys[i]? = some y ∧ R x y := by
  induction pairs generalizing i with
  | nil => simp at at_
  | cons one _ ih =>
    cases i with
    | zero => cases at_; exact ⟨_,rfl,one⟩
    | succ i => exact ih at_

theorem partner {α β : Type} {R : α → β → Prop} {xs ys} (h : List.Forall₂ R xs ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp
  | cons one _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,by simp,one⟩
    obtain ⟨x,hit,pair⟩ := ih y mem
    exact ⟨x,by simp [hit],pair⟩

/-- A level with its parent and the way into it. -/
def Stands (s : scope.Scopes) (i j : graph.Instance) (e : scope.Ingress) : Prop :=
  ∃ l, s.levels.val[i.val]? = some l ∧ l.parent = some j ∧ l.ingress = some e

/-- Tasks below the rows. They enter no algorithm. -/
inductive Quiet (g : graph.Graph) (k : graph.Name) : scope.Task → Prop where
  | visit {n r} : Tame g k n → Quiet g k (.Visit n r)
  | children {n r i} : Tame g k n → Quiet g k (.Children n r i)

private theorem child_tame {e xs y z} (h : Tame g k n) (read : g.nodes.val[n.val]? = some e)
    (order : children g e.term = some xs) (hit : (y,z) ∈ xs) : Tame g k y := by
  cases h with
  | leaf get flat =>
    cases Option.some.inj (read.symm.trans get)
    generalize e.term = f at flat order
    cases flat <;> (cases order; simp at hit)
  | call get form callee row each =>
    cases Option.some.inj (read.symm.trans get)
    obtain ⟨v,at_,rfl⟩ := row
    rw [form] at order
    simp only [children,at_,Option.map_some,Option.some.injEq] at order
    subst order
    rcases List.mem_cons.mp hit with eq|rest
    · cases eq
      exact callee.tame
    obtain ⟨⟨a,i⟩,mem,eq⟩ := List.mem_map.mp rest
    cases eq
    exact each _ (List.fst_mem_of_mem_zipIdx mem)
  | spread get form below =>
    cases Option.some.inj (read.symm.trans get)
    rw [form] at order
    cases order
    cases List.mem_singleton.mp hit
    exact below

private theorem continues_tame {e r next} (h : Tame g k n) (read : g.nodes.val[n.val]? = some e)
    (bound : continues g p n r e.term = some next) : next = .Children n r 0#usize := by
  cases h with
  | leaf get flat =>
    cases Option.some.inj (read.symm.trans get)
    generalize e.term = f at flat bound
    cases flat <;> (cases bound; rfl)
  | call get form _ _ _ =>
    cases Option.some.inj (read.symm.trans get)
    rw [form] at bound
    cases bound; rfl
  | spread get form _ =>
    cases Option.some.inj (read.symm.trans get)
    rw [form] at bound
    cases bound; rfl

private theorem quiet_step {y ts us} (calm : Quiet g k y) (rest : ∀ z ∈ ts, Quiet g k z)
    (event : Event g p s ts y u us) :
    (∀ z ∈ us, Quiet g k z) ∧ u.order = s.order ∧ u.captures = s.captures ∧
      ∀ i j e, Stands s i j e → Stands u i j e := by
  cases calm with
  | @visit m r tame =>
    cases event with
    | present => exact ⟨rest,rfl,rfl,fun _ _ _ h => h⟩
    | occurrence read openSite here bound record =>
      cases continues_tame tame read bound
      refine ⟨?_,record.order,record.binders,?_⟩
      · intro z hit
        rcases List.mem_cons.mp hit with rfl|later
        · exact .children tame
        exact rest z later
      rintro i j e ⟨l',at_,parent,way⟩
      obtain ⟨v,_,levels⟩ := record.levels
      unfold Stands
      rw [levels]
      by_cases same : r.owner.val = i.val
      · rw [← same] at at_ ⊢
        cases Option.some.inj (here.symm.trans at_)
        exact ⟨_,List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1,parent,way⟩
      exact ⟨l',(List.getElem?_set_ne same).trans at_,parent,way⟩
  | children tame =>
    cases event with
    | last => exact ⟨rest,rfl,rfl,fun _ _ _ h => h⟩
    | @child _ e xs y pos r i j read order index advance =>
      refine ⟨?_,rfl,rfl,fun _ _ _ h => h⟩
      have under : Tame g k y := by
        have hit := List.mem_of_getElem? index
        cases pos <;> exact child_tame tame read order hit
      intro z hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact .visit under
      rcases List.mem_cons.mp later with rfl|later
      · exact .children tame
      exact rest z later

private theorem written_rows {i : graph.Instance} {a : graph.Algorithm} {nodes rows}
    (read : g.bodies.val[i.val]? = some a) (output : Bundle g a.output nodes)
    (loose : ∀ m ∈ a.properties.val, ∀ q b, g.members.val[m.val]? = some q →
      g.bodies.val[q.body.val]? = some b → b.assignment = none)
    (wr : Written g i rows) : ∀ r ∈ rows, r.value ∈ nodes := by
  obtain ⟨b,ns,j,left,right,at_,out,weave,tail,rfl⟩ := wr
  cases Option.some.inj (read.symm.trans at_)
  obtain ⟨v,one,rfl⟩ := output
  obtain ⟨v',two,rfl⟩ := out
  cases Option.some.inj (one.symm.trans two)
  have none_ : ∀ {ms a b rs}, Woven g i v.val ms a b rs →
      (∀ m ∈ ms, ∀ q b, g.members.val[m.val]? = some q →
        g.bodies.val[q.body.val]? = some b → b.assignment = none) → rs = [] := by
    intro ms a b rs run
    induction run with
    | nil => exact fun _ => rfl
    | skip _ _ _ _ ih => exact fun h => ih fun m hit => h m (List.mem_cons_of_mem _ hit)
    | holder member body before _ _ _ _ =>
      intro h
      have := h _ List.mem_cons_self _ _ member body
      simp [beforeAssignment,this] at before
  have each : ∀ {j xs rs}, Consecutive i j xs rs → ∀ r ∈ rs, r.value ∈ xs := by
    intro j xs rs run
    induction run with
    | endAt => simp
    | next _ ih =>
      intro r hit
      rcases List.mem_cons.mp hit with rfl | rest
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih r rest)
  rw [none_ weave loose]
  intro r hit
  exact List.mem_of_mem_drop (each tail r (by simpa using hit))

/-- The number of names that the clause declares. -/
def Cast.count (c : Option Cast) : Nat := ((c.map fun d => d.params.length).getD 0)

/-- Where the traversal stands. -/
inductive Phase (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) (x : graph.Algorithm)
    (k : graph.Name) (c : Option Cast) : scope.Scopes → Jobs → Prop where
  | start : Phase g p s x k c s (firstTask p 0#usize x)
  | wait {d u ts} : c = some d → u.order.val = [0#usize] → Stands u 0#usize p.owner .Root →
      u.captures.entries.val.length = 0 →
      (∀ l, u.levels.val[d.prop.body.val]? = some l → l.ingress = none) →
      (∀ y ∈ ts, Quiet g k y) →
      Phase g p s x k c u (.Enter ⟨d.prop.body,0#usize,.Member d.member,d.proc.parameters⟩ :: ts)
  | done {u ts} : u.order.val = 0#usize :: (c.map fun d => d.prop.body).toList →
      Stands u 0#usize p.owner .Root →
      (∀ d, c = some d → Stands u d.prop.body 0#usize (.Member d.member)) →
      u.captures.entries.val.length ≤ Cast.count c →
      (∀ y ∈ ts, Quiet g k y) → Phase g p s x k c u ts

/-- Plain binders are their own names. -/
theorem flat_names {i : graph.Patterns} {v : alloc.vec.Vec graph.Pattern} {ps}
    (at_ : g.patterns.val[i.val]? = some v) (bare : ∀ q ∈ v.val, Patterns.child q = none)
    (names : NamesAt g i ps) : ps = v.val := by
  obtain ⟨v',read,walk⟩ := names
  cases Option.some.inj (at_.symm.trans read)
  clear read at_
  generalize v.val = xs at walk bare
  induction walk with
  | empty => rfl
  | @node q tail children below rest head _ _ first second =>
    have here := bare q List.mem_cons_self
    simp only [Patterns.Contents,here] at head
    subst head
    rw [first (by simp),second fun q hit => bare q (List.mem_cons_of_mem _ hit)]
    rfl

/-- The levels before the first task. -/
private theorem vacant {base math} (outer : Outer g p base math) (start : Initial s g p base math)
    {i : graph.Instance} {a : graph.Algorithm} {r} (read : g.bodies.val[i.val]? = some a)
    (output : Bundle g a.output [r]) : i ≠ p.owner ∧ i ≠ p.math ∧
      ∀ l, s.levels.val[i.val]? = some l → l.ingress = none := by
  obtain ⟨v,one,eq⟩ := output
  have far : ∀ {j : graph.Instance} {b}, Bare g j b → i ≠ j := by
    rintro j b ⟨at_,⟨u,two,nil⟩,_⟩ rfl
    cases Option.some.inj (read.symm.trans at_)
    cases Option.some.inj (one.symm.trans two)
    rw [eq] at nil
    cases nil
  have first := far outer.bindings
  have second := far outer.module
  refine ⟨first,second,?_⟩
  obtain ⟨l,u,v,_,_,unset,_,_,levels⟩ := start.levels
  intro l' hit
  rw [levels,List.getElem?_set_ne (fun h => second (UScalar.eq_of_val_eq h.symm)),
    List.getElem?_set_ne (fun h => first (UScalar.eq_of_val_eq h.symm))] at hit
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  rw [List.getElem_replicate]
  exact unset

/-- The parts of a scene that the traversal reads. -/
structure Route (g : graph.Graph) (k : graph.Name) (x : graph.Algorithm) (row : graph.Node)
    (c : Option Cast) : Prop where
  body : g.bodies.val[(0#usize : Usize).val]? = some x
  kind : x.kind = .Inferred
  head : x.parameters = 0#usize
  module : x.module = none
  pending : x.pending = false
  opens : Bundle g x.opens []
  output : Bundle g x.output [row]
  tame : Tame g k row
  members : x.properties.val = (c.map fun d => d.member).toList
  inner : ∀ d, c = some d → g.members.val[d.member.val]? = some d.prop ∧
    g.bodies.val[d.prop.body.val]? = some d.proc ∧ Proc g d.prop.body d.proc d.item ∧
    Tame g k d.item ∧ d.prop.body ≠ 0#usize ∧
    ∃ v, g.patterns.val[d.proc.parameters.val]? = some v ∧ v.val = d.params ∧
      ∀ q ∈ v.val, Patterns.child q = none

theorem Scene.route (scene : Scene t g 0#usize x row c w) (key : ∀ d, c = some d → k = d.prop.name) :
    Route g k x row c := by
  cases scene with
  | literal at_ main node atom =>
    exact ⟨at_,main.kind,main.head,main.module,main.pending,main.opens,main.output,
      .leaf node (flat_atom atom),by simp [main.members],by simp⟩
  | call at_ main clause =>
    cases key _ rfl
    refine ⟨at_,main.kind,main.head,main.module,main.pending,main.opens,main.output,
      clause.call.tame,by simp [main.members],?_⟩
    intro d eq
    cases eq
    obtain ⟨v,read,eq⟩ := clause.head.read
    refine ⟨clause.member,clause.body,clause.proc,clause.item.tame,clause.apart,v,read,eq,?_⟩
    intro q hit
    rw [eq] at hit
    obtain ⟨n,get⟩ := List.mem_iff_getElem?.mp hit
    obtain ⟨_,_,_,_,_,kind,_⟩ := clause.head.plain n q get
    simp [Patterns.child,kind]

private theorem quiet_outputs {i : graph.Instance} {ns : List graph.Node} {rows : List scope.Row}
    (tame : ∀ m ∈ ns, Tame g k m) (inside : ∀ r ∈ rows, r.value ∈ ns) :
    ∀ y ∈ rows.map (outputTask i), Quiet g k y := by
  intro y hit
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
  exact .visit (tame _ (inside r mem))

private theorem opened {e a l outer ts jobs} (slot : Fresh g s e a l outer ts)
    (reg : Enrolled g p s e a l outer u jobs) (plain : a.module = none)
    (above : container s e = e.parent) :
    Stands u e.body e.parent e.ingress ∧
    (∀ i j w, i ≠ e.body → Stands s i j w → Stands u i j w) ∧
    ∀ i : graph.Instance, i ≠ e.body → i ≠ e.parent → u.levels.val[i.val]? = s.levels.val[i.val]? := by
  obtain ⟨v',k',cs,_,_,levels,_,_⟩ := reg.placed
  have apart : e.parent.val ≠ e.body.val := fun h =>
    slot.separate (by rw [above]; exact (UScalar.eq_of_val_eq h).symm)
  rw [above] at levels
  have inside := (List.getElem?_eq_some_iff.mp slot.level).1
  have ancestor := slot.ancestor
  rw [above] at ancestor
  have other {i : graph.Instance} (h : i ≠ e.body) : e.body.val ≠ i.val := fun eq =>
    h (UScalar.eq_of_val_eq eq.symm)
  refine ⟨⟨_,by rw [levels,List.getElem?_set_ne apart,List.getElem?_set_self inside],?_,rfl⟩,?_,?_⟩
  · simp [layer,lexical,plain]
  · rintro i j w ne ⟨l',at_,up,way⟩
    unfold Stands
    rw [levels]
    by_cases same : e.parent.val = i.val
    · rw [same] at ancestor
      cases Option.some.inj (ancestor.symm.trans at_)
      exact ⟨{outer with children := cs},by rw [same]; exact List.getElem?_set_self (by
        simpa using (List.getElem?_eq_some_iff.mp at_).1),up,way⟩
    exact ⟨l',by rw [List.getElem?_set_ne same,List.getElem?_set_ne (other ne)]; exact at_,up,way⟩
  intro i one two
  rw [levels,List.getElem?_set_ne (fun h => two (UScalar.eq_of_val_eq h.symm)),
    List.getElem?_set_ne (other one)]

theorem phase_step {base math y ts us} (outer : Outer g p base math)
    (start : Initial s g p base math) (way : Route g k x row c)
    (blank : ∃ u, g.patterns.val[0]? = some u ∧ u.val = [])
    (old : Phase g p s x k c u (y :: ts)) (event : Event g p u ts y v us) :
    Phase g p s x k c v us := by
  generalize tasks : y :: ts = js at old
  cases old with
  | start =>
    cases tasks
    obtain ⟨apart,_,unset⟩ := vacant outer start way.body way.output
    cases event with
    | shared seen taken => exact (taken (unset _ seen)).elim
    | openLevel slot placed registered =>
      rename_i a l out jobs
      cases Option.some.inj (way.body.symm.trans slot.body)
      obtain ⟨root,_,rest⟩ := opened slot registered way.module rfl
      have order := registered.order
      rw [start.order] at order
      obtain ⟨ps,names,count⟩ := registered.captures
      obtain ⟨z,zero,nil⟩ := blank
      have none_ := flat_names (v := z) (by simpa [way.head] using zero) (by simp [nil]) names
      rw [start.noInput,none_,nil] at count
      obtain ⟨v',k',cs,_,_,_,rows,tasks⟩ := registered.placed
      have loose : ∀ m ∈ x.properties.val, ∀ q b, g.members.val[m.val]? = some q →
          g.bodies.val[q.body.val]? = some b → b.assignment = none := by
        intro m hit q b one two
        rw [way.members] at hit
        cases c with
        | none => simp at hit
        | some d =>
          cases List.mem_singleton.mp hit
          obtain ⟨member,body,proc,_⟩ := way.inner d rfl
          cases Option.some.inj (member.symm.trans one)
          cases Option.some.inj (body.symm.trans two)
          exact proc.whole
      have outputs := quiet_outputs (k := k) (i := 0#usize) (ns := [row])
        (fun m hit => by cases List.mem_singleton.mp hit; exact way.tame)
        (written_rows way.body way.output loose rows)
      unfold adopted at tasks
      simp only [way.kind] at tasks
      obtain ⟨targets,opens,rfl⟩ := tasks
      obtain ⟨o,one,nil'⟩ := way.opens
      obtain ⟨o',two,rfl⟩ := opens
      cases Option.some.inj (one.symm.trans two)
      rw [List.append_nil,orderTasks,nil',way.members]
      cases c with
      | none =>
        exact .done (by simpa using order) root (by simp) (by simpa [Cast.count] using count)
          (by simpa using outputs)
      | some d =>
        obtain ⟨member,body,proc,_,ne,_⟩ := way.inner d rfl
        obtain ⟨v1,out',_⟩ := proc.output
        obtain ⟨far,_,bare⟩ := vacant outer start body proc.output
        have here : propertyTask g 0#usize d.member =
            some (.Enter ⟨d.prop.body,0#usize,.Member d.member,d.proc.parameters⟩) := by
          simp [propertyTask,member,body,beforeAssignment,proc.whole]
        simp only [List.map_nil,List.nil_append,Option.map_some,Option.toList_some,
          List.filterMap_cons,here,List.filterMap_nil,List.cons_append]
        refine .wait rfl (by simpa using order) root (by simpa using count) ?_ outputs
        intro l' hit
        rw [rest _ ne far] at hit
        exact bare l' hit
  | wait clause order root names unset calm =>
    cases tasks
    obtain ⟨member,body,proc,tame,ne,v0,params,eq,bare⟩ := way.inner _ clause
    cases event with
    | shared seen taken => exact (taken (unset _ seen)).elim
    | openLevel slot placed registered =>
      rename_i d a l out jobs
      cases Option.some.inj (body.symm.trans slot.body)
      obtain ⟨here,stay,_⟩ := opened slot registered proc.module rfl
      have order' := registered.order
      rw [order] at order'
      obtain ⟨ps,at_,count⟩ := registered.captures
      have all := flat_names (v := v0) params bare at_
      rw [names,all,eq] at count
      obtain ⟨v',k',cs,_,_,_,rows,tasks⟩ := registered.placed
      have outputs := quiet_outputs (k := k) (i := d.prop.body) (ns := [d.item])
        (fun m hit => by cases List.mem_singleton.mp hit; exact tame)
        (written_rows body proc.output (by simp [proc.members]) rows)
      unfold adopted at tasks
      simp only [proc.kind] at tasks
      obtain ⟨targets,opens,rfl⟩ := tasks
      obtain ⟨o,one,nil'⟩ := proc.opens
      obtain ⟨o',two,rfl⟩ := opens
      cases Option.some.inj (one.symm.trans two)
      rw [orderTasks,nil',proc.members]
      refine .done (by simpa [clause] using order') (stay _ _ _ ne.symm root) ?_
        (by simpa [Cast.count,clause] using count) ?_
      · intro d' eq'
        cases Option.some.inj (clause.symm.trans eq')
        exact here
      intro y hit
      rcases List.mem_append.mp hit with one|two
      · exact outputs y (by simpa using one)
      exact calm y two
  | done order root inner names calm =>
    subst tasks
    obtain ⟨each,same,keep,stay⟩ := quiet_step (calm _ List.mem_cons_self)
      (fun z hit => calm z (List.mem_cons_of_mem _ hit)) event
    exact .done (by rw [same]; exact order) (stay _ _ _ root)
      (fun d h => stay _ _ _ (inner d h)) (by rw [keep]; exact names) each

/-- The lexical levels of a worksheet: the root and its clause. -/
structure Leveled (q : prelude.Prelude) (s : scope.Scopes) (c : Option Cast) : Prop where
  order : s.order.val = 0#usize :: (c.map fun d => d.prop.body).toList
  root : Stands s 0#usize q.owner .Root
  inner : ∀ d, c = some d → Stands s d.prop.body 0#usize (.Member d.member)
  names : s.captures.entries.val.length ≤ Cast.count c

private theorem phases {base math js ts} (outer : Outer g p base math)
    (start : Initial s g p base math) (way : Route g k x row c)
    (blank : ∃ u, g.patterns.val[0]? = some u ∧ u.val = [])
    (first : js = firstTask p 0#usize x) (path : Prefix g p s js u ts) : Phase g p s x k c u ts := by
  induction path with
  | refl => rw [first]; exact .start
  | next _ event ih => exact phase_step outer start way blank ih event

theorem Started.leveled {l : Loaded} {m : budget.Meter} {a : Analysis} (begun : Started l m a)
    (root : l.root = some 0#usize) (way : Route l.program k x row c)
    (blank : ∃ u, l.program.patterns.val[0]? = some u ∧ u.val = []) :
    Leveled l.prelude a.scopes c := by
  obtain ⟨base,math,initial,entered,outer,start,_,_,_,path,_,captures,_,_,_,order,_,levels⟩ :=
    begun.look.owners
  rw [root] at path
  obtain ⟨x',body,path⟩ := path
  cases Option.some.inj (way.body.symm.trans body)
  have last := phases outer start way blank rfl path
  generalize tasks : ([] : Jobs) = ts at last
  have move : ∀ i j w, Stands entered i j w → Stands a.scopes i j w := by
    rintro i j w ⟨l',at_,up,here⟩
    obtain ⟨l'',hit,same⟩ := paired levels at_
    exact ⟨l'',hit,by rw [same]; exact up,by rw [same]; exact here⟩
  cases last with
  | start => cases tasks
  | wait => cases tasks
  | done order' root' inner names _ =>
    exact ⟨by rw [order]; exact order',move _ _ _ root',fun d h => move _ _ _ (inner d h),
      by rw [captures]; exact names⟩

end RustM4.Sheet.SourceSheetPrograms
