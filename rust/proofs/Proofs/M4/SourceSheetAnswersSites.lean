import Proofs.M4.SourceSheetResolutionQueue

/-! The two slots of the worksheet. Follow the actual scope tasks to identify the
signature written into each level and the lexical position of every read.
All statements here concern the checked-in extraction with the Aeneas models. -/

namespace RustM4.Sheet.SourceSheetAnswers

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution Ownership
open Access.Root

variable {o : Opening} {s t : scope.Scopes} {n i : Usize} {d : Cast}

theorem scene (o : Opening) : Scene o.t o.l.program 0#usize o.x o.row o.c o.p.worksheet := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  exact load.scene

theorem way (o : Opening) :
    SourceSheetPrograms.Route o.l.program (Cast.key o.c 0#usize) o.x o.row o.c :=
  (scene o).route (by intro _ eq; rw [eq]; rfl)

theorem clause (h : o.c = some d) : ∃ w, Clause o.t o.l.program 0#usize o.row d w := by
  have shape := scene o
  rw [h] at shape
  generalize o.p.worksheet = w at shape
  cases shape with
  | call _ _ c => exact ⟨_,c⟩

/-- Each child that can be a read is the function of a call. -/
private inductive RootNode (o : Opening) : graph.Node → Prop where
  | atom {n : graph.Node} {x v} : o.l.program.nodes.val[n.val]? = some x → Atom x.term v → RootNode o n
  | call {n : graph.Node} {x f r ns d} : o.c = some d →
      o.l.program.nodes.val[n.val]? = some x → x.term = .Call f r →
      Reads o.l.program f d.prop.name → Bundle o.l.program r ns →
      (∀ m ∈ ns, RootNode o m) → RootNode o n
  | spread {n : graph.Node} {x z k} : o.l.program.nodes.val[n.val]? = some x →
      x.term = .Spread z k → RootNode o z → RootNode o n

private theorem innerNode (h : o.c = some d) {e} (a : Inner o.l.program d.prop.name n e) :
    RootNode o n := by
  cases a with
  | constant read v => exact .atom read v
  | nested read term _ f args => exact .call h read term f args (by simp)

private theorem rootNode (o : Opening) : RootNode o o.row := by
  cases h : o.c with
  | none =>
    have shape := scene o
    rw [h] at shape
    generalize o.p.worksheet = w at shape
    cases shape with
    | literal _ _ read v => exact .atom read v
  | some d =>
    obtain ⟨_,c⟩ := clause h
    obtain ⟨⟨_,read,term,_⟩,f,args,each⟩ := c.call
    refine .call h read term f args ?_
    intro m hit
    obtain ⟨_,_,slot⟩ := partner each.flip m hit
    cases slot with
    | plain a => exact innerNode h a
    | spread read term a => exact .spread read term (innerNode h a)

private inductive Place (o : Opening) (n : graph.Node) (r : scope.Occurrence) : Prop where
  | root : r.owner = 0#usize → RootNode o n → Place o n r
  | callee {d : Cast} : o.c = some d → r.owner = 0#usize → r.position = .Callee →
      Reads o.l.program n d.prop.name →
      (∃ x ∈ o.l.program.nodes.val, ∃ r, x.term = .Call n r) → Place o n r
  | item {d : Cast} : o.c = some d → r.owner = d.prop.body → n = d.item → Place o n r

private theorem Place.child {r e xs x pos}
    (here : Place o n r) (read : o.l.program.nodes.val[n.val]? = some e)
    (order : children o.l.program e.term = some xs) (hit : address (x,pos) ∈ xs) :
    Place o x {r with parent := some n, position := pos} := by
  cases here with
  | root owner node =>
    cases node with
    | atom get v =>
      cases Option.some.inj (read.symm.trans get)
      generalize e.term = u at v order
      cases v <;> cases order <;> cases hit
    | call h get term f args each =>
      cases Option.some.inj (read.symm.trans get)
      obtain ⟨v,at_,rfl⟩ := args
      simp only [term,children,at_,Option.map_some,Option.some.injEq] at order
      subst xs
      rcases List.mem_cons.mp hit with first|rest
      · cases pos <;> simp [address,tagged] at first
        subst x
        exact .callee h owner rfl f ⟨_,List.mem_of_getElem? read,_,term⟩
      obtain ⟨⟨a,j⟩,mem,eq⟩ := List.mem_map.mp rest
      have same : a = x := by cases pos <;> exact congrArg Prod.fst eq
      subst a
      exact .root owner (each x (List.fst_mem_of_mem_zipIdx mem))
    | spread get term below =>
      cases Option.some.inj (read.symm.trans get)
      rw [term] at order
      cases order
      have eq := List.mem_singleton.mp hit
      cases pos <;> simp [address,tagged] at eq
      subst x
      exact .root owner below
  | callee _ _ _ get _ =>
    obtain ⟨_,again,term⟩ := get
    cases Option.some.inj (read.symm.trans again)
    rw [term] at order
    cases order
    cases hit
  | item h _ eq =>
    subst n
    obtain ⟨w,c⟩ := clause h
    have item := c.item
    generalize w.body = a at item
    cases item with
    | constant get v =>
      cases Option.some.inj (read.symm.trans get)
      generalize e.term = u at v order
      cases v <;> cases order <;> cases hit
    | read get term =>
      cases Option.some.inj (read.symm.trans get)
      rw [term] at order
      cases order
      cases hit

private def Job (o : Opening) : scope.Task → Prop
  | .Enter e => ∃ a, o.l.program.bodies.val[e.body.val]? = some a ∧
      e.signature = a.parameters ∧ Cast.holds o.c 0#usize e.body
  | .Visit n r | .Children n r _ => r.in_open = false ∧ Place o n r

private theorem single {a : graph.Algorithm} {rows : List scope.Row}
    (read : o.l.program.bodies.val[i.val]? = some a) (output : Bundle o.l.program a.output [n])
    (loose : ∀ m ∈ a.properties.val, ∀ q b, o.l.program.members.val[m.val]? = some q →
      o.l.program.bodies.val[q.body.val]? = some b → b.assignment = none)
    (wr : Ownership.Written o.l.program i rows) : rows.map scope.Row.value = [n] := by
  obtain ⟨b,ns,j,left,right,at_,out,weave,tail,rfl⟩ := wr
  cases Option.some.inj (read.symm.trans at_)
  obtain ⟨v,one,eq⟩ := output
  obtain ⟨_,two,rfl⟩ := out
  cases Option.some.inj (one.symm.trans two)
  have none_ : ∀ {ms a b rs}, Woven o.l.program i v.val ms a b rs →
      (∀ m ∈ ms, ∀ q b, o.l.program.members.val[m.val]? = some q →
        o.l.program.bodies.val[q.body.val]? = some b → b.assignment = none) → a = b ∧ rs = [] := by
    intro ms a b rs run
    induction run with
    | nil => exact fun _ => ⟨rfl,rfl⟩
    | skip _ _ _ _ ih => exact fun h => ih fun m hit => h m (List.mem_cons_of_mem _ hit)
    | holder member body before _ _ _ _ =>
      intro h
      have := h _ List.mem_cons_self _ _ member body
      simp [beforeAssignment,this] at before
  obtain ⟨rfl,rfl⟩ := none_ weave loose
  have each : ∀ {j xs rs}, Consecutive i j xs rs → rs.map scope.Row.value = xs := by
    intro j xs rs run
    induction run with
    | endAt => rfl
    | next _ ih => simp [ih]
  simpa [eq] using each tail

private def rowOf (o : Opening) (i : graph.Instance) :=
  if i = 0#usize then o.row else (o.c.map Cast.item).getD o.row

private theorem placed {e : scope.Entry} {a : graph.Algorithm} {rows jobs}
    (ok : Job o (.Enter e)) (read : o.l.program.bodies.val[e.body.val]? = some a)
    (wr : Ownership.Written o.l.program e.body rows) (tasks : adopted o.l.program e rows a jobs) :
    e.signature = a.parameters ∧ rows.map scope.Row.value = [rowOf o e.body] ∧
    ∀ z ∈ jobs, Job o z := by
  obtain ⟨_,get,sig,inside⟩ := ok
  cases Option.some.inj (get.symm.trans read)
  have data : Bundle o.l.program a.opens [] ∧ a.kind ≠ .Family ∧
      Bundle o.l.program a.output [rowOf o e.body] ∧
      (∀ r : scope.Occurrence, r.owner = e.body → Place o (rowOf o e.body) r) ∧
      ∀ m ∈ a.properties.val, ∃ q b, o.l.program.members.val[m.val]? = some q ∧
        o.l.program.bodies.val[q.body.val]? = some b ∧ b.assignment = none ∧
        Cast.holds o.c 0#usize q.body := by
    rcases inside with root|⟨d,h,body⟩
    · rw [root] at read ⊢
      have route := way o
      cases Option.some.inj (read.symm.trans route.body)
      simp only [rowOf,ite_true]
      refine ⟨route.opens,by rw [route.kind]; nofun,route.output,
        fun r here => .root here (rootNode o),?_⟩
      intro m hit
      rw [route.members] at hit
      cases eq : o.c with
      | none => simp [eq] at hit
      | some d =>
        obtain ⟨member,body,proc,_⟩ := route.inner d eq
        have same : m = d.member := by simpa [eq] using hit
        exact ⟨_,_,same.symm ▸ member,body,proc.whole,.inr ⟨d,rfl,rfl⟩⟩
    obtain ⟨_,get,proc,_,apart,_⟩ := (way o).inner d h
    rw [body] at read ⊢
    cases Option.some.inj (read.symm.trans get)
    simp only [rowOf,ite_eq_right apart,h,Option.map_some,Option.getD_some]
    exact ⟨proc.opens,by rw [proc.kind]; nofun,proc.output,
      fun r here => .item h here rfl,by simp [proc.members]⟩
  obtain ⟨opened,kind,out,where_,members⟩ := data
  have same := single read out (by
    intro m hit q b mem body
    obtain ⟨_,_,one,two,whole,_⟩ := members m hit
    cases Option.some.inj (mem.symm.trans one)
    cases Option.some.inj (body.symm.trans two)
    exact whole) wr
  refine ⟨sig,same,?_⟩
  unfold adopted at tasks
  split at tasks
  · next fam => exact (kind fam).elim
  obtain ⟨_,⟨_,at_,rfl⟩,rfl⟩ := tasks
  obtain ⟨_,again,nil⟩ := opened
  cases Option.some.inj (at_.symm.trans again)
  intro z hit
  simp only [orderTasks,nil,List.map_nil,List.nil_append,List.mem_append,List.mem_filterMap,
    List.mem_map] at hit
  rcases hit with ⟨m,mem,eq⟩|⟨r,mem,rfl⟩
  · obtain ⟨q,b,one,two,whole,body⟩ := members m mem
    simp [propertyTask,one,two,beforeAssignment,whole] at eq
    subst z
    exact ⟨b,two,rfl,body⟩
  have eq := List.mem_singleton.mp (same ▸ List.mem_map (f := scope.Row.value) |>.mpr ⟨r,mem,rfl⟩)
  exact ⟨rfl,eq.symm ▸ where_ _ rfl⟩

private def Level (o : Opening) (s : scope.Scopes) (i : graph.Instance) (l : scope.Level) : Prop :=
  (i ∈ s.order.val → l.serial.val ≠ 0 ∧ l.written.val.map scope.Row.value = [rowOf o i] ∧
    ∀ a, o.l.program.bodies.val[i.val]? = some a → l.signature = a.parameters) ∧
  ∀ n ∈ l.occurrences.val, ∃ r, s.sites.val[n.val]? = some (some r) ∧ r.owner = i ∧
    r.in_open = false ∧ Place o n r

private def Book (o : Opening) (s : scope.Scopes) :=
  ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → Level o s i l

private theorem noBlock {e r j} (pl : Place o n r) (read : o.l.program.nodes.val[n.val]? = some e)
    (block : e.term = .Block j) : False := by
  have impossible : ∀ {k}, Tame o.l.program k n → False := by
    intro k t
    cases t with
    | leaf get flat =>
      cases Option.some.inj (read.symm.trans get)
      rw [block] at flat
      cases flat
    | call get term | spread get term =>
      cases Option.some.inj (read.symm.trans get)
      cases block.symm.trans term
  cases pl with
  | item h _ eq => subst n; exact impossible ((way o).inner _ h).2.2.2.1
  | callee _ _ _ get _ => exact impossible (get.tame (k := 0#usize))
  | root _ node =>
    cases node with
    | atom get a => exact impossible (k := 0#usize) (.leaf get (flat_atom a))
    | call _ get term | spread get term =>
      cases Option.some.inj (read.symm.trans get)
      cases block.symm.trans term

private theorem advance {y ts us}
    (prior : Book o s) (work : ∀ z ∈ y :: ts, Job o z)
    (event : Event o.l.program o.l.prelude s ts y t us) :
    Book o t ∧ ∀ z ∈ us, Job o z := by
  have rest : ∀ z ∈ ts, Job o z := fun z hit => work z (List.mem_cons_of_mem _ hit)
  have first := work _ List.mem_cons_self
  cases event with
  | shared | present | last => exact ⟨prior,rest⟩
  | @child n e xs x pos r i j read order index _ =>
    refine ⟨prior,?_⟩
    intro z hit
    rcases List.mem_cons.mp hit with rfl|later
    · exact ⟨first.1,first.2.child read order (List.mem_of_getElem? index)⟩
    rcases List.mem_cons.mp later with rfl|later
    · exact first
    exact rest _ later
  | @openLevel e a l outer _ jobs slot _ reg =>
    obtain ⟨v,k,cs,_,_,levels,rows,tasks⟩ := reg.placed
    obtain ⟨sig,vals,all⟩ := placed first slot.body rows tasks
    refine ⟨?_,fun z hit => (List.mem_append.mp hit).elim (all z) (rest z)⟩
    intro i u get
    rw [levels] at get
    unfold Level
    rw [reg.sites,reg.order]
    by_cases same : e.body.val = i.val
    · cases UScalar.eq_of_val_eq same
      rw [List.getElem?_set_ne (fun eq => slot.separate (UScalar.eq_of_val_eq eq.symm)),
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp slot.level).1] at get
      cases Option.some.inj get
      refine ⟨fun _ => ⟨?_,vals,?_⟩,(prior _ _ slot.level).2⟩
      · have pos : 0 < (alloc.vec.Vec.len t.order).val := by simp [reg.order]
        simp only [layer,core.num.Usize.saturating_add,UScalar.saturating_add,
          UScalar.val,UScalar.max,BitVec.toNat_ofNat]
        have room := RustM3.spaceForSource
        simp only [Usize.max,Usize.numBits] at room
        rw [Nat.mod_eq_of_lt (by omega)]
        unfold UScalar.val at pos
        omega
      intro b at_
      cases Option.some.inj (slot.body.symm.trans at_)
      exact sig
    have old : i ∈ s.order.val ++ [e.body] → i ∈ s.order.val := by
      intro hit
      rcases List.mem_append.mp hit with m|m
      · exact m
      cases List.mem_singleton.mp m
      exact (same rfl).elim
    by_cases parent : (container s e).val = i.val
    · have here := slot.ancestor
      rw [parent] at here get
      rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.mp here).1)] at get
      cases Option.some.inj get
      exact ⟨fun mem => (prior _ _ here).1 (old mem),(prior _ _ here).2⟩
    rw [List.getElem?_set_ne parent,List.getElem?_set_ne same] at get
    exact ⟨fun mem => (prior _ _ get).1 (old mem),(prior _ _ get).2⟩
  | @occurrence n e l r _ next read vacant here step record =>
    have keep : ∀ i l, Level o s i l → Level o t i l := by
      intro i l ok
      refine ⟨by rw [record.order]; exact ok.1,?_⟩
      intro m hit
      obtain ⟨v,at_,info⟩ := ok.2 m hit
      have far : n.val ≠ m.val := by
        intro same
        rw [←same,vacant] at at_
        cases at_
      exact ⟨v,by rw [record.sites,List.getElem?_set_ne far]; exact at_,info⟩
    constructor
    · obtain ⟨v,eq,levels⟩ := record.levels
      intro i u get
      rw [levels] at get
      by_cases same : r.owner.val = i.val
      · cases UScalar.eq_of_val_eq same
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1] at get
        cases Option.some.inj get
        have old := keep _ _ (prior _ _ here)
        refine ⟨old.1,?_⟩
        intro m mem
        change m ∈ v.val at mem
        rw [eq] at mem
        rcases List.mem_append.mp mem with was|new
        · exact old.2 m was
        cases List.mem_singleton.mp new
        exact ⟨r,by rw [record.sites,List.getElem?_set_self (List.getElem?_eq_some_iff.mp vacant).1],
          rfl,first⟩
      rw [List.getElem?_set_ne same] at get
      exact keep _ _ (prior _ _ get)
    intro z hit
    rcases List.mem_cons.mp hit with rfl|later
    · unfold continues at step
      split at step
      · next id block =>
        exact (noBlock first.2 read block).elim
      cases step
      exact first
    exact rest z later

private theorem book (o : Opening) : Book o o.s.scopes := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  obtain ⟨_,_,start,last,_,init,_,_,_,path,_,_,_,_,sites,order,_,levels⟩ := o.start.look.owners
  rw [load.root] at path
  obtain ⟨_,read,path⟩ := path
  cases Option.some.inj (read.symm.trans (way o).body)
  have first : Book o start := by
    obtain ⟨l,u,v,_,_,_,empty,_,shape⟩ := init.levels
    intro i a get
    refine ⟨by simp [init.order],?_⟩
    have mem := List.mem_of_getElem? get
    rw [shape] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem|rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem|rfl
      · cases List.eq_of_mem_replicate mem
        simp [empty]
      simp [empty]
    simp [empty]
  have steps : ∀ {s ts}, Prefix o.l.program o.l.prelude start
      (firstTask o.l.prelude 0#usize o.x) s ts → Book o s ∧ ∀ z ∈ ts, Job o z := by
    intro s ts pre
    induction pre with
    | refl =>
      refine ⟨first,?_⟩
      intro z hit
      cases List.mem_singleton.mp hit
      exact ⟨_,(way o).body,rfl,.inl rfl⟩
    | next _ ev ih => exact advance ih.1 ih.2 ev
  intro i l get
  obtain ⟨u,at_,same⟩ := paired levels.flip get
  have data := (steps path).1 _ _ at_
  unfold Level
  rw [order,sites,same]
  exact data

theorem level {l : scope.Level} (hit : i ∈ o.s.scopes.order.val)
    (get : o.s.scopes.levels.val[i.val]? = some l) :
    l.serial.val ≠ 0 ∧ ∀ a, o.l.program.bodies.val[i.val]? = some a → l.signature = a.parameters :=
  ⟨((book o i l get).1 hit).1,((book o i l get).1 hit).2.2⟩

theorem rows {l : scope.Level} (hit : i ∈ o.s.scopes.order.val)
    (get : o.s.scopes.levels.val[i.val]? = some l) :
    l.written.val.map scope.Row.value =
      [if i = 0#usize then o.row else (o.c.map Cast.item).getD o.row] :=
  ((book o i l get).1 hit).2.1

theorem site {l : scope.Level} (get : o.s.scopes.levels.val[i.val]? = some l)
    (hit : n ∈ l.occurrences.val) :
    ∃ r, o.s.scopes.sites.val[n.val]? = some (some r) ∧ r.owner = i ∧ r.in_open = false := by
  obtain ⟨r,at_,same,no,_⟩ := (book o i l get).2 n hit
  exact ⟨r,at_,same,no⟩

theorem readAt {l : scope.Level} {k} (get : o.s.scopes.levels.val[i.val]? = some l)
    (hit : n ∈ l.occurrences.val) (read : Reads o.l.program n k) :
    ∃ r d, o.s.scopes.sites.val[n.val]? = some (some r) ∧ r.in_open = false ∧ o.c = some d ∧
      ((i = 0#usize ∧ r.position = .Callee ∧ k = d.prop.name ∧
          ∃ x ∈ o.l.program.nodes.val, ∃ r, x.term = .Call n r) ∨
        (i = d.prop.body ∧ n = d.item)) := by
  obtain ⟨r,at_,rfl,no,pl⟩ := (book o i l get).2 n hit
  obtain ⟨x,one,term⟩ := read
  cases pl with
  | item h owner eq => exact ⟨_,_,at_,no,h,.inr ⟨owner,eq⟩⟩
  | callee h owner pos f parent =>
    obtain ⟨_,two,t⟩ := f
    cases Option.some.inj (one.symm.trans two)
    exact ⟨_,_,at_,no,h,.inl ⟨owner,pos,graph.Term.Read.inj (term.symm.trans t),parent⟩⟩
  | root _ node =>
    cases node with
    | atom get a =>
      cases Option.some.inj (one.symm.trans get)
      rw [term] at a
      cases a
    | call _ get t | spread get t =>
      cases Option.some.inj (one.symm.trans get)
      cases term.symm.trans t

end RustM4.Sheet.SourceSheetAnswers
