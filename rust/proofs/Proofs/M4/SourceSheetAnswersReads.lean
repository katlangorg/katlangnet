import Proofs.M4.SourceSheetAnswersSites
import Proofs.M4.SourceAnsweringHeads

/-! Indexed lexical lookup and projection of one read. A direct reference is in
callee position. This also handles the runtime check of the directive.
The expression walk after the read pass preserves resolutions. -/

namespace RustM4.Sheet.SourceSheetAnswers

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution Ownership
open Access.Root

open Configured.SourceAnswering (next_rest level_iff site_iff found_iff at_read calm_expressions)
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {o : Opening} {s u : scope.Scopes} {g : graph.Graph} {p : prelude.Prelude}
  {x : graph.Algorithm} {row : graph.Node} {k : graph.Name} {d : Cast}

-- As in Settled.declaration, but needed before even the first queue step.
private theorem declaredAt {base math js ts} (outer : Outer g p base math)
    (start : Initial s g p base math) (way : SourceSheetPrograms.Route g k x row (some d))
    (ns : namespaces g p base math s.properties) (path : Prefix g p s js u ts) :
    Exact u.properties 0#usize d.prop.name
      (if 0#usize ∈ u.order.val then some d.member else none) := by
  induction path with
  | refl =>
    have far : ∀ {i a}, Bare g i a → 0#usize ≠ i := by
      rintro i a ⟨get,⟨v,out,nil⟩,_⟩ rfl
      cases Option.some.inj (way.body.symm.trans get)
      obtain ⟨_,at_,one⟩ := way.output
      cases Option.some.inj (out.symm.trans at_)
      cases nil.symm.trans one
    have result := ns 0#usize d.prop.name
    rw [pick_else _ _ (far outer.bindings),pick_else _ _ (far outer.module)] at result
    simpa [start.order] using result
  | next _ event ih =>
    cases event with
    | shared | present | last | child => exact ih
    | occurrence _ _ _ _ record => rw [record.properties,record.order]; exact ih
    | @openLevel e a _ _ _ _ slot _ placed =>
      have now := placed.declarations _ _ _ ih
      simp only [placed.order,List.mem_append,List.mem_singleton]
      by_cases eq : 0#usize = e.body
      · have read := slot.body
        rw [←eq] at read
        cases Option.some.inj (way.body.symm.trans read)
        obtain ⟨member,_⟩ := way.inner d rfl
        simp only [←eq,membersOf,way.members,Option.map_some,Option.toList_some,
          List.filterMap_cons,List.filterMap_nil,declared,member,pick] at now
        split at now <;> simpa [eq] using now
      rw [pick_else _ _ eq] at now
      simpa [eq] using now

private theorem declaredRoot (o : Opening) (h : o.c = some d) :
    Exact o.s.scopes.properties 0#usize d.prop.name (some d.member) := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  obtain ⟨_,_,_,_,outer,start,ns,_,_,path,props,_,_,_,_,order,_⟩ := o.start.look.owners
  rw [load.root] at path
  obtain ⟨_,_,path⟩ := path
  have scene := load.scene
  rw [h] at scene
  have way := scene.route (k := d.prop.name) (by intro _ eq; cases eq; rfl)
  have exact_ := declaredAt outer start way ns path
  rw [←order,o.order.1.order,ite_eq_left List.mem_cons_self] at exact_
  rw [props]
  exact exact_

/-- The levels and written tables stay fixed. -/
structure Same (o : Opening) (s : scope.Scopes) : Prop where
  shape : s = {o.s.scopes with excluded := s.excluded, inferred := s.inferred}
  aligned : Aligned s.inferred
  root : ∀ k, scope.Index.get s.inferred 0#usize k = .ok none

theorem initial (o : Opening) : Same o o.s.scopes :=
  ⟨rfl,o.start.look.tables.promotions,fun k =>
    searchable o.start.look.tables.promotions _ _ _ (by simp [Exact,Entry,o.start.early])⟩

private theorem rootLookup (h : o.c = some d) (same : Same o s) :
    scope.Scopes.select s 0#usize d.prop.name .Lexical =
      .ok (some (.Property 0#usize d.member)) := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  obtain ⟨l,get,_⟩ := o.order.1.root
  have sig := (level (by rw [o.order.1.order]; exact List.mem_cons_self) get).2 _ (way o).body
  have slot := sig.trans (way o).head
  have blank : Exact o.s.scopes.captures 0#usize d.prop.name none := by
    have dir := o.start.look.directory 0#usize
    split at dir
    · obtain ⟨_,names,exactly⟩ := dir
      obtain ⟨v,read,nil⟩ := load.blank
      have here := exactly d.prop.name
      rw [flat_names (i := 0#usize) read (by simp [nil]) names,nil] at here
      exact here
    exact dir _
  change o.s.scopes.levels.val[0]? = _ at get
  have tabs := o.start.look.tables
  rw [same.shape]
  apply found_iff.mpr
  apply Configured.SourceAnswering.Found.property
  have no := searchable tabs.binders _ _ _ blank
  have empty := same.root d.prop.name
  have mem := searchable tabs.properties _ _ _ (declaredRoot o h)
  change scope.Scopes.here {o.s.scopes with inferred := s.inferred} 0#usize d.prop.name .Lexical = _
  simp [scope.Scopes.here,scope.Scopes.binding,scope.Scopes.member,scope.Scopes.level,fetch,get,
    slot,no,empty,mem,scope.choose]

theorem formalLookup (h : o.c = some d) (same : Same o s) {b}
    (entry : Entry o.s.scopes.captures d.proc.parameters k b) :
    scope.Scopes.select s d.prop.body k .Lexical = .ok (some (.Parameter d.prop.body b)) := by
  obtain ⟨l,get,_⟩ := o.order.1.inner d h
  have sig := (level (by simp [o.order.1.order,h]) get).2 _ ((way o).inner d h).2.1
  obtain ⟨_,hit,found⟩ := indexed o.start.look.tables.binders d.proc.parameters k
  rw [(found _).mpr entry] at hit
  obtain ⟨v,mem,_⟩ := indexed o.start.look.tables.properties d.prop.body k
  rw [same.shape]
  apply found_iff.mpr
  apply Configured.SourceAnswering.Found.parameter
  change scope.Scopes.here {o.s.scopes with inferred := s.inferred} d.prop.body k .Lexical = _
  cases v <;> simp [scope.Scopes.here,scope.Scopes.binding,scope.Scopes.member,scope.Scopes.level,fetch,get,
    sig,hit,mem,scope.choose]

variable {f t : Facts} {c z : Changes} {n i : Usize} {v : Resolution}

/-- The two resolutions written on a worksheet. -/
inductive Selected (s : scope.Scopes) (i k : Usize) (r : scope.Occurrence) : Resolution → Prop
  | direct {m} : r.position = .Callee →
      scope.Scopes.select s i k .Lexical = .ok (some (.Property i m)) → Selected s i k r (.Direct m)
  | formal {b} : scope.Scopes.select s i k .Lexical = .ok (some (.Parameter i b)) →
      Selected s i k r (.Parameter i)

private theorem keeping : ∀ (x : Facts) c i, Returns (fun p => p.1.references = x.references)
    (opens.Facts.keep_loop x c i) := by
  apply opens.Facts.keep_loop.fixpoint_induct
    (motive := fun loop => ∀ (x : Facts) c i, Returns (fun p => p.1.references = x.references)
      (loop x c i))
  · frame_admissible
  intro loop ih x c i p run
  dsimp only at run
  obtain ⟨o,_,run⟩ := returned run
  cases o
  · cases Result.ok_injective run; rfl
  obtain ⟨⟨_,_⟩,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have ok := ih _ _ _ p run
  exact ok

private theorem kept (run : opens.Facts.keep f c = .ok (t,z)) : t.references = f.references := by
  unfold opens.Facts.keep at run
  obtain ⟨⟨x,b,w,j,k,a,l,m⟩,scan,run⟩ := returned run
  have eq : x.references = f.references := keeping f c _ (x,b,w,j,k,a,l,m) scan
  simp only [uncurry_apply_pair] at run
  split at run <;> cases Result.ok_injective run <;> exact eq

def Wants (g : graph.Graph) (s : scope.Scopes) (i n : graph.Node) (v : Resolution) :=
  ∃ k r, Reads g n k ∧ s.sites.val[n.val]? = some (some r) ∧ r.in_open = false ∧ Selected s i k r v

private theorem reading (g : graph.Graph) (s : scope.Scopes) (i n : graph.Node) (v : Resolution) :
    ∀ it xs x c, Rest it xs → (n ∈ xs → Wants g s i n v) → (n ∉ xs → Points x n v) →
      Returns (fun p => Points p.1 n v) (queries.Facts.reads_loop it x g s i c) := by
  apply queries.Facts.reads_loop.fixpoint_induct g s i
    (motive := fun loop => ∀ it xs x c, Rest it xs → (n ∈ xs → Wants g s i n v) →
      (n ∉ xs → Points x n v) → Returns (fun p => Points p.1 n v) (loop it x c))
  · frame_admissible
  intro loop ih it xs x c rest aim old p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,next,run⟩ := returned run
  rcases next_rest rest next with ⟨rfl,rfl⟩|⟨m,ys,rfl,rfl,later⟩
  · cases Result.ok_injective run
    exact old (by simp)
  have tail : n ∈ ys → Wants g s i n v := fun hit => aim (List.mem_cons_of_mem _ hit)
  obtain ⟨e,get,run⟩ := returned run
  have node := (Admit.expr_iff ..).mp get
  have other : (∀ w, e.term ≠ .Read w) → n ∉ ys → Points x n v := by
    intro no miss
    apply old
    intro hit
    rcases List.mem_cons.mp hit with rfl|mem
    · obtain ⟨k,_,⟨_,again,term⟩,_⟩ := aim List.mem_cons_self
      cases Option.some.inj (node.symm.trans again)
      exact no k term
    exact miss mem
  split at run
  all_goals first
    | exact ih j ys x c later tail (other (by rename_i eq; intro w h; cases eq.symm.trans h)) p run
    | rename_i w term
      obtain ⟨o,site,run⟩ := returned run
      cases o with
      | none =>
        refine ih _ _ _ _ later tail ?_ p run
        intro miss
        apply old
        intro hit
        rcases List.mem_cons.mp hit with rfl|mem
        · obtain ⟨_,_,_,at_,_⟩ := aim List.mem_cons_self
          cases Result.ok_injective (site.symm.trans (site_iff.mpr at_))
        exact miss mem
      | some r =>
        obtain ⟨k,chain,run⟩ := returned run
        obtain ⟨⟨a,c1⟩,resolve,run⟩ := returned run
        obtain ⟨⟨x1,_,b,flag⟩,first,run⟩ := returned run
        obtain ⟨⟨_,value⟩,second,run⟩ := returned run
        obtain ⟨⟨q,back⟩,write,run⟩ := returned run
        obtain ⟨⟨y,c4⟩,keep,run⟩ := returned run
        refine ih j ys y c4 later tail ?_ p run
        intro miss
        obtain ⟨read,rfl⟩ := at_read write
        unfold Points
        rw [kept keep]
        by_cases eq : n = m
        · subst m
          obtain ⟨w1,_,⟨_,again,same⟩,at_,no,choice⟩ := aim List.mem_cons_self
          cases Result.ok_injective (site.symm.trans (site_iff.mpr at_))
          cases Option.some.inj (node.symm.trans again)
          have named : w = w1 := by injection term.symm.trans same
          subst w1
          simp only [no,Bool.false_eq_true,↓reduceIte] at chain
          cases Result.ok_injective chain
          refine ⟨{q with resolution := value},?_,show value = v from ?_⟩
          · simp only [RustM3.write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]
          cases choice with
          | formal lookup =>
            simp only [queries.Facts.resolve,lookup,bind_ok] at resolve
            cases Result.ok_injective resolve
            cases Result.ok_injective first
            exact (Prod.mk.inj (Result.ok_injective second)).2.symm
          | direct pos lookup =>
            simp only [queries.Facts.resolve,lookup,bind_ok,Bool.false_eq_true,↓reduceIte] at resolve
            cases Result.ok_injective resolve
            obtain ⟨_,_,first⟩ := returned first
            cases Result.ok_injective first
            split at second
            · simp only [pos,bind_ok,↓reduceIte] at second
              exact (Prod.mk.inj (Result.ok_injective second)).2.symm
            exact (Prod.mk.inj (Result.ok_injective second)).2.symm
        have stay : x1 = x := by
          cases a <;> first
            | exact (Prod.mk.inj (Result.ok_injective first)).1.symm
            | obtain ⟨_,_,first⟩ := returned first
              exact (Prod.mk.inj (Result.ok_injective first)).1.symm
        have diff : m.val ≠ n.val := fun h => eq (UScalar.eq_of_val_eq h.symm)
        simp only [RustM3.write_val,List.getElem?_set_ne diff,stay]
        exact old (by simp [eq,miss])

/-- Project the selected reference at this level, or keep it if absent
from the occurrence list. -/
theorem project {x : Facts} (run : queries.Facts.project f g s i c = .ok (x,z))
    (wanted : ∀ l, s.levels.val[i.val]? = some l → n ∈ l.occurrences.val → Wants g s i n v)
    (prior : ∀ l, s.levels.val[i.val]? = some l → n ∉ l.occurrences.val → Points f n v) :
    Points x n v := by
  unfold queries.Facts.project at run
  obtain ⟨⟨y,c1⟩,first,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have calm := calm_expressions run
  unfold queries.Facts.reads at first
  obtain ⟨l,get,first⟩ := returned first
  obtain ⟨_,start,first⟩ := returned first
  cases Result.ok_injective start
  have rest : Rest ⟨alloc.vec.Vec.deref l.occurrences,0⟩ l.occurrences.val :=
    by simpa using rest_start (alloc.vec.Vec.deref l.occurrences)
  obtain ⟨_,read,eq⟩ := reading g s i n v _ _ _ _ rest (wanted l (level_iff.mp get))
    (prior l (level_iff.mp get)) (y,c1) first
  obtain ⟨_,at_,same,_⟩ := calm.symm.ref read
  exact ⟨_,at_,same.trans eq⟩

theorem direct {l : scope.Level} (same : Same o s) (h : o.c = some d)
    (get : o.s.scopes.levels.val[(0#usize : Usize).val]? = some l)
    (mem : n ∈ l.occurrences.val) (read : Reads o.l.program n k) :
    Wants o.s.program s 0#usize n (.Direct d.member) := by
  obtain ⟨r,b,at_,no,h',pos⟩ := readAt get mem read
  cases Option.some.inj (h.symm.trans h')
  rcases pos with ⟨_,p,rfl,_⟩|⟨eq,_⟩
  · rw [o.start.fields.table]
    exact ⟨_,r,read,by rw [same.shape]; exact at_,no,.direct p (rootLookup h same)⟩
  exact (((way o).inner d h).2.2.2.2.1 eq.symm).elim

end RustM4.Sheet.SourceSheetAnswers
