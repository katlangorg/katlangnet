import Proofs.M4.SourceSheetMovesVotes

/-! Follow both entries through the final order pass. It can change
lowered references, but their resolutions are unchanged. This allows
the vote proof to use the answers of the returned table. -/

namespace RustM4.Sheet.SourceSheetMoves

open Aeneas.Std katlang_kernel RustM2 Access.Root SourceSheetPrograms SourceSheetResolution
open katlang_kernel.«structure» katlang_kernel.«structure».inputs

variable {o : Opening} {s : Settled o} {f t : «structure».Facts} {g : graph.Graph}
  {n : graph.Node} {u : scope.Scopes} {xs : List graph.Node} {i : graph.Instance}
  {v w : alloc.vec.Vec graph.Node}

open Configured.SourceAnswering (Calm)
open Ownership.Settlement

private theorem members (g : graph.Graph) (f : Facts) : ∀ it x, x.summaries = f.summaries →
    Returns (fun z : «structure».Facts => z.summaries = f.summaries) (order.Facts.order_inputs_loop0_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, x.summaries = f.summaries → Returns (fun z : «structure».Facts => z.summaries = f.summaries) (loop it x))
  · frame_admissible
  intro loop ih it x keep out run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact keep
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · exact ih j {x with spreads := true} keep _ run
    exact ih j _ keep _ run

private theorem markers (g : graph.Graph) (f : Facts) : ∀ it x, x.summaries = f.summaries →
    Returns (fun z : «structure».Facts => z.summaries = f.summaries) (order.Facts.order_inputs_loop0 it x g) := by
  apply order.Facts.order_inputs_loop0.fixpoint_induct g
    (motive := fun loop => ∀ it x, x.summaries = f.summaries → Returns (fun z : «structure».Facts => z.summaries = f.summaries) (loop it x))
  · frame_admissible
  intro loop ih it x keep out run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact keep
  | some n =>
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,scan,run⟩ := returned run
    exact ih j _ (members g f _ _ keep _ scan) _ run

private theorem occurrences (g : graph.Graph) (s : scope.Scopes) (f : Facts) :
    ∀ it x, Calm f x → x.summaries = f.summaries →
    Returns (fun t => Calm f t ∧ t.summaries = f.summaries) (order.Facts.order_loop it x g s) := by
  apply order.Facts.order_loop.fixpoint_induct g s
    (motive := fun loop => ∀ it x, Calm f x → x.summaries = f.summaries →
      Returns (fun t => Calm f t ∧ t.summaries = f.summaries) (loop it x))
  · frame_admissible
  intro loop ih it x keep equal out run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact ⟨keep,equal⟩
  | some n =>
    obtain ⟨o,_,run⟩ := returned run
    cases o with
    | none => exact ih j x keep equal _ run
    | some v =>
      obtain ⟨⟨r,_⟩,at_,run⟩ := returned run
      exact ih j _ (keep.write at_ {r with lowered := some v} rfl rfl)
        (by rw [(Configured.SourceAnswering.at_read at_).2]; exact equal) _ run

private def EmptyAt (f : Facts) (i : graph.Instance) :=
  ∀ a, f.summaries.val[i.val]? = some a → a.inputs.val = []

private def Head (o : Opening) (u : scope.Scopes) (i : graph.Instance) :=
  (i = 0#usize ∧ ∀ l, u.levels.val[i.val]? = some l → ∀ n ∈ l.occurrences.val, Outer o n) ∨
    ∃ d, o.c = some d ∧ i = d.prop.body

private theorem update {a : Summary} {v} (h : Headers g f.summaries)
    (read : f.summaries.val[i.val]? = some a)
    (good : Header g i v) (eq : t = {f with summaries := RustM3.write f.summaries i v}) :
    Headers g t.summaries ∧ t.summaries.val[i.val]? = some v ∧
      ∀ j : graph.Instance, i ≠ j → t.summaries.val[j.val]? = f.summaries.val[j.val]? := by
  have self : t.summaries.val[i.val]? = some v := by
    simp only [eq,RustM3.write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose]
  have next : ∀ j : graph.Instance, i ≠ j → t.summaries.val[j.val]? = f.summaries.val[j.val]? :=
    fun j ne => by simp only [eq,RustM3.write_val,List.getElem?_set_ne
      (show i.val ≠ j.val from fun e => ne (UScalar.eq_of_val_eq e))]
  refine ⟨?_,self,next⟩
  intro j x hit
  by_cases same : i = j
  · subst j
    cases Option.some.inj (hit.symm.trans self)
    exact good
  exact h _ _ ((next _ same).symm.trans hit)

private theorem main_inferred (o : Opening) : o.x.assignment = none := by
  obtain ⟨_,_,_,load⟩ := o.entry.acquired
  have scene := load.scene
  generalize o.c = c at scene
  generalize o.p.worksheet = w at scene
  cases scene with
  | literal _ main | call _ main => exact main.whole

private structure Sorted (o : Opening) (f t : Facts) (i : graph.Instance) : Prop where
  calm : Calm f t
  headers : Headers o.l.program t.summaries
  other : ∀ j : graph.Instance, i ≠ j → t.summaries.val[j.val]? = f.summaries.val[j.val]?
  empty : Direct o t → EmptyAt t i

private theorem sort (head : Head o u i) (h : Headers o.l.program f.summaries)
    (run : order.Facts.order f o.l.program u i = .ok t) : Sorted o f t i := by
  rw [order.Facts.order] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨r,scan,run⟩ := returned run
  obtain ⟨keep,equal⟩ := occurrences _ _ _ _ _ (Calm.refl f) rfl r scan
  obtain ⟨vs,list,run⟩ := returned run
  obtain ⟨⟨a,back⟩,edit,run⟩ := returned run
  let v := {a with detected := vs}
  let y := back v
  have now : Calm f y := keep.edit edit v rfl
  have prior : Headers o.l.program r.summaries := by rw [equal]; exact h
  have original := edit_summary edit
  have old := prior i _ original
  obtain ⟨good,self,other⟩ := update (t := y) prior original (v := v) old
    (Lookup.Census.edited edit v).2
  have previous : ∀ j : graph.Instance, i ≠ j → y.summaries.val[j.val]? = f.summaries.val[j.val]? :=
    fun j ne => by rw [other j ne,equal]
  obtain ⟨x,ask,run⟩ := returned run
  have val : x = v := Option.some.inj ((read_summary.mp ask).symm.trans self)
  subst x
  rcases head with ⟨rfl,outer⟩|⟨d,hd,rfl⟩
  · have yes : v.inferred = true := (old _ (way o).body).2 (way o).kind (main_inferred o)
    rw [ite_eq_left yes] at run
    obtain ⟨l,at_,rest⟩ : ∃ l, u.levels.val[(0#usize : Usize).val]? = some l ∧
        ∀ n ∈ vs.val, Outer o n := by
      have call := list
      rw [order.Facts.arranged] at call
      obtain ⟨l,level,_⟩ := returned call
      have at_ := (Configured.SourceScheduledTables.level_iff l).mp level
      exact ⟨l,at_,arranged at_ (outer l at_) list⟩
    have result : ∃ ys, t = {y with summaries := RustM3.write y.summaries 0#usize {v with inputs := ys}} ∧ Calm y t := by
      change inputs.Facts.reorder_inputs y _ _ _ = _ at run
      rw [inputs.Facts.reorder_inputs] at run
      iterate 3 obtain ⟨_,_,run⟩ := returned run
      obtain ⟨⟨z,_⟩,keep,run⟩ := returned run
      have eq : y = z := by
        split at keep
        · obtain ⟨_,_,keep⟩ := returned keep
          exact (Prod.mk.inj (Result.ok_injective keep)).1
        exact (Prod.mk.inj (Result.ok_injective keep)).1
      subst z
      obtain ⟨_,_,run⟩ := returned run
      obtain ⟨ys,_,run⟩ := returned run
      obtain ⟨⟨_,_⟩,write,run⟩ := returned run
      cases Option.some.inj ((edit_summary write).symm.trans self)
      cases Result.ok_injective run
      exact ⟨ys,(Lookup.Census.edited write _).2,(Calm.refl _).edit write _ rfl⟩
    obtain ⟨ys,eq,calm⟩ := result
    have head : Header o.l.program 0#usize {v with inputs := ys} := by
      intro b get
      cases Option.some.inj (get.symm.trans (way o).body)
      exact ⟨fun written => (by cases ((way o).kind.symm.trans written)),fun _ _ => yes⟩
    obtain ⟨headers,_,away⟩ := update good self head eq
    refine ⟨now.trans calm,headers,fun j ne => (away j ne).trans (previous j ne),?_⟩
    intro direct
    have before : Direct o y := by
      intro n p k read
      obtain ⟨m,_,get,role⟩ := direct _ p k read
      obtain ⟨_,hit,value,_⟩ := calm.ref get
      exact ⟨m,_,hit,value.trans role⟩
    obtain ⟨_,nil,last⟩ := voted before self rest run
    intro x hit
    simp only [last,RustM3.write_val,List.getElem?_set_self
      (List.getElem?_eq_some_iff.mp self).choose] at hit
    cases hit
    exact nil
  obtain ⟨_,body,proc,_⟩ := (way o).inner _ hd
  obtain ⟨no,_,nil⟩ := (old _ body).1 proc.kind
  have off : v.inferred ≠ true := by change a.inferred ≠ true; simp [no]
  rw [ite_eq_right off] at run
  cases Result.ok_injective run
  refine ⟨now,good,previous,?_⟩
  intro _ x hit
  cases Option.some.inj (hit.symm.trans self)
  exact nil

private theorem sorts {ids : List graph.Instance} {it}
    (pending : Rest it ids) (head : ∀ i ∈ ids, Head o u i) (h : Headers o.l.program f.summaries)
    (direct : Direct o t)
    (run : order.Facts.order_inputs_loop1 it f o.l.program u.levels u.order u.earlier u.start
      u.regions u.unused u.sites u.properties u.captures u.inferred u.excluded u.indexed
      u.module_reads = .ok t) : Direct o f ∧ ∀ i, (i ∈ ids → EmptyAt t i) ∧
        (i ∉ ids → t.summaries.val[i.val]? = f.summaries.val[i.val]?) := by
  induction ids generalizing it f with
  | nil =>
    rw [order.Facts.order_inputs_loop1,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨direct,by simp⟩
  | cons i ids ih =>
    obtain ⟨j,get,tail⟩ := more pending
    rw [order.Facts.order_inputs_loop1,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨z,one,run⟩ := returned run
    have result := sort (head i List.mem_cons_self) h one
    obtain ⟨before,after⟩ := ih tail (fun i hit => head i (List.mem_cons_of_mem _ hit))
      result.headers run
    constructor
    · intro n p k read
      obtain ⟨m,_,hit,role⟩ := before _ p k read
      obtain ⟨_,at_,value,_⟩ := result.calm.ref hit
      exact ⟨m,_,at_,value.trans role⟩
    intro k
    by_cases mem : k ∈ ids
    · exact ⟨fun _ => (after k).1 mem,fun miss => (miss (List.mem_cons_of_mem _ mem)).elim⟩
    have same := (after k).2 mem
    constructor
    · intro hit
      cases (List.mem_cons.mp hit).resolve_right mem
      exact fun a read => result.empty before a (same.symm.trans read)
    intro miss
    exact same.trans (result.other _ (fun eq => miss (List.mem_cons.mpr (.inl eq.symm))))

theorem empty_inputs (s : Settled o) (clear : s.a.failure = none) (answers : Answers s) :
    EmptyInputs s := by
  have run := s.settle
  unfold «structure».settle at run
  obtain ⟨f,start,run⟩ := returned run
  obtain ⟨⟨u,h,k,t⟩,call,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  split at run
  case isFalse bad =>
    have same := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Result.ok_injective run)).2).2).2
    simp [same,clear] at bad
  obtain ⟨⟨x,v⟩,inputs,run⟩ := returned run
  have before := UpdateTrace.solved o.s.scopes _ _ _ _ _ (.refl _) _ call
  have later : Updates v o.s.scopes :=
    UpdateTrace.order_inputs o.s.scopes _ _ _ before _ inputs
  have empty : alloc.vec.Vec.is_empty v.regions = .ok true := by
    simp [alloc.vec.Vec.is_empty,unchangedRegions later,o.start.eager]
  simp only [uncurry_apply_pair,empty,bind_ok,↓reduceIte] at run
  obtain ⟨_,factsEq,_,_⟩ := (show v = s.u ∧ x = s.f ∧ k = s.layers ∧ t = s.a from by
    simpa only [Prod.mk.injEq] using Result.ok_injective run)
  have old := before.tracks (.refl _)
  have final := tracks s.settle
  have orderEq : u.order = s.u.order := old.order.trans final.order.symm
  have head : ∀ i ∈ u.order.val, Head o u i := by
    intro i mem
    rw [orderEq,s.order.1] at mem
    rcases List.mem_cons.mp mem with rfl|body
    · refine .inl ⟨rfl,?_⟩
      intro l read n hit
      have eq := congrArg (fun ls => ls[(0#usize : Usize).val]?) (old.levels.trans final.levels.symm)
      simp only [List.getElem?_map,read,Option.map_some] at eq
      obtain ⟨w,get,same⟩ := Option.map_eq_some_iff.mp eq.symm
      have oc := congrArg scope.Level.occurrences same
      change w.occurrences = l.occurrences at oc
      rw [←oc] at hit
      exact (indexed s _ _ get _ hit).1.root
    right
    cases eq : o.c with
    | none => simp [eq] at body
    | some d => exact ⟨d,rfl,by simpa [eq] using body⟩
  have initial := solved_headers (o := o) start call
  rw [o.start.fields.table,factsEq,order.Facts.order_inputs] at inputs
  obtain ⟨_,_,inputs⟩ := returned inputs
  obtain ⟨_,scan,inputs⟩ := returned inputs
  have same := markers _ _ _ _ rfl _ scan
  obtain ⟨_,begin_,inputs⟩ := returned inputs
  cases Result.ok_injective begin_
  obtain ⟨_,sort,inputs⟩ := returned inputs
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_⟩,_,inputs⟩ := returned inputs
  have eq := (Prod.mk.inj (Result.ok_injective inputs)).1
  rw [eq] at sort
  have direct : Direct o s.f := fun _ p _ read => p.direct answers read
  have sorted := sorts (by simp [Rest]) head (by rw [same]; exact initial) direct sort
  intro i mem a get
  exact (sorted.2 i).1 (by rwa [orderEq]) a (read_summary.mp get)

theorem detected (q : Detected o) (clear : q.a.failure = none) (answers : Answers q.toSettled) :
    Tour q := detect_tour q (empty_inputs _ clear answers)

theorem detection_extra (q : Detected o) (clear : q.a.failure = none)
    (answers : Answers q.toSettled) : Extra o.l.program q.h :=
  (detected q clear answers).growth.extra (by decide) (by decide)

end RustM4.Sheet.SourceSheetMoves
