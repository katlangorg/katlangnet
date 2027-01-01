import Proofs.M4.SourceFinalSurvey
import Proofs.M4.SourceAnsweringBase

/-! The signature traversal splits a level's children into two lists.
Both lists are visited, and the first body of the scope order reaches
every other body, including bodies with no written occurrences.
All claims here concern the extracted definitions. No external model is added. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel RustM2 Ownership
open SourceSelecting (brood brood_at inlined)
open SourceFinalSurvey (Run)
open SourceAdmission.SourceBranches.Expansion

variable {s t : scope.Scopes} {g : graph.Graph} {p : prelude.Prelude}

/-- A predicate closed under the children of a level holds throughout
the order if it holds at its first entry. -/
private def Joined (s : scope.Scopes) : Prop :=
  ∀ P : graph.Instance → Prop, (∀ i, s.order.val[0]? = some i → P i) →
    (∀ i, P i → ∀ j ∈ brood s i, P j) → ∀ i ∈ s.order.val, P i

private theorem joined_of (old : Joined s) (same : t.order = s.order)
    (keep : ∀ i, brood s i ⊆ brood t i) : Joined t := by
  intro P first step
  rw [same] at first ⊢
  exact old P first fun i h j hit => step i h j (keep i hit)

private theorem add {e a l outer ts jobs}
    (slot : Fresh g s e a l outer ts) (reg : Enrolled g p s e a l outer t jobs)
    (old : Joined s) (parent : s.order.val = [] ∨ container s e ∈ s.order.val) : Joined t := by
  obtain ⟨_,_,_,_,more,levels,_⟩ := reg.placed
  have above := (List.getElem?_eq_some_iff.mp slot.ancestor).choose
  have atParent : brood t (container s e) = outer.children.val ++ [e.body] := by
    unfold brood
    rw [levels,List.getElem?_set_self (by simpa using above)]
    exact more
  have keep : ∀ i, brood s i ⊆ brood t i := by
    intro i
    by_cases h : i = container s e
    · rw [h,atParent,brood_at slot.ancestor]
      exact List.subset_append_left _ _
    unfold brood
    rw [levels,List.getElem?_set_ne (fun eq => h (UScalar.eq_of_val_eq eq.symm))]
    by_cases k : i = e.body
    · rw [k,List.getElem?_set_self (List.getElem?_eq_some_iff.mp slot.level).choose,slot.level]
      exact List.Subset.refl _
    rw [List.getElem?_set_ne (fun eq => k (UScalar.eq_of_val_eq eq.symm))]
  intro P first step
  rw [reg.order] at first ⊢
  have prior : ∀ i ∈ s.order.val, P i := by
    apply old
    · intro i hit
      exact first i (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose,hit])
    exact fun i h j mem => step i h j (keep _ mem)
  intro i hit
  rcases List.mem_append.mp hit with mem | last
  · exact prior i mem
  rw [List.mem_singleton.mp last]
  rcases parent with nil | mem
  · exact first _ (by rw [nil]; rfl)
  exact step _ (prior _ mem) _ (by rw [atParent]; simp)

/-- The only task without an entered container is the initial root. -/
private def Due (s : scope.Scopes) : scope.Task → Prop
  | .Visit _ r | .Children _ r _ => r.owner ∈ s.order.val
  | .Enter e => container s e ∈ s.order.val ∧ ∀ n, e.ingress = .Inline n →
      ∃ r, s.sites.val[n.val]? = some (some r)

private theorem due_jobs {e a l outer jobs} (reg : Enrolled g p s e a l outer t jobs) :
    ∀ x ∈ jobs, Due t x := by
  have own : e.body ∈ t.order.val := by rw [reg.order]; simp
  obtain ⟨_,_,_,_,_,_,_,work⟩ := reg.placed
  intro x mem
  unfold adopted at work
  split at work
  · obtain ⟨len,each⟩ := work
    obtain ⟨j,atX⟩ := List.mem_iff_getElem?.mp mem
    have low := len ▸ (List.getElem?_eq_some_iff.mp atX).choose
    have cap := low.trans_le a.arms.property
    obtain ⟨w,rfl⟩ : ∃ w : Usize, w.val = j := ⟨Usize.ofNatCore j (by
      simp [Usize.max,Usize.numBits] at cap ⊢
      omega),rfl⟩
    cases Option.some.inj (atX.symm.trans (each w _ (List.getElem?_eq_getElem low)))
    exact ⟨own,fun _ => nofun⟩
  obtain ⟨_,_,rfl⟩ := work
  rcases List.mem_append.mp mem with front | row
  · rcases List.mem_append.mp front with head | prop
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp head
      exact own
    obtain ⟨_,_,made⟩ := List.mem_filterMap.mp prop
    obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
    split at made
    · cases made
    cases Option.some.inj made
    exact ⟨own,fun _ => nofun⟩
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp row
  exact own

private theorem due_later (more : s.order.val ⊆ t.order.val)
    (same : ∀ (n : graph.Node) r, s.sites.val[n.val]? = some (some r) →
      t.sites.val[n.val]? = some (some r)) {x} (old : Due s x) : Due t x := by
  cases x with
  | Visit | Children => exact more old
  | Enter e =>
    obtain ⟨parent,placed⟩ := old
    refine ⟨?_,fun n eq => ?_⟩
    · unfold container at parent ⊢
      cases h : e.ingress <;> rw [h] at parent <;> try exact more parent
      obtain ⟨r,hit⟩ := placed _ h
      dsimp only at parent ⊢
      rw [hit] at parent
      rw [same _ _ hit]
      exact more parent
    obtain ⟨r,hit⟩ := placed _ eq
    exact ⟨r,same _ _ hit⟩

private theorem traverse {i a xs} (start : s.order.val = [])
    (path : Ownership.Prefix g p s (firstTask p i a) t xs) :
    Joined t ∧ (xs = firstTask p i a ∧ t.order.val = [] ∨ ∀ x ∈ xs, Due t x) := by
  induction path with
  | refl => exact ⟨by simp [Joined,start],.inl ⟨rfl,start⟩⟩
  | @next t u x ts us _ event ih =>
    obtain ⟨joined,work⟩ := ih
    have tail : ∀ y ∈ ts, Due t y := by
      rcases work with ⟨eq,_⟩ | work
      · cases eq; simp
      exact fun y mem => work y (List.mem_cons_of_mem _ mem)
    have first : (x = .Enter ⟨i,p.owner,.Root,a.parameters⟩ ∧ t.order.val = []) ∨ Due t x :=
      work.imp (fun ⟨eq,empty⟩ => ⟨(List.cons.inj eq).1,empty⟩) fun w => w _ List.mem_cons_self
    cases event
    case shared | present | last => exact ⟨joined,Or.inr tail⟩
    case openLevel =>
      rename_i e a l outer jobs slot placed old reg
      refine ⟨add slot reg joined (first.imp (fun h => h.2) fun h => h.1),Or.inr ?_⟩
      intro y mem
      rcases List.mem_append.mp mem with hit | hit
      · exact due_jobs reg _ hit
      exact due_later (by rw [reg.order]; exact List.subset_append_left _ _)
        (by rw [reg.sites]; exact fun _ _ => id) (tail _ hit)
    case occurrence =>
      rename_i n e l r next read free here bound old recd
      obtain ⟨_,_,levels⟩ := recd.levels
      refine ⟨joined_of joined recd.order ?_,Or.inr ?_⟩
      · intro j
        unfold brood
        rw [levels]
        by_cases h : j = r.owner
        · rw [h,List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).choose,here]
          exact List.Subset.refl _
        rw [List.getElem?_set_ne (fun eq => h (UScalar.eq_of_val_eq eq.symm))]
      have own : r.owner ∈ u.order.val := by
        rw [recd.order]
        exact first.resolve_left (by simp)
      intro y hit
      rcases List.mem_cons.mp hit with rfl | hit
      · unfold continues at bound
        split at bound
        · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp bound
          unfold below
          split
          · have site : u.sites.val[n.val]? = some (some r) := by
              rw [recd.sites,List.getElem?_set_self (List.getElem?_eq_some_iff.mp free).choose]
            refine ⟨by simp [container,site,own],?_⟩
            intro j eq
            cases eq
            exact ⟨_,site⟩
          exact ⟨own,fun _ => nofun⟩
        cases Option.some.inj bound
        exact own
      refine due_later (by rw [recd.order]) ?_ (tail _ hit)
      intro j v read
      rw [recd.sites,List.getElem?_set_ne]
      · exact read
      intro eq
      rw [← eq,free] at read
      cases read
    case child =>
      refine ⟨joined,Or.inr ?_⟩
      have now := first.resolve_left (by simp)
      intro y hit
      rcases List.mem_cons.mp hit with rfl | hit
      · exact now
      rcases List.mem_cons.mp hit with rfl | hit
      · exact now
      exact tail _ hit

private theorem origins {root} (source : Completion.ScopeOrigins g p root s) : Joined s := by
  obtain ⟨_,_,init,last,_,start,_,_,_,history,_,_,_,_,_,order,_,flags⟩ := source
  have done : Joined last := by
    cases root with
    | none =>
      change last = init at history
      simp [history,Joined,start.order]
    | some i =>
      obtain ⟨_,_,path⟩ := history
      exact (traverse start.order path).1
  refine joined_of done order fun i => ?_
  have eq : s.levels.val.map (·.children) = last.levels.val.map (·.children) := by
    generalize s.levels.val = ys at flags ⊢
    generalize last.levels.val = zs at flags ⊢
    clear done order
    induction flags with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons,List.map_cons,h,ih]
  have atI := congrArg (fun ls => ls[i.val]?) eq
  simp only [List.getElem?_map] at atI
  unfold brood
  cases a : s.levels.val[i.val]? <;> cases b : last.levels.val[i.val]? <;>
    simp [a,b] at atI ⊢
  rw [atI]

private theorem updated (u : Settlement.Updates t s) : Joined s → Joined t := by
  induction u with
  | refl => exact id
  | promoted _ _ ih | excluded _ _ ih => exact fun h => ih h
  | @flag s t id l _ read ih =>
    intro old
    refine joined_of (ih old) rfl fun j => ?_
    unfold brood
    unfold locate
    rw [RustM3.write_val]
    by_cases h : j = id
    · rw [h,List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).choose,read]
      exact List.Subset.refl _
    rw [List.getElem?_set_ne (fun eq => h (UScalar.eq_of_val_eq eq.symm))]

private theorem joined {b : Analysis} (x : Run b) : Joined b.scopes := by
  obtain ⟨input,⟨old,start⟩,run⟩ := x.mapped.toSettled
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup ParserJobs.source_parser_actions input
  cases Result.ok_injective (call.symm.trans start)
  exact updated (Settlement.updates run) (origins first.owners)

open signature.equations
open SourceAnswering (stack_pushed)
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root

private inductive Below (s : scope.Scopes) : graph.Instance → graph.Instance → Prop
  | self {i} : Below s i i
  | down {j k i} : j ∈ brood s i → Below s j k → Below s i k

private def AllBelow (s : scope.Scopes) (out : List graph.Instance) (i : graph.Instance) :=
  ∀ k, Below s i k → k ∈ out

private def Finished (s : scope.Scopes) (out : List graph.Instance) : Step → Prop
  | .Visit i => AllBelow s out i
  | .Enter i => i ∈ out ∧ ∀ j ∈ brood s i, inlined s j = false → AllBelow s out j

variable {q r : walk.Pending Step} {ts : List Step} {kind : Bool}

private theorem schedule_part {kids : alloc.vec.Vec graph.Instance} {i : Usize}
    (st : Stack q ts) (le : i.val ≤ kids.val.length)
    (run : schedule_loop q s kind kids i = .ok r) :
    ∃ ys, Stack r ys ∧ ts ⊆ ys ∧
      ∀ x ∈ kids.val.take i.val, inlined s x = kind → Step.Visit x ∈ ys := by
  generalize eq : i.val = n
  induction n generalizing q ts i with
  | zero =>
    have zero := UScalar.eq_of_val_eq (show i.val = (0#usize : Usize).val from eq)
    rw [schedule_loop.eq_def,zero] at run
    simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at run
    cases Result.ok_injective run
    exact ⟨_,st,List.Subset.refl _,by simp⟩
  | succ n ih =>
    have nz : (i != 0#usize) = true := by
      rw [bne_iff_ne]
      intro h
      rw [h] at eq
      simp at eq
    let j := core.num.Usize.saturating_sub i 1#usize
    have down : j.val = n := by rw [SourceChoosing.lowered]; omega
    obtain ⟨x,hit⟩ : ∃ x, kids.val[n]? = some x :=
      ⟨_,List.getElem?_eq_getElem (by omega)⟩
    unfold j at down
    rw [schedule_loop.eq_def] at run
    simp only [nz,ite_true,lift,deref_val,fetch,bind_ok,down,hit] at run
    obtain ⟨l,atL,run⟩ := returned run
    have lev := (SourceScheduledTables.level_iff _).mp atL
    obtain ⟨b,check,run⟩ := returned run
    have same : inlined s x = b := by
      unfold inlined
      rw [lev,Option.bind_some]
      cases h : l.ingress with
      | none => rw [h] at check; exact Result.ok_injective check
      | some a => rw [h] at check; cases a <;> exact Result.ok_injective check
    rw [List.take_add_one,hit]
    split at run
    · rename_i yes
      obtain ⟨z,push,run⟩ := returned run
      obtain ⟨ys,stack,sub,all⟩ := ih (stack_pushed st push) (i := j) (by unfold j; omega) run down
      refine ⟨_,stack,fun _ h => sub (List.mem_cons_of_mem _ h),fun y h inline => ?_⟩
      rcases List.mem_append.mp h with old | last
      · exact all _ old inline
      cases List.mem_singleton.mp last
      exact sub List.mem_cons_self
    · rename_i no
      obtain ⟨ys,stack,sub,all⟩ := ih st (i := j) (by unfold j; omega) run down
      refine ⟨_,stack,sub,fun y h inline => ?_⟩
      rcases List.mem_append.mp h with old | last
      · exact all _ old inline
      cases List.mem_singleton.mp last
      exact absurd (same.symm.trans inline) no

private theorem scheduled {i} (st : Stack q ts) (run : signature.equations.schedule q s i kind = .ok r) :
    ∃ ys, Stack r ys ∧ ts ⊆ ys ∧
      ∀ x ∈ brood s i, inlined s x = kind → Step.Visit x ∈ ys := by
  unfold signature.equations.schedule at run
  obtain ⟨l,atL,run⟩ := returned run
  rw [brood_at ((SourceScheduledTables.level_iff _).mp atL)]
  simpa using schedule_part st (by simp) run

private theorem finish_order (s : scope.Scopes) : ∀ q o ts, Stack q ts →
    Returns (fun z => o.val ⊆ z.val ∧ ∀ x ∈ ts, Finished s z.val x)
      (ordering_loop q s.levels s.order s.earlier s.start s.regions s.unused s.sites s.properties
        s.captures s.inferred s.excluded s.indexed s.module_reads o) := by
  apply ordering_loop.fixpoint_induct s.levels s.order s.earlier s.start s.regions s.unused s.sites
    s.properties s.captures s.inferred s.excluded s.indexed s.module_reads
    (motive := fun loop => ∀ q o ts, Stack q ts →
      Returns (fun z => o.val ⊆ z.val ∧ ∀ x ∈ ts, Finished s z.val x) (loop q o))
  · frame_admissible
  intro loop ih q o ts st z run
  dsimp only at run
  cases ts with
  | nil =>
    rw [st.nil,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨List.Subset.refl _,by simp⟩
  | cons x ts =>
    obtain ⟨q1,pop,st1⟩ := st.pop
    rw [pop,bind_ok] at run
    cases x with
    | Visit i =>
      obtain ⟨_,push,run⟩ := returned run
      obtain ⟨_,pass,run⟩ := returned run
      obtain ⟨_,next,sub,all⟩ := scheduled (stack_pushed st1 push) pass
      obtain ⟨more,done⟩ := ih _ _ _ next _ run
      obtain ⟨here,others⟩ := done _ (sub List.mem_cons_self)
      refine ⟨more,fun y mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | old
      · intro k down
        cases down with
        | self => exact here
        | @down j k _ edge tail =>
          cases h : inlined s j with
          | true => exact (done _ (all _ edge h)) k tail
          | false => exact others j edge h k tail
      exact done y (sub (List.mem_cons_of_mem _ old))
    | Enter i =>
      obtain ⟨_,push,run⟩ := returned run
      obtain ⟨_,pass,run⟩ := returned run
      obtain ⟨_,next,sub,all⟩ := scheduled st1 pass
      obtain ⟨more,done⟩ := ih _ _ _ next _ run
      rw [Host.pushedAny push] at more
      refine ⟨fun _ h => more (List.mem_append_left _ h),fun y mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨more (by simp),fun _ h k => done _ (all _ h k)⟩
      exact done y (sub old)

private theorem covers {o} (tree : Joined s) (run : ordering s = .ok o) :
    s.order.val ⊆ o.val := by
  intro j mem
  refine tree (AllBelow s o.val) ?_ (fun _ old _ h _ down => old _ (.down h down)) j mem _ .self
  intro i hit
  obtain ⟨q,start,st⟩ := Stack.fresh Step
  unfold ordering at run
  change s.order.val[(0#usize : Usize).val]? = some i at hit
  simp only [start,deref_val,fetch,hit,bind_ok] at run
  obtain ⟨_,push,run⟩ := returned run
  exact (finish_order s _ _ _ (stack_pushed st push) _ run).2 _ List.mem_cons_self

/-- A paid analysis registers every scope, independently of its rows. -/
theorem analyzed_order {b : Analysis} (x : Run b) {y z h m}
    (run : signature.equations.System.analyze y x.detected b.scopes b.facts x.meter = .ok (z,h,m))
    (clean : m.failure = none) : b.scopes.order.val ⊆ z.order.val := by
  unfold signature.equations.System.analyze at run
  obtain ⟨size,_,run⟩ := returned run
  obtain ⟨⟨paid,u⟩,spend,run⟩ := returned run
  cases paid with
  | false =>
    simp only [uncurry_apply_pair,Bool.false_eq_true,ite_false] at run
    cases Result.ok_injective run
    obtain ⟨_,act,_,_,fail⟩ := SourceScheduledSettlement.finishes (SourceChoosing.spend_runs x.meter size)
    cases Result.ok_injective (act.symm.trans spend)
    exact (fail rfl clean).elim
  | true =>
    simp only [uncurry_apply_pair,ite_true] at run
    obtain ⟨⟨paid,v⟩,alloc,run⟩ := returned run
    cases paid with
    | false =>
      simp only [uncurry_apply_pair,Bool.false_eq_true,ite_false] at run
      cases Result.ok_injective run
      obtain ⟨_,act,_,_,fail⟩ := SourceScheduledSettlement.finishes (SourceChoosing.allocate_runs u size)
      cases Result.ok_injective (act.symm.trans alloc)
      exact (fail rfl clean).elim
    | true =>
      simp only [uncurry_apply_pair,ite_true] at run
      obtain ⟨⟨_,_⟩,decl,run⟩ := returned run
      cases Result.ok_injective run
      unfold signature.equations.System.declare at decl
      obtain ⟨_,_,decl⟩ := returned decl
      obtain ⟨_,_,decl⟩ := returned decl
      obtain ⟨_,_,decl⟩ := returned decl
      obtain ⟨_,order,decl⟩ := returned decl
      obtain ⟨_,_,decl⟩ := returned decl
      obtain ⟨⟨_,_⟩,_,decl⟩ := returned decl
      cases Result.ok_injective decl
      exact covers (joined x) order

end RustM4.Configured.SourceWrittenSurvey
