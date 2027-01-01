import Proofs.M4.SourceSelectingBase

/-! The order of registration. The child lists of the scopes form a tree, so the
walk over them meets each body at most once. -/

namespace RustM4.Configured.SourceSelecting

open Aeneas Aeneas.Std Result katlang_kernel RustM2 SourceScheduledSettlement SourceChoosing

variable {s : scope.Scopes} {i j x : graph.Instance} {inl : graph.Instance → Bool}

/-- The child list of a body. -/
def brood (s : scope.Scopes) (i : graph.Instance) : List graph.Instance :=
  ((s.levels.val[i.val]?).map fun l => l.children.val).getD []

theorem brood_at {l : scope.Level} (read : s.levels.val[i.val]? = some l) : brood s i = l.children.val := by
  simp [brood,read]

private theorem brood_level (mem : x ∈ brood s i) : ∃ l, s.levels.val[i.val]? = some l ∧ x ∈ l.children.val := by
  unfold brood at mem
  cases read : s.levels.val[i.val]? with
  | none => simp [read] at mem
  | some l => exact ⟨l,rfl,by simpa [read] using mem⟩

theorem Branching.brood_once (t : Branching s) (i : graph.Instance) : (brood s i).Nodup := by
  unfold brood
  cases read : s.levels.val[i.val]? with
  | none => simp
  | some l => simpa using (List.nodup_flatMap.mp t.once).1 l (List.mem_of_getElem? read)

/-- A body has at most one parent. -/
theorem Branching.parent (t : Branching s) (one : x ∈ brood s i) (two : x ∈ brood s j) : i = j := by
  obtain ⟨l,left,mem⟩ := brood_level one
  obtain ⟨k,right,mem'⟩ := brood_level two
  obtain ⟨low,eq⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨low',eq'⟩ := List.getElem?_eq_some_iff.mp right
  have apart := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp t.once).2
  rcases lt_trichotomy i.val j.val with less | same | more
  · have := apart i.val j.val low low' less
    simp only [Function.onFun,eq,eq'] at this
    exact absurd mem' (this mem)
  · exact UScalar.eq_of_val_eq same
  · have := apart j.val i.val low' low more
    simp only [Function.onFun,eq,eq'] at this
    exact absurd mem (this mem')

/-- The body of a waiting step. -/
private def whose : signature.equations.Step → graph.Instance
  | .Visit i => i
  | .Enter i => i

/-- The registered bodies and the bodies of the waiting steps. Each one except the root was
released by its parent, which has been entered, or visited if the body stands in a row. -/
private structure Toll (s : scope.Scopes) (inl : graph.Instance → Bool) (root : graph.Instance) (rank : graph.Instance → Nat)
    (out : List graph.Instance) (todo : List signature.equations.Step) : Prop where
  once : (out ++ todo.map whose).Nodup
  inside : ∀ x ∈ out ++ todo.map whose, x ∈ s.order.val
  above : ∀ x ∈ out ++ todo.map whose, rank root ≤ rank x
  released : ∀ x ∈ out ++ todo.map whose, x = root ∨
    ∃ p, x ∈ brood s p ∧ (p ∈ out ∨ (.Enter p ∈ todo ∧ inl x = true))

private theorem Toll.few {root : graph.Instance} {rank : graph.Instance → Nat} {out : List graph.Instance}
    {todo : List signature.equations.Step} (t : Toll s inl root rank out todo) :
    out.length + todo.length ≤ s.order.val.length := by
  have := (List.subperm_of_subset t.once t.inside).length_le
  simpa using this

private def steps : List signature.equations.Step → Nat
  | [] => 0
  | .Visit _::xs => 2 + steps xs
  | .Enter _::xs => 1 + steps xs

private theorem steps_visits (xs : List graph.Instance) (todo : List signature.equations.Step) :
    steps (xs.map signature.equations.Step.Visit ++ todo) = 2 * xs.length + steps todo := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.cons_append,steps,ih,List.length_cons]; omega

variable {root : graph.Instance} {rank : graph.Instance → Nat} {out : List graph.Instance}
  {todo : List signature.equations.Step}

/-- Released bodies that are new join the waiting steps. -/
private theorem Toll.join (t : Toll s inl root rank out todo) {xs : List graph.Instance} (once : xs.Nodup)
    (fresh : ∀ x ∈ xs, x ∉ out ++ todo.map whose) (inside : ∀ x ∈ xs, x ∈ s.order.val)
    (above : ∀ x ∈ xs, rank root ≤ rank x)
    (released : ∀ x ∈ xs, ∃ p, x ∈ brood s p ∧ (p ∈ out ∨ (.Enter p ∈ todo ∧ inl x = true))) :
    Toll s inl root rank out (xs.map signature.equations.Step.Visit ++ todo) := by
  have names : (xs.map signature.equations.Step.Visit ++ todo).map whose = xs ++ todo.map whose := by
    rw [List.map_append,List.map_map]
    congr 1
    exact List.map_id _
  have split : ∀ x ∈ out ++ (xs ++ todo.map whose), x ∈ xs ∨ x ∈ out ++ todo.map whose := by
    intro x mem
    simp only [List.mem_append] at mem ⊢
    tauto
  have enter : ∀ p, .Enter p ∈ todo → .Enter p ∈ xs.map signature.equations.Step.Visit ++ todo :=
    fun p h => List.mem_append_right _ h
  refine ⟨?_,?_,?_,?_⟩ <;> rw [names]
  · have order : (out ++ (xs ++ todo.map whose)).Perm (xs ++ (out ++ todo.map whose)) := by
      rw [←List.append_assoc,←List.append_assoc]
      exact List.perm_append_comm.append_right _
    rw [order.nodup_iff,List.nodup_append']
    exact ⟨once,t.once,fun x one two => fresh x one two⟩
  · intro x mem
    rcases split x mem with new | old
    · exact inside x new
    · exact t.inside x old
  · intro x mem
    rcases split x mem with new | old
    · exact above x new
    · exact t.above x old
  · intro x mem
    rcases split x mem with new | old
    · obtain ⟨p,one,two⟩ := released x new
      exact .inr ⟨p,one,two.imp_right fun h => ⟨enter p h.1,h.2⟩⟩
    · rcases t.released x old with one | ⟨p,one,two⟩
      · exact .inl one
      · exact .inr ⟨p,one,two.imp_right fun h => ⟨enter p h.1,h.2⟩⟩

/-- A visited body is entered later, after the blocks in its rows. -/
private theorem Toll.visit (b : Branching s) (ranks : ∀ i, ∀ x ∈ brood s i, rank i < rank x)
    (t : Toll s inl root rank out (.Visit i::todo)) : Toll s inl root rank out
      (((brood s i).filter fun x => inl x).map signature.equations.Step.Visit ++ .Enter i::todo) := by
  have here : i ∈ out ++ (signature.equations.Step.Visit i::todo).map whose := by simp [whose]
  have next : Toll s inl root rank out (.Enter i::todo) := by
    refine ⟨t.once,t.inside,t.above,fun x mem => ?_⟩
    rcases t.released x mem with one | ⟨p,one,two⟩
    · exact .inl one
    · refine .inr ⟨p,one,two.imp_right fun h => ⟨?_,h.2⟩⟩
      rcases List.mem_cons.mp h.1 with bad | old
      · cases bad
      · exact List.mem_cons_of_mem _ old
  refine next.join ((b.brood_once i).filter _) (fun x mem old => ?_) (fun x mem => ?_) (fun x mem => ?_) fun x mem => ?_
  all_goals obtain ⟨child,inline⟩ := List.mem_filter.mp mem
  · have up := ranks i x child
    rcases t.released x old with rfl | ⟨p,one,two⟩
    · have := t.above i here
      omega
    · obtain rfl := b.parent one child
      have apart := List.nodup_append'.mp t.once
      rcases two with gone | ⟨wait,_⟩
      · exact apart.2.2 gone (by simp [whose])
      · rcases List.mem_cons.mp wait with bad | wait
        · cases bad
        · have := (List.nodup_cons.mp (by simpa only [List.map_cons] using apart.2.1)).1
          exact this (List.mem_map.mpr ⟨_,wait,rfl⟩)
  · obtain ⟨l,read,mem⟩ := brood_level child
    exact b.within i l (t.inside i here) read x mem
  · have := ranks i x child
    have := t.above i here
    omega
  · exact ⟨i,child,.inr ⟨by simp,inline⟩⟩

/-- An entered body is registered, and its other children wait. -/
private theorem Toll.enter (b : Branching s) (ranks : ∀ i, ∀ x ∈ brood s i, rank i < rank x)
    (t : Toll s inl root rank out (.Enter i::todo)) : Toll s inl root rank (out ++ [i])
      (((brood s i).filter fun x => !inl x).map signature.equations.Step.Visit ++ todo) := by
  have here : i ∈ out ++ (signature.equations.Step.Enter i::todo).map whose := by simp [whose]
  have list : (out ++ [i]) ++ todo.map whose = out ++ (signature.equations.Step.Enter i::todo).map whose := by
    simp [whose]
  have next : Toll s inl root rank (out ++ [i]) todo := by
    refine ⟨by rw [list]; exact t.once,by rw [list]; exact t.inside,by rw [list]; exact t.above,fun x mem => ?_⟩
    rw [list] at mem
    rcases t.released x mem with one | ⟨p,one,two⟩
    · exact .inl one
    · refine .inr ⟨p,one,?_⟩
      rcases two with gone | ⟨wait,kind⟩
      · exact .inl (List.mem_append_left _ gone)
      · rcases List.mem_cons.mp wait with eq | old
        · cases eq
          exact .inl (by simp)
        · exact .inr ⟨old,kind⟩
  refine next.join ((b.brood_once i).filter _) (fun x mem old => ?_) (fun x mem => ?_) (fun x mem => ?_) fun x mem => ?_
  all_goals obtain ⟨child,other⟩ := List.mem_filter.mp mem
  · rw [list] at old
    have up := ranks i x child
    rcases t.released x old with rfl | ⟨p,one,two⟩
    · have := t.above i here
      omega
    · obtain rfl := b.parent one child
      have apart := List.nodup_append'.mp t.once
      rcases two with gone | ⟨_,inline⟩
      · exact apart.2.2 gone (by simp [whose])
      · simp [inline] at other
  · obtain ⟨l,read,mem⟩ := brood_level child
    exact b.within i l (t.inside i here) read x mem
  · have := ranks i x child
    have := t.above i here
    omega
  · exact ⟨i,child,.inl (by simp)⟩

/-- The body of a block that stands in a row. -/
def inlined (s : scope.Scopes) (x : graph.Instance) : Bool :=
  match (s.levels.val[x.val]?).bind fun l => l.ingress with
  | some (.Inline _) => true
  | _ => false

private theorem schedule_loop_runs {children : alloc.vec.Vec graph.Instance} (kind : Bool)
    (stored : ∀ x ∈ children.val, x.val < s.levels.val.length) : ∀ (n : Nat) (i : Usize)
      (q : walk.Pending signature.equations.Step) (todo : List signature.equations.Step), i.val = n →
      n ≤ children.val.length → RustM4.Stack q todo →
      ((children.val.take n).filter fun x => inlined s x = kind).length + todo.length ≤ Usize.max →
      signature.equations.schedule_loop q s kind children i ⦃ r => RustM4.Stack r
        (((children.val.take n).filter fun x => inlined s x = kind).map signature.equations.Step.Visit ++ todo) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro i q todo zero _ stack _
    have none' : i = 0#usize := UScalar.eq_of_val_eq zero
    rw [signature.equations.schedule_loop.eq_def]
    simp only [none',bne_self_eq_false,Bool.false_eq_true,ite_false]
    exact returns rfl (by simpa using stack)
  | succ n ih =>
    intro i q todo at' low stack room
    have some' : (i != 0#usize) = true := by
      rw [bne_iff_ne]
      intro eq
      rw [eq] at at'
      simp at at'
    have down : (core.num.Usize.saturating_sub i 1#usize).val = n := by rw [lowered]; omega
    obtain ⟨x,read⟩ : ∃ x, children.val[n]? = some x := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have mem := List.mem_of_getElem? read
    obtain ⟨l,level⟩ : ∃ l, s.levels.val[x.val]? = some l := ⟨_,List.getElem?_eq_getElem (stored x mem)⟩
    have parts : children.val.take (n+1) = children.val.take n ++ [x] := by
      rw [List.take_add_one,read]; rfl
    have kind' : inlined s x = match l.ingress with | some (.Inline _) => true | _ => false := by
      unfold inlined; rw [level]; rfl
    rw [signature.equations.schedule_loop.eq_def]
    simp only [some',ite_true,lift,deref_val,fetch,bind_ok,down,read,(SourceScheduledTables.level_iff _).mpr level]
    refine via (fun b => b = inlined s x) ?_ fun b eq => ?_
    · rw [kind']
      cases l.ingress with
      | none => exact returns rfl rfl
      | some i => cases i <;> exact returns rfl rfl
    subst eq
    rw [parts,List.filter_append] at room ⊢
    by_cases same : inlined s x = kind
    · simp only [same,ite_true,List.filter_cons,decide_true,List.filter_nil,List.length_append,List.length_cons,
        List.length_nil,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append] at room ⊢
      obtain ⟨r,push,stack'⟩ := stack.push (.Visit x) (by omega)
      rw [push,bind_ok]
      exact ih _ r _ down (by omega) stack' (by simp only [List.length_cons]; omega)
    · simp only [same,ite_false,List.filter_cons,decide_false,Bool.false_eq_true,List.filter_nil,List.append_nil] at room ⊢
      exact ih _ q todo down (by omega) stack room

/-- The children of one kind. -/
private def litter (s : scope.Scopes) (i : graph.Instance) (kind : Bool) : List graph.Instance :=
  (brood s i).filter fun x => inlined s x = kind

private theorem schedule_runs (b : Branching s) (i : graph.Instance) (here : i ∈ s.order.val) (kind : Bool)
    {q : walk.Pending signature.equations.Step} (stack : RustM4.Stack q todo)
    (room : (litter s i kind).length + todo.length ≤ Usize.max) :
    signature.equations.schedule q s i kind ⦃ r => RustM4.Stack r
      ((litter s i kind).map signature.equations.Step.Visit ++ todo) ⦄ := by
  obtain ⟨l,level⟩ : ∃ l, s.levels.val[i.val]? = some l := ⟨_,List.getElem?_eq_getElem (b.stored i here)⟩
  have eq := brood_at level
  unfold litter at room ⊢
  rw [eq] at room ⊢
  unfold signature.equations.schedule
  rw [(SourceScheduledTables.level_iff _).mpr level,bind_ok]
  have := schedule_loop_runs (children := l.children) kind
    (fun x mem => b.stored x (b.within i l here level x mem)) l.children.val.length (alloc.vec.Vec.len l.children) q todo
    (by simp) le_rfl stack (by rw [List.take_length]; exact room)
  rwa [List.take_length] at this

private theorem ordering_loop_runs (b : Branching s) (ranks : ∀ i, ∀ x ∈ brood s i, rank i < rank x) :
    ∀ (n : Nat) (q : walk.Pending signature.equations.Step) (o : alloc.vec.Vec graph.Instance)
      (todo : List signature.equations.Step), RustM4.Stack q todo → Toll s (inlined s) root rank o.val todo →
      2 * (s.order.val.length - (o.val.length + todo.length)) + steps todo ≤ n →
      signature.equations.ordering_loop q s.levels s.order s.earlier s.start s.regions s.unused s.sites s.properties
        s.captures s.inferred s.excluded s.indexed s.module_reads o
        ⦃ o => o.val.Nodup ∧ ∀ i ∈ o.val, i ∈ s.order.val ⦄ := by
  have small := s.order.property
  intro n
  induction n with
  | zero =>
    intro q o todo stack toll less
    cases todo with
    | nil =>
      rw [signature.equations.ordering_loop.eq_def,stack.nil,bind_ok]
      exact returns rfl ⟨by simpa using toll.once,fun i mem => toll.inside i (by simp [mem])⟩
    | cons x xs => cases x <;> simp only [steps] at less <;> omega
  | succ n ih =>
    intro q o todo stack toll less
    rw [signature.equations.ordering_loop.eq_def]
    cases todo with
    | nil =>
      rw [stack.nil,bind_ok]
      exact returns rfl ⟨by simpa using toll.once,fun i mem => toll.inside i (by simp [mem])⟩
    | cons x xs =>
      obtain ⟨r,pop,stack1⟩ := stack.pop
      have few := toll.few
      rw [pop,bind_ok]
      simp only [uncurry_apply_pair]
      cases x with
      | Visit i =>
        have here := toll.inside i (by simp [whose])
        have next := toll.visit b ranks
        have most := next.few
        have same : ((brood s i).filter fun x => inlined s x) = litter s i true := List.filter_congr fun x _ => by simp
        rw [same] at next most
        simp only [List.length_cons,List.length_append,List.length_map] at few most
        obtain ⟨r1,push,stack2⟩ := stack1.push (.Enter i) (by omega)
        simp only [push,bind_ok]
        step with schedule_runs b i here true stack2 (by simp only [List.length_cons]; omega) as ⟨r2,stack3⟩
        refine ih r2 o _ stack3 next ?_
        rw [steps_visits]
        simp only [steps,List.length_cons,List.length_append,List.length_map] at less ⊢
        omega
      | Enter i =>
        have here := toll.inside i (by simp [whose])
        have next := toll.enter b ranks
        have most := next.few
        have same : ((brood s i).filter fun x => !inlined s x) = litter s i false :=
          List.filter_congr fun x _ => by cases inlined s x <;> rfl
        rw [same] at next most
        simp only [List.length_cons,List.length_append,List.length_map,List.length_nil] at few most
        obtain ⟨o1,push,grown⟩ := RustM2.push o i (by omega)
        simp only [push,bind_ok]
        step with schedule_runs b i here false stack1 (by omega) as ⟨r2,stack2⟩
        refine ih r2 o1 _ stack2 (by rw [grown]; exact next) ?_
        rw [steps_visits,grown]
        simp only [steps,List.length_cons,List.length_append,List.length_map,List.length_nil] at less ⊢
        omega

/-- Each registered body occurs once, and it is in the order of the scopes. -/
theorem ordering_runs (b : Branching s) :
    signature.equations.ordering s ⦃ o => o.val.Nodup ∧ ∀ i ∈ o.val, i ∈ s.order.val ⦄ := by
  obtain ⟨rank,ranked⟩ := b.ranked
  have ranks : ∀ i, ∀ x ∈ brood s i, rank i < rank x := by
    intro i x mem
    obtain ⟨l,read,mem⟩ := brood_level mem
    exact ranked i l read x mem
  obtain ⟨q,start,stack⟩ := RustM4.Stack.fresh signature.equations.Step
  unfold signature.equations.ordering
  rw [start,bind_ok]
  simp only [deref_val,fetch,bind_ok]
  cases first : s.order.val[(0#usize : Usize).val]? with
  | none =>
    simp only [bind_ok]
    refine ordering_loop_runs (root := 0#usize) b ranks _ q _ [] stack ?_ le_rfl
    exact ⟨by simp,by simp,by simp,by simp⟩
  | some root =>
    obtain ⟨r,push,stack'⟩ := stack.push (.Visit root) (by have := RustM2.room; simp; omega)
    simp only [push,bind_ok]
    refine ordering_loop_runs (root := root) b ranks _ r _ [.Visit root] stack' ?_ le_rfl
    exact ⟨by simp,by simpa [whose] using List.mem_of_getElem? first,by simp [whose],by simp [whose]⟩

end RustM4.Configured.SourceSelecting
