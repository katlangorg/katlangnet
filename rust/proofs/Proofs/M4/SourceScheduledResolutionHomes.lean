import Proofs.M4.SourceReachedSettlementRound

/-! The open targets of a body are recorded in its level. The walk of the
scope builder visits them directly after it enters the body. If every target
that the walk can meet belongs to one body and is no part of another
expression, then no earlier visit can have taken it. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas.Std katlang_kernel Ownership SourceScheduledSettlement

/-- One body of a part of the graph. Its open targets have their home there. -/
structure Homestead (g : graph.Graph) (bodies : graph.Instance → Prop)
    (nodes : graph.Node → Prop) (home : graph.Node → Option graph.Instance)
    (i : graph.Instance) (a : graph.Algorithm) : Prop where
  opens : ∃ v, g.rows.val[a.opens.val]? = some v ∧ v.val.Nodup ∧
    (a.kind = .Family → v.val = []) ∧ ∀ n ∈ v.val, nodes n ∧ home n = some i
  output : ∃ v, g.rows.val[a.output.val]? = some v ∧ ∀ n ∈ v.val, nodes n ∧ home n = none
  arms : a.kind = .Family → ∀ x ∈ a.arms.val, bodies x.body
  members : a.kind ≠ .Family → ∀ m ∈ a.properties.val,
    ∃ p, g.members.val[m.val]? = some p ∧ bodies p.body

/-- A part of the graph that the scope walk does not leave. `home` names the
body that opens an expression. No row, operand or fallback has a home. -/
structure Homed (g : graph.Graph) (bodies : graph.Instance → Prop)
    (nodes : graph.Node → Prop) (home : graph.Node → Option graph.Instance) : Prop where
  body : ∀ i, bodies i → ∃ a, g.bodies.val[i.val]? = some a ∧
    Homestead g bodies nodes home i a
  node : ∀ n, nodes n → ∃ e xs, g.nodes.val[n.val]? = some e ∧ children g e.term = some xs ∧
    (∀ x ∈ xs, nodes x.1 ∧ home x.1 = none) ∧ ∀ i, e.term = .Block i → bodies i

variable {g : graph.Graph} {p : prelude.Prelude} {s t u : scope.Scopes} {root : graph.Instance}
  {bodies : graph.Instance → Prop} {nodes : graph.Node → Prop}
  {home : graph.Node → Option graph.Instance} {i j : graph.Instance} {n : graph.Node}

/-- The level of a body has recorded an expression. -/
private def Kept (s : scope.Scopes) (i : graph.Instance) (n : graph.Node) : Prop :=
  ∃ l, s.levels.val[i.val]? = some l ∧ n ∈ l.occurrences.val

/-- A waiting task stays inside the part, and an open target waits for its home. -/
private def Due (bodies : graph.Instance → Prop) (nodes : graph.Node → Prop)
    (home : graph.Node → Option graph.Instance) : scope.Task → Prop
  | .Enter e => bodies e.body
  | .Visit n r => nodes n ∧ ∀ i, home n = some i → r.owner = i
  | .Children n _ _ => nodes n

private structure Walk (g : graph.Graph) (bodies : graph.Instance → Prop)
    (home : graph.Node → Option graph.Instance) (s : scope.Scopes) (xs : Jobs) : Prop where
  seen : ∀ (n : graph.Node) r i, s.sites.val[n.val]? = some (some r) → home n = some i → Kept s i n
  inside : ∀ i ∈ s.order.val, bodies i
  waits : ∀ i ∈ s.order.val, ∀ a v, g.bodies.val[i.val]? = some a →
    g.rows.val[a.opens.val]? = some v → ∀ n ∈ v.val, Kept s i n ∨ ∃ r, scope.Task.Visit n r ∈ xs

private theorem Homed.opens (part : Homed g bodies nodes home) (here : bodies i) {a v}
    (body : g.bodies.val[i.val]? = some a) (row : g.rows.val[a.opens.val]? = some v) :
    v.val.Nodup ∧ (a.kind = .Family → v.val = []) ∧ ∀ n ∈ v.val, nodes n ∧ home n = some i := by
  obtain ⟨b,read,stead⟩ := part.body i here
  cases Option.some.inj (body.symm.trans read)
  obtain ⟨w,again,facts⟩ := stead.opens
  cases Option.some.inj (row.symm.trans again)
  exact facts

private theorem consecutive {o : graph.Instance} {k : Nat} {xs : List graph.Node}
    {rs : List scope.Row} (rows : Consecutive o k xs rs) : ∀ r ∈ rs, r.value ∈ xs := by
  induction rows with
  | endAt => simp
  | next _ ih =>
    intro r hit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih r hit)

private theorem woven (part : Homed g bodies nodes home) {o ns ms k m rs}
    (free : ∀ n ∈ ns, nodes n ∧ home n = none) (rows : Woven g o ns ms k m rs) :
    (∀ m ∈ ms, ∃ p, g.members.val[m.val]? = some p ∧ bodies p.body) →
      ∀ r ∈ rs, nodes r.value ∧ home r.value = none := by
  induction rows with
  | nil => simp
  | skip _ _ _ _ ih => exact fun all => ih fun m hit => all m (List.mem_cons_of_mem _ hit)
  | @holder m p a ms i j rows n row rhs member body _ stored tail _ ih =>
    intro all r hit
    rcases List.mem_append.mp hit with hit | hit
    · rcases List.mem_append.mp hit with hit | hit
      · exact free _ (List.mem_of_mem_drop (List.mem_of_mem_take (consecutive tail r hit)))
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      obtain ⟨q,again,inside⟩ := all m List.mem_cons_self
      cases Option.some.inj (member.symm.trans again)
      obtain ⟨b,read,stead⟩ := part.body _ inside
      cases Option.some.inj (body.symm.trans read)
      obtain ⟨v,at_,each⟩ := stead.output
      obtain ⟨w,also,rfl⟩ := stored
      cases Option.some.inj (at_.symm.trans also)
      exact each x mem
    exact ih (fun m hit => all m (List.mem_cons_of_mem _ hit)) r hit

/-- A written row is an output of the body or of one of its holders. -/
private theorem Homed.written (part : Homed g bodies nodes home) (here : bodies i) {a rs}
    (body : g.bodies.val[i.val]? = some a) (kind : a.kind ≠ .Family)
    (rows : Written g i rs) : ∀ r ∈ rs, nodes r.value ∧ home r.value = none := by
  obtain ⟨b,read,stead⟩ := part.body i here
  cases Option.some.inj (body.symm.trans read)
  obtain ⟨c,ns,k,left,right,again,⟨v,row,rfl⟩,mixed,tail,rfl⟩ := rows
  cases Option.some.inj (body.symm.trans again)
  obtain ⟨w,same,free⟩ := stead.output
  cases Option.some.inj (row.symm.trans same)
  intro r hit
  rcases List.mem_append.mp hit with hit | hit
  · exact woven part free mixed (stead.members kind) r hit
  exact free _ (List.mem_of_mem_drop (consecutive tail r hit))

/-- Entering a level changes no record. -/
private theorem entered {e a l outer jobs ts} (slot : Fresh g s e a l outer ts)
    (registered : Enrolled g p s e a l outer t jobs) (h : Kept s i n) : Kept t i n := by
  obtain ⟨v,w,cs,_,_,levels,_⟩ := registered.placed
  obtain ⟨k,read,hit⟩ := h
  unfold Kept
  rw [levels]
  by_cases one : i = container s e
  · subst one
    rw [List.getElem?_set_self (by
      rw [List.length_set]
      exact (List.getElem?_eq_some_iff.mp slot.ancestor).choose)]
    cases Option.some.inj (read.symm.trans slot.ancestor)
    exact ⟨_,rfl,hit⟩
  rw [List.getElem?_set_ne fun eq => one (UScalar.eq_of_val_eq eq.symm)]
  by_cases two : i = e.body
  · subst two
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp slot.level).choose]
    cases Option.some.inj (read.symm.trans slot.level)
    exact ⟨_,rfl,hit⟩
  rw [List.getElem?_set_ne fun eq => two (UScalar.eq_of_val_eq eq.symm)]
  exact ⟨k,read,hit⟩

/-- A visit records its expression with its owner and keeps every record. -/
private theorem recorded {r l} (here : s.levels.val[r.owner.val]? = some l)
    (record : Attached s n r l t) : Kept t r.owner n ∧ ∀ i m, Kept s i m → Kept t i m := by
  obtain ⟨v,added,levels⟩ := record.levels
  have low := (List.getElem?_eq_some_iff.mp here).choose
  constructor
  · refine ⟨_,by rw [levels,List.getElem?_set_self low],?_⟩
    change n ∈ v.val
    simp [added]
  intro i m old
  obtain ⟨k,read,hit⟩ := old
  unfold Kept
  rw [levels]
  by_cases one : i = r.owner
  · subst one
    rw [List.getElem?_set_self low]
    cases Option.some.inj (read.symm.trans here)
    refine ⟨_,rfl,?_⟩
    change m ∈ v.val
    simp [added,hit]
  rw [List.getElem?_set_ne fun eq => one (UScalar.eq_of_val_eq eq.symm)]
  exact ⟨k,read,hit⟩

private theorem advance {x ts us} (part : Homed g bodies nodes home)
    (old : Walk g bodies home s (x :: ts)) (due : ∀ y ∈ x :: ts, Due bodies nodes home y)
    (event : Event g p s ts x u us) :
    Walk g bodies home u us ∧ ∀ y ∈ us, Due bodies nodes home y := by
  have first := due x List.mem_cons_self
  have rest : ∀ y ∈ ts, Due bodies nodes home y :=
    fun y hit => due y (List.mem_cons_of_mem _ hit)
  cases event with
  | shared | last =>
    refine ⟨⟨old.seen,old.inside,fun i hit a v body row n mem => ?_⟩,rest⟩
    refine (old.waits i hit a v body row n mem).imp_right ?_
    rintro ⟨r,wait⟩
    rcases List.mem_cons.mp wait with eq | wait
    · cases eq
    exact ⟨r,wait⟩
  | present r seen =>
    refine ⟨⟨old.seen,old.inside,fun i hit a v body row n mem => ?_⟩,rest⟩
    refine (old.waits i hit a v body row n mem).elim .inl ?_
    rintro ⟨r,wait⟩
    rcases List.mem_cons.mp wait with eq | wait
    · cases eq
      exact .inl (old.seen _ _ i seen ((part.opens (old.inside i hit) body row).2.2 _ mem).2)
    exact .inr ⟨r,wait⟩
  | @child m e xs x pos r w w' read order index _ =>
    refine ⟨⟨old.seen,old.inside,fun i hit a v body row n mem => ?_⟩,fun y hit => ?_⟩
    · refine (old.waits i hit a v body row n mem).imp_right ?_
      rintro ⟨r,wait⟩
      rcases List.mem_cons.mp wait with eq | wait
      · cases eq
      exact ⟨r,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ wait)⟩
    obtain ⟨e',xs',again,same,parts,_⟩ := part.node m first
    cases Option.some.inj (read.symm.trans again)
    cases Option.some.inj (order.symm.trans same)
    have good := parts _ (List.mem_of_getElem? index)
    have node : (address (x,pos)).1 = x := by cases pos <;> rfl
    rw [node] at good
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨good.1,fun i at_ => by rw [good.2] at at_; cases at_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · exact first
    exact rest y hit
  | @occurrence m e l r _ next read free here bound record =>
    obtain ⟨mine,keep⟩ := recorded here record
    have low := (List.getElem?_eq_some_iff.mp free).choose
    refine ⟨⟨?_,by rw [record.order]; exact old.inside,?_⟩,fun y hit => ?_⟩
    · intro n r' i at_ housed
      by_cases same : n = m
      · subst same
        rw [← first.2 i housed]
        exact mine
      rw [record.sites,List.getElem?_set_ne fun eq => same (UScalar.eq_of_val_eq eq.symm)] at at_
      exact keep i n (old.seen n r' i at_ housed)
    · rw [record.order]
      intro i hit a v body row n mem
      rcases old.waits i hit a v body row n mem with done | ⟨r',wait⟩
      · exact .inl (keep i n done)
      rcases List.mem_cons.mp wait with eq | wait
      · cases eq
        rw [← first.2 i ((part.opens (old.inside i hit) body row).2.2 _ mem).2]
        exact .inl mine
      exact .inr ⟨r',List.mem_cons_of_mem _ wait⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · unfold continues at bound
      split at bound
      · next b form =>
        obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp bound
        obtain ⟨e',_,again,_,_,blocks⟩ := part.node m first.1
        cases Option.some.inj (read.symm.trans again)
        have good := blocks b form
        unfold below
        split <;> exact good
      cases Option.some.inj bound
      exact first.1
    exact rest y hit
  | @openLevel e a l outer _ jobs slot _ registered =>
    have keep := fun {i n} => entered (i := i) (n := n) slot registered
    obtain ⟨v,w,cs,_,_,_,rows,work⟩ := registered.placed
    have body := slot.body
    obtain ⟨a',read,stead⟩ := part.body e.body first
    cases Option.some.inj (body.symm.trans read)
    refine ⟨⟨?_,?_,?_⟩,fun y hit => ?_⟩
    · intro n r i at_ housed
      rw [registered.sites] at at_
      exact keep (old.seen n r i at_ housed)
    · intro i hit
      rw [registered.order] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact old.inside i hit
      cases List.mem_singleton.mp hit
      exact first
    · intro i hit b v' known row n mem
      rw [registered.order] at hit
      rcases List.mem_append.mp hit with hit | hit
      · refine (old.waits i hit b v' known row n mem).imp keep ?_
        rintro ⟨r,wait⟩
        rcases List.mem_cons.mp wait with eq | wait
        · cases eq
        exact ⟨r,List.mem_append_right _ wait⟩
      cases List.mem_singleton.mp hit
      cases Option.some.inj (known.symm.trans body)
      unfold adopted at work
      split at work
      · next family =>
        rw [(part.opens first body row).2.1 family] at mem
        cases mem
      obtain ⟨_,⟨w',stored,rfl⟩,rfl⟩ := work
      cases Option.some.inj (row.symm.trans stored)
      exact .inr ⟨_,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨n,mem,rfl⟩)))⟩
    rcases List.mem_append.mp hit with new | hit
    · unfold adopted at work
      split at work
      · next family =>
        obtain ⟨len,each⟩ := work
        obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp new
        have low := len ▸ (List.getElem?_eq_some_iff.mp at_).choose
        have cap := low.trans_le a.arms.property
        obtain ⟨w,rfl⟩ : ∃ w : Usize, w.val = j := ⟨Usize.ofNatCore j (by
          simp [Usize.max,Usize.numBits] at cap ⊢
          omega),rfl⟩
        cases Option.some.inj (at_.symm.trans (each w _ (List.getElem?_eq_getElem low)))
        exact stead.arms family _ (List.getElem_mem low)
      next kind =>
      obtain ⟨_,⟨w',stored,rfl⟩,rfl⟩ := work
      rcases List.mem_append.mp new with front | row
      · rcases List.mem_append.mp front with head | prop
        · obtain ⟨n,mem,rfl⟩ := List.mem_map.mp head
          obtain ⟨good,housed⟩ := (part.opens first body stored).2.2 n mem
          exact ⟨good,fun i at_ => Option.some.inj (housed.symm.trans at_)⟩
        obtain ⟨m,mem,made⟩ := List.mem_filterMap.mp prop
        obtain ⟨q,read,made⟩ := Option.bind_eq_some_iff.mp made
        obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
        split at made
        · cases made
        cases Option.some.inj made
        obtain ⟨_,again,good⟩ := stead.members kind m mem
        cases Option.some.inj (read.symm.trans again)
        exact good
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp row
      obtain ⟨good,free⟩ := part.written first body kind rows r mem
      exact ⟨good,fun i at_ => by rw [free] at at_; cases at_⟩
    exact rest y hit

private theorem trace {xs ts} (part : Homed g bodies nodes home)
    (start : Walk g bodies home s xs) (due : ∀ y ∈ xs, Due bodies nodes home y)
    (path : Prefix g p s xs t ts) :
    Walk g bodies home t ts ∧ ∀ y ∈ ts, Due bodies nodes home y := by
  induction path with
  | refl => exact ⟨start,due⟩
  | next _ event ih => exact advance part ih.1 ih.2 event

/-- The scope builder records every open target of an ordered body in the level
of that body. -/
theorem homed_opens (part : Homed g bodies nodes home) (here : bodies root)
    (source : Completion.ScopeOrigins g p (some root) s) :
    SourceReachedSettlement.Opened g s := by
  obtain ⟨base,math,first,last,_,start,_,_,_,⟨a,_,path⟩,_,_,_,_,_,order,_,flags⟩ := source
  have none : ∀ (n : graph.Node) r, first.sites.val[n.val]? ≠ some (some r) := by
    intro n r read
    rw [start.sites] at read
    cases List.eq_of_mem_replicate (List.mem_of_getElem? read)
  have done := (trace part (xs := firstTask p root a)
    ⟨fun n r _ read => absurd read (none n r),by simp [start.order],by simp [start.order]⟩
    (fun y hit => by cases List.mem_singleton.mp hit; exact here) path).1
  intro i hit
  rw [order] at hit
  unfold targets
  split
  · next b body =>
    split
    · next v row =>
      have each := done.waits i hit b v body row
      have once := (part.opens (done.inside i hit) body row).1
      cases filled : v.val with
      | nil => simp
      | cons n ns =>
        obtain ⟨k,read,_⟩ := (each n (by simp [filled])).resolve_right (by simp)
        obtain ⟨k',now,same⟩ : ∃ k', s.levels.val[i.val]? = some k' ∧
            k'.occurrences = k.occurrences := by
          obtain ⟨low,eq⟩ := List.getElem?_eq_some_iff.mp read
          have low' := flags.length_eq ▸ low
          have pair := flags.get low low'
          simp only [List.get_eq_getElem,eq] at pair
          exact ⟨_,List.getElem?_eq_getElem low',by rw [pair]⟩
        have all : v.val ⊆ k'.occurrences.val := by
          intro m mem
          obtain ⟨q,again,held⟩ := (each m mem).resolve_right (by simp)
          cases Option.some.inj (read.symm.trans again)
          rw [same]
          exact held
        have := List.Nodup.length_le_of_subset once all
        simp only [span,now]
        rw [filled] at this
        omega
    · exact Nat.zero_le _
  · exact Nat.zero_le _

end RustM4.Configured.SourceScheduledResolution
