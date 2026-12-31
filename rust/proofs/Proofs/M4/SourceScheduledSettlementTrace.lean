import Proofs.M4.SourceScheduledSettlementHeights

/-! Follow the scope builder once more, now with heights. The levels above
a body and the frames below it together stay under one fixed bound, because
a body charges a frame when its own level is added. The written parent of a
recorded expression was recorded before it. -/

namespace RustM4.Configured.SourceScheduledSettlement

open Aeneas.Std katlang_kernel Ownership Structural SourceScheduledTables

/-- At most `k` entered levels lie on the way up from `i`. -/
inductive Chain (ls : List scope.Level) : Nat → graph.Instance → Prop
  | top {k i l} (read : ls[i.val]? = some l) (seen : l.ingress ≠ none)
      (free : l.parent = none) : Chain ls (k+1) i
  | up {k i j l} (read : ls[i.val]? = some l) (seen : l.ingress ≠ none)
      (above : l.parent = some j) (rest : Chain ls k j) : Chain ls (k+1) i

/-- The recorded parents above a recorded expression. -/
inductive Rise (xs : List (Option scope.Occurrence)) : graph.Node → Prop
  | top {n r} (read : xs[n.val]? = some (some r)) (free : r.parent = none) : Rise xs n
  | up {n m r} (read : xs[n.val]? = some (some r)) (above : r.parent = some m)
      (rest : Rise xs m) : Rise xs n

/-- Later levels keep the way up from an entered one. -/
def Stays (ls us : List scope.Level) : Prop :=
  ∀ (i : graph.Instance) l, ls[i.val]? = some l → l.ingress ≠ none →
    ∃ u, us[i.val]? = some u ∧ u.ingress ≠ none ∧ u.parent = l.parent

def Grows (xs ys : List (Option scope.Occurrence)) : Prop :=
  ∀ (n : graph.Node) r, xs[n.val]? = some (some r) → ys[n.val]? = some (some r)

theorem Chain.raise {ls j k i} (h : Chain ls j i) (le : j ≤ k) : Chain ls k i := by
  induction h generalizing k with
  | top read seen free =>
    obtain ⟨m,rfl⟩ : ∃ m, k = m + 1 := ⟨k-1,by omega⟩
    exact .top read seen free
  | up read seen above _ ih =>
    obtain ⟨m,rfl⟩ : ∃ m, k = m + 1 := ⟨k-1,by omega⟩
    exact .up read seen above (ih (by omega))

theorem Chain.stay {ls us k i} (h : Chain ls k i) (keep : Stays ls us) : Chain us k i := by
  induction h with
  | top read seen free =>
    obtain ⟨u,new,taken,same⟩ := keep _ _ read seen
    exact .top new taken (same.trans free)
  | up read seen above _ ih =>
    obtain ⟨u,new,taken,same⟩ := keep _ _ read seen
    exact .up new taken (same.trans above) ih

theorem Rise.grow {xs ys n} (h : Rise xs n) (keep : Grows xs ys) : Rise ys n := by
  induction h with
  | top read free => exact .top (keep _ _ read) free
  | up read above _ ih => exact .up (keep _ _ read) above ih

/-- What the builder has recorded so far. -/
structure Tracked (g : graph.Graph) (d : Diagram) (p : prelude.Prelude) (s : scope.Scopes) :
    Prop where
  rows : ∀ (i : Nat) l a, s.levels.val[i]? = some l → g.bodies.val[i]? = some a →
    a.kind = .Inferred → ∀ r ∈ l.written.val, Under d 300 (.Expr r.value)
  uses : ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, Under d 300 (.Expr n)
  order : ∀ i ∈ s.order.val, Under d 300 (.Body i)
  idle : ∀ l ∈ s.levels.val, l.ingress = none → l.parent = none
  entered : ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → l.ingress ≠ none →
    Chain s.levels.val 302 i
  outer : Chain s.levels.val 1 p.owner
  sites : ∀ (n : graph.Node) r, s.sites.val[n.val]? = some (some r) →
    Rise s.sites.val n ∧ Under d 300 (.Expr n)
  kept : ∀ i ∈ s.order.val, ∀ l, s.levels.val[i.val]? = some l →
    ∀ r ∈ l.written.val, Under d 300 (.Expr r.value)

/-- A waiting task starts at an inspected part. Its height and the levels
above it share the bound. -/
def Waits (d : Diagram) (s : scope.Scopes) : scope.Task → Prop
  | .Enter e => ∃ k j, Under d k (.Body e.body) ∧ k ≤ 300 ∧
      Chain s.levels.val j e.parent ∧ j + k ≤ 302
  | .Visit n r => ∃ k j, Under d k (.Expr n) ∧ k ≤ 300 ∧
      Chain s.levels.val j r.owner ∧ j + k ≤ 302 ∧ ∀ m, r.parent = some m → Rise s.sites.val m
  | .Children n r _ => ∃ k j, Under d k (.Expr n) ∧ k ≤ 300 ∧
      Chain s.levels.val j r.owner ∧ j + k ≤ 302 ∧ Rise s.sites.val n

variable {g : graph.Graph} {d : Diagram} {p : prelude.Prelude} {s t : scope.Scopes}
  {i : graph.Instance} {a : graph.Algorithm} {k j : Nat}

private theorem Waits.stay {x : scope.Task} (h : Waits d s x)
    (levels : Stays s.levels.val t.levels.val) (sites : Grows s.sites.val t.sites.val) :
    Waits d t x := by
  cases x with
  | Enter e =>
    obtain ⟨k,j,under,small,up,sum⟩ := h
    exact ⟨k,j,under,small,up.stay levels,sum⟩
  | Visit n r =>
    obtain ⟨k,j,under,small,up,sum,above⟩ := h
    exact ⟨k,j,under,small,up.stay levels,sum,fun m hit => (above m hit).grow sites⟩
  | Children n r i =>
    obtain ⟨k,j,under,small,up,sum,above⟩ := h
    exact ⟨k,j,under,small,up.stay levels,sum,above.grow sites⟩

private theorem numbered {owner : graph.Instance} {j xs rows}
    (run : Consecutive owner j xs rows) : ∀ r ∈ rows, r.value ∈ xs := by
  induction run with
  | endAt => simp
  | next _ ih =>
    intro r hit
    rcases List.mem_cons.mp hit with rfl | rest
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih r rest)

private theorem outputs (form : Layout g .Source d) (shape : Shape g) (h : Under d k (.Body i))
    (read : g.bodies.val[i.val]? = some a) {nodes} (rows : containsRows g a.output nodes) :
    ∀ n ∈ nodes, Under d (k-1) (.Expr n) := by
  have mem := List.mem_of_getElem? read
  obtain ⟨v,get,rfl⟩ := rows
  intro n hit
  by_cases family : a.kind = .Family
  · obtain ⟨z,zero,nil⟩ := shape.empty
    rw [(shape.direct a mem).1 family] at get
    cases Option.some.inj (get.symm.trans zero)
    simp [nil] at hit
  exact (h.output form read family (shape.direct a mem).2).entry form get hit

private theorem woven (form : Layout g .Source d) (shape : Shape g) {nodes ms j' k' rows}
    (w : Woven g i nodes ms j' k' rows) (own : ∀ n ∈ nodes, Under d k (.Expr n))
    (held : ∀ m ∈ ms, ∀ x, g.members.val[m.val]? = some x → Under d k (.Body x.body)) :
    ∀ r ∈ rows, Under d k (.Expr r.value) := by
  induction w with
  | nil => simp
  | skip _ _ _ _ ih => exact ih fun m hit => held m (List.mem_cons_of_mem _ hit)
  | holder get read _ rhs part _ ih =>
    intro r hit
    rcases List.mem_append.mp hit with front | rest
    · rcases List.mem_append.mp front with before | side
      · exact own _ (List.mem_of_mem_drop (List.mem_of_mem_take (numbered part r before)))
      obtain ⟨n,mem,rfl⟩ := List.mem_map.mp side
      exact (outputs form shape (held _ List.mem_cons_self _ get) read rhs n mem).raise
        (Nat.sub_le ..)
    exact ih (fun m mem => held m (List.mem_cons_of_mem _ mem)) r rest

private theorem written (form : Layout g .Source d) (shape : Shape g)
    (h : Under d k (.Body i)) {rows} (w : Ownership.Written g i rows) :
    ∀ r ∈ rows, Under d (k-1) (.Expr r.value) := by
  obtain ⟨a,nodes,j,left,right,read,output,weave,rest,rfl⟩ := w
  have own := outputs form shape h read output
  intro r hit
  rcases List.mem_append.mp hit with one | two
  · exact woven form shape weave own (fun m mem x get => h.member form read mem get) r one
  exact own _ (List.mem_of_mem_drop (numbered rest r two))

/-- The tasks of a new level. A clause keeps the parent of its family. -/
private theorem queued (form : Layout g .Source d) {e : scope.Entry}
    (h : Under d k (.Body e.body)) (small : k ≤ 300)
    (read : g.bodies.val[e.body.val]? = some a) {rows work}
    (inside : ∀ r ∈ rows, Under d (k-1) (.Expr r.value))
    (above : Chain t.levels.val j e.parent) (sum : j + k ≤ 302) {m : Nat}
    (own : Chain t.levels.val m e.body) (fits : m + (k-1) ≤ 302)
    (new : adopted g e rows a work) : ∀ x ∈ work, Waits d t x := by
  intro x hit
  unfold adopted at new
  split at new
  · rename_i kind
    obtain ⟨len,each⟩ := new
    obtain ⟨j,atX⟩ := List.mem_iff_getElem?.mp hit
    have low : j < a.arms.val.length := len ▸ (List.getElem?_eq_some_iff.mp atX).choose
    have cap := low.trans_le a.arms.property
    obtain ⟨w,rfl⟩ : ∃ w : Usize, w.val = j := ⟨Usize.ofNatCore j (by
      simp [Usize.max,Usize.numBits] at cap ⊢
      omega),rfl⟩
    cases Option.some.inj (atX.symm.trans (each w _ (List.getElem?_eq_getElem low)))
    exact ⟨_,_,h.arm form read kind (List.getElem_mem low),by omega,above,by omega⟩
  obtain ⟨targets,opens,rfl⟩ := new
  rcases List.mem_append.mp hit with front | row
  · rcases List.mem_append.mp front with head | prop
    · obtain ⟨n,mem,rfl⟩ := List.mem_map.mp head
      obtain ⟨v,get,rfl⟩ := opens
      exact ⟨_,_,(h.opens form read).entry form get mem,by omega,own,fits,by simp⟩
    obtain ⟨m',mem,made⟩ := List.mem_filterMap.mp prop
    obtain ⟨x',get,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨b,_,made⟩ := Option.bind_eq_some_iff.mp made
    split at made
    · cases made
    cases Option.some.inj made
    exact ⟨_,_,h.member form read mem get,by omega,own,fits⟩
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp row
  exact ⟨_,_,inside r mem,by omega,own,fits,by simp⟩

private theorem advance (form : Layout g .Source d) (shape : Shape g) {x ts u us}
    (old : Tracked g d p s) (due : ∀ y ∈ x :: ts, Waits d s y) (event : Event g p s ts x u us) :
    Tracked g d p u ∧ ∀ y ∈ us, Waits d u y := by
  have first := due x List.mem_cons_self
  have rest : ∀ y ∈ ts, Waits d s y := fun y hit => due y (List.mem_cons_of_mem _ hit)
  cases event with
  | shared => exact ⟨old,rest⟩
  | present => exact ⟨old,rest⟩
  | last => exact ⟨old,rest⟩
  | @openLevel e a l outer _ jobs slot _ registered =>
    obtain ⟨v,w,cs,_,_,levels,rows,work⟩ := registered.placed
    obtain ⟨k,j,under,small,above,sum⟩ := first
    have low := (List.getElem?_eq_some_iff.mp slot.level).choose
    have apart : (container s e).val ≠ e.body.val :=
      fun same => slot.separate (UScalar.eq_of_val_eq same.symm)
    have mine : u.levels.val[e.body.val]? = some (layer l e a p v w s.earlier outer u.order) := by
      rw [levels,List.getElem?_set_ne apart,List.getElem?_set_self low]
    have near : u.levels.val[(container s e).val]? = some {outer with children := cs} := by
      rw [levels,List.getElem?_set_self (by
        rw [List.length_set]
        exact (List.getElem?_eq_some_iff.mp slot.ancestor).choose)]
    have far : ∀ i : Nat, i ≠ e.body.val → i ≠ (container s e).val →
        u.levels.val[i]? = s.levels.val[i]? := by
      intro i one two
      rw [levels,List.getElem?_set_ne (Ne.symm two),List.getElem?_set_ne (Ne.symm one)]
    have keep : Stays s.levels.val u.levels.val := by
      intro i l' read seen
      by_cases one : i.val = e.body.val
      · rw [one,slot.level] at read
        cases Option.some.inj read
        exact (seen slot.unset).elim
      by_cases two : i.val = (container s e).val
      · rw [two,slot.ancestor] at read
        cases Option.some.inj read
        exact ⟨{outer with children := cs},by rw [two]; exact near,seen,rfl⟩
      exact ⟨l',by rw [far i.val one two,read],seen,rfl⟩
    have positive := (under.fields form slot.body).1
    have up : ∃ m, Chain u.levels.val m e.body ∧ m + (k-1) ≤ 302 := by
      cases module : a.module.isSome with
      | true =>
        exact ⟨2,.up mine (by simp [layer]) (by simp [layer,lexical,module])
          (old.outer.stay keep),by omega⟩
      | false =>
        exact ⟨j+1,.up mine (by simp [layer]) (by simp [layer,lexical,module])
          (above.stay keep),by omega⟩
    obtain ⟨m,own,fits⟩ := up
    have grown : Grows s.sites.val u.sites.val := by
      intro n r read
      rwa [registered.sites]
    refine ⟨⟨?_,?_,?_,?_,?_,old.outer.stay keep,?_,?_⟩,?_⟩
    · intro i l' b read atB kind r hit
      by_cases one : i = e.body.val
      · rw [one,mine] at read
        cases Option.some.inj read
        exact (written form shape under rows r hit).raise (by omega)
      by_cases two : i = (container s e).val
      · rw [two,near] at read
        cases Option.some.inj read
        exact old.rows _ outer b slot.ancestor (two ▸ atB) kind r hit
      rw [far i one two] at read
      exact old.rows i l' b read atB kind r hit
    · intro l' mem n hit
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
        · exact old.uses l' mem n hit
        exact old.uses l (List.mem_of_getElem? slot.level) n hit
      exact old.uses outer (List.mem_of_getElem? slot.ancestor) n hit
    · intro i hit
      rw [registered.order] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact old.order i hit
      cases List.mem_singleton.mp hit
      exact under.raise small
    · intro l' mem none
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
        · exact old.idle l' mem none
        cases none
      exact old.idle outer (List.mem_of_getElem? slot.ancestor) none
    · intro i l' read seen
      by_cases one : i.val = e.body.val
      · obtain rfl : i = e.body := UScalar.eq_of_val_eq one
        exact own.raise (by omega)
      by_cases two : i.val = (container s e).val
      · obtain rfl : i = container s e := UScalar.eq_of_val_eq two
        rw [near] at read
        cases Option.some.inj read
        exact (old.entered _ outer slot.ancestor seen).stay keep
      rw [far i.val one two] at read
      exact (old.entered i l' read seen).stay keep
    · intro n r read
      rw [registered.sites] at read ⊢
      exact old.sites n r read
    · intro i hit l' read r mem
      by_cases one : i.val = e.body.val
      · rw [one,mine] at read
        cases Option.some.inj read
        exact (written form shape under rows r mem).raise (by omega)
      have hit : i ∈ s.order.val := by
        rw [registered.order] at hit
        rcases List.mem_append.mp hit with hit | hit
        · exact hit
        cases List.mem_singleton.mp hit
        exact (one rfl).elim
      by_cases two : i.val = (container s e).val
      · rw [two,near] at read
        cases Option.some.inj read
        exact old.kept i hit outer (by rw [two]; exact slot.ancestor) r mem
      rw [far i.val one two] at read
      exact old.kept i hit l' read r mem
    intro y hit
    rcases List.mem_append.mp hit with new | hit
    · exact queued form under small slot.body (written form shape under rows) (above.stay keep)
        sum own fits work y new
    exact (rest y hit).stay keep grown
  | @occurrence n e l r _ next read free here bound record =>
    obtain ⟨v,added,levels⟩ := record.levels
    obtain ⟨k,j,under,small,above,sum,risen⟩ := first
    have low := (List.getElem?_eq_some_iff.mp here).choose
    have room := (List.getElem?_eq_some_iff.mp free).choose
    have keep : Stays s.levels.val u.levels.val := by
      intro i l' read seen
      by_cases same : r.owner.val = i.val
      · rw [← same,here] at read
        cases Option.some.inj read
        exact ⟨{l with occurrences := v},by rw [levels,← same,List.getElem?_set_self low],seen,rfl⟩
      exact ⟨l',by rw [levels,List.getElem?_set_ne same,read],seen,rfl⟩
    have grown : Grows s.sites.val u.sites.val := by
      intro m r' read
      by_cases same : n.val = m.val
      · rw [← same,free] at read
        cases read
      rw [record.sites,List.getElem?_set_ne same,read]
    have mine : u.sites.val[n.val]? = some (some r) := by
      rw [record.sites,List.getElem?_set_self room]
    have top : Rise u.sites.val n := by
      cases parent : r.parent with
      | none => exact .top mine parent
      | some m => exact .up mine parent ((risen m parent).grow grown)
    refine ⟨⟨?_,?_,?_,?_,?_,old.outer.stay keep,?_,?_⟩,?_⟩
    · intro i l' b read atB kind w hit
      rw [levels] at read
      by_cases same : r.owner.val = i
      · subst same
        rw [List.getElem?_set_self low] at read
        cases Option.some.inj read
        exact old.rows _ l b here atB kind w hit
      rw [List.getElem?_set_ne same] at read
      exact old.rows i l' b read atB kind w hit
    · intro l' mem m hit
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact old.uses l' mem m hit
      change m ∈ v.val at hit
      rw [added] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact old.uses l (List.mem_of_getElem? here) m hit
      cases List.mem_singleton.mp hit
      exact under.raise small
    · rw [record.order]
      exact old.order
    · intro l' mem none
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact old.idle l' mem none
      exact old.idle l (List.mem_of_getElem? here) none
    · intro i l' read seen
      rw [levels] at read
      by_cases same : r.owner.val = i.val
      · obtain rfl : r.owner = i := UScalar.eq_of_val_eq same
        rw [List.getElem?_set_self low] at read
        cases Option.some.inj read
        exact (old.entered _ l here seen).stay keep
      rw [List.getElem?_set_ne same] at read
      exact (old.entered i l' read seen).stay keep
    · intro m r' read
      by_cases same : n.val = m.val
      · obtain rfl : n = m := UScalar.eq_of_val_eq same
        exact ⟨top,under.raise small⟩
      rw [record.sites,List.getElem?_set_ne same] at read
      exact ⟨(old.sites m r' read).1.grow grown,(old.sites m r' read).2⟩
    · intro i hit l' read w mem
      rw [record.order] at hit
      rw [levels] at read
      by_cases same : r.owner.val = i.val
      · rw [← same,List.getElem?_set_self low] at read
        cases Option.some.inj read
        exact old.kept i hit l (by rw [← same]; exact here) w mem
      rw [List.getElem?_set_ne same] at read
      exact old.kept i hit l' read w mem
    intro y hit
    rcases List.mem_cons.mp hit with rfl | hit
    · unfold continues at bound
      split at bound
      · rename_i b term
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp bound
        have next := under.block form read term
        unfold below
        split
        · exact ⟨k,1,next,small,old.outer.stay keep,by omega⟩
        exact ⟨k,j,next,small,above.stay keep,sum⟩
      cases Option.some.inj bound
      exact ⟨k,j,under,small,above.stay keep,sum,top⟩
    exact (rest y hit).stay keep grown
  | @child n e xs x pos r w w' read order index _ =>
    refine ⟨old,?_⟩
    obtain ⟨k,j,under,small,above,sum,risen⟩ := first
    have next := under.child form read order (List.mem_of_getElem? index)
    intro y hit
    rcases List.mem_cons.mp hit with rfl | hit
    · refine ⟨k,j,?_,small,above,sum,?_⟩
      · cases pos <;> exact next
      intro m hit
      cases Option.some.inj hit
      exact risen
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨k,j,under,small,above,sum,risen⟩
    exact rest y hit

private theorem trace (form : Layout g .Source d) (shape : Shape g) {xs ts}
    (start : Tracked g d p s) (due : ∀ y ∈ xs, Waits d s y) (path : Prefix g p s xs t ts) :
    Tracked g d p t ∧ ∀ y ∈ ts, Waits d t y := by
  induction path with
  | refl => exact ⟨start,due⟩
  | next _ event ih => exact advance form shape ih.1 ih.2 event

private theorem begun {base math} (outer : Outer g p base math)
    (start : Initial s g p base math) (left : base.kind ≠ .Inferred)
    (right : math.kind ≠ .Inferred) : Tracked g d p s := by
  obtain ⟨l,u,v,blank,free,unset,none,_,levels⟩ := start.levels
  have bound := (List.getElem?_eq_some_iff.mp outer.bindings.1).choose
  have offset := (List.getElem?_eq_some_iff.mp outer.module.1).choose
  have ne : p.math.val ≠ p.owner.val := fun h => outer.separate (UScalar.eq_of_val_eq h.symm)
  have root : s.levels.val[p.owner.val]? = some {l with
      parent := .none, ingress := some .Prelude, signature := 0#usize, written := u} := by
    rw [levels,List.getElem?_set_ne ne,List.getElem?_set_self (by simpa using bound)]
  have module : s.levels.val[p.math.val]? = some {l with
      parent := some p.owner, ingress := some .Math, signature := 0#usize, written := v} := by
    rw [levels,List.getElem?_set_self (by simpa using offset)]
  have top (k) : Chain s.levels.val (k+1) p.owner := .top root (by simp) rfl
  have cases' : ∀ l' ∈ s.levels.val, l' = l ∨
      s.levels.val[p.owner.val]? = some l' ∨ s.levels.val[p.math.val]? = some l' := by
    intro l' mem
    have old := mem
    rw [levels] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact .inl (List.eq_of_mem_replicate mem)
      exact .inr (.inl root)
    exact .inr (.inr module)
  refine ⟨?_,?_,by simp [start.order],?_,?_,top 0,?_,by simp [start.order]⟩
  · intro i l' a read atA kind r hit
    by_cases two : p.math.val = i
    · subst two
      cases Option.some.inj (atA.symm.trans outer.module.1)
      exact (right kind).elim
    by_cases one : p.owner.val = i
    · subst one
      cases Option.some.inj (atA.symm.trans outer.bindings.1)
      exact (left kind).elim
    rw [levels,List.getElem?_set_ne two,List.getElem?_set_ne one] at read
    cases List.eq_of_mem_replicate (List.mem_of_getElem? read)
    simp [blank] at hit
  · intro l' mem n hit
    rcases cases' l' mem with rfl | read | read
    · simp [none] at hit
    · cases Option.some.inj (root.symm.trans read)
      simp [none] at hit
    cases Option.some.inj (module.symm.trans read)
    simp [none] at hit
  · intro l' mem blank
    rcases cases' l' mem with rfl | read | read
    · exact free
    · cases Option.some.inj (root.symm.trans read)
      rfl
    cases Option.some.inj (module.symm.trans read)
    cases blank
  · intro i l' read seen
    by_cases two : p.math.val = i.val
    · obtain rfl : p.math = i := UScalar.eq_of_val_eq two
      exact .up module (by simp) rfl (top 300)
    by_cases one : p.owner.val = i.val
    · obtain rfl : p.owner = i := UScalar.eq_of_val_eq one
      exact top 301
    rw [levels,List.getElem?_set_ne two,List.getElem?_set_ne one] at read
    cases List.eq_of_mem_replicate (List.mem_of_getElem? read)
    exact (seen unset).elim
  intro n r read
  rw [start.sites] at read
  cases List.eq_of_mem_replicate (List.mem_of_getElem? read)

/-- The finished walk of the scope builder. -/
theorem tracked {entry} (shape : Shape g)
    (outside : ∀ b, g.bodies.val[p.owner.val]? = some b ∨ g.bodies.val[p.math.val]? = some b →
      b.kind ≠ .Inferred) (source : Completion.ScopeOrigins g p entry s)
    (form : Layout g .Source d) (walk : ∀ i, entry = some i → Under d 300 (.Body i)) :
    ∃ last : scope.Scopes, Tracked g d p last ∧ s.sites = last.sites ∧ s.order = last.order ∧
      List.Forall₂ (fun old now : scope.Level => now.parent = old.parent ∧
        now.ingress = old.ingress ∧ now.written = old.written ∧ now.occurrences = old.occurrences)
          last.levels.val s.levels.val := by
  obtain ⟨base,math,first,last,outer,start,_,_,_,history,_,_,_,_,sites,order,_,flags⟩ := source
  have before : Tracked g d p first := begun outer start
    (outside _ (.inl outer.bindings.1)) (outside _ (.inr outer.module.1))
  refine ⟨last,?_,sites,order,flags.imp fun _ _ eq => by rw [eq]; exact ⟨rfl,rfl,rfl,rfl⟩⟩
  cases entry with
  | none =>
    change last = first at history
    rw [history]
    exact before
  | some i =>
    obtain ⟨a,_,path⟩ := history
    refine (trace form shape before ?_ path).1
    intro y hit
    cases List.mem_singleton.mp hit
    exact ⟨300,1,walk i rfl,le_rfl,before.outer,by omega⟩

end RustM4.Configured.SourceScheduledSettlement
