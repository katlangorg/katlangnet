import Proofs.M4.PreludeOrigin
import Proofs.M4.ScopeTally
import Proofs.M4.SourceScheduledTablesChains
import Proofs.M4.SourceScheduledTablesNames

/-! Follow the scope builder from the root. Every task enters or visits an
inspected part, so every row written into a level is inspected as well.
The rows of a deconstruction reach its owner through the holder's body.
Later inspection of the levels changes neither rows nor occurrences. -/

namespace RustM4.Configured.SourceScheduledTables

open Aeneas.Std katlang_kernel Ownership Structural

/-- The source facts needed to read any written output row. -/
structure Shape (g : graph.Graph) : Prop where
  empty : containsRows g 0#usize []
  direct : ∀ a ∈ g.bodies.val, Direct a

/-- Only the first field depends on the inspection. An outer namespace has
no inferred body, so its unspecified rows are not claimed. -/
structure Traced (g : graph.Graph) (R : graph.Node → Prop) (s : scope.Scopes) : Prop where
  rows : ∀ (i : Nat) l a, s.levels.val[i]? = some l → g.bodies.val[i]? = some a →
    a.kind = .Inferred → ∀ r ∈ l.written.val, R r.value
  uses : ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, n.val < g.nodes.val.length
  order : ∀ i ∈ s.order.val, i.val < g.bodies.val.length

/-- The next task starts at an inspected part. -/
def Due (d : Diagram) : scope.Task → Prop
  | .Enter e => Reach d (.Body e.body)
  | .Visit n _ => Reach d (.Expr n)
  | .Children n _ _ => Reach d (.Expr n)

variable {g : graph.Graph} {q : Structural.Profile} {d : Diagram} {p : prelude.Prelude}
  {s t : scope.Scopes} {i : graph.Instance} {a : graph.Algorithm}

private theorem numbered {owner : graph.Instance} {j xs rows}
    (run : Consecutive owner j xs rows) : ∀ r ∈ rows, r.value ∈ xs := by
  induction run with
  | endAt => simp
  | next _ ih =>
    intro r hit
    rcases List.mem_cons.mp hit with rfl | rest
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih r rest)

/-- A family names the empty row list, so its kind does not matter here. -/
private theorem outputs (form : Layout g q d) (shape : Shape g) (h : Reach d (.Body i))
    (read : g.bodies.val[i.val]? = some a) {nodes} (rows : containsRows g a.output nodes) :
    ∀ n ∈ nodes, Reach d (.Expr n) := by
  have mem := List.mem_of_getElem? read
  obtain ⟨v,get,rfl⟩ := rows
  intro n hit
  by_cases family : a.kind = .Family
  · obtain ⟨z,zero,nil⟩ := shape.empty
    rw [(shape.direct a mem).1 family] at get
    cases Option.some.inj (get.symm.trans zero)
    simp [nil] at hit
  exact (h.output form read family (shape.direct a mem).2).entry form get hit

private theorem woven (form : Layout g q d) (shape : Shape g) {nodes ms j k rows}
    (w : Woven g i nodes ms j k rows) (own : ∀ n ∈ nodes, Reach d (.Expr n))
    (held : ∀ m ∈ ms, ∀ x, g.members.val[m.val]? = some x → Reach d (.Body x.body)) :
    ∀ r ∈ rows, Reach d (.Expr r.value) := by
  induction w with
  | nil => simp
  | skip _ _ _ _ ih => exact ih fun m hit => held m (List.mem_cons_of_mem _ hit)
  | holder get read _ rhs part _ ih =>
    intro r hit
    rcases List.mem_append.mp hit with front | rest
    · rcases List.mem_append.mp front with before | side
      · exact own _ (List.mem_of_mem_drop (List.mem_of_mem_take (numbered part r before)))
      obtain ⟨n,mem,rfl⟩ := List.mem_map.mp side
      exact outputs form shape (held _ List.mem_cons_self _ get) read rhs n mem
    exact ih (fun m mem => held m (List.mem_cons_of_mem _ mem)) r rest

private theorem written (form : Layout g q d) (shape : Shape g) (h : Reach d (.Body i)) {rows}
    (w : Written g i rows) : ∀ r ∈ rows, Reach d (.Expr r.value) := by
  obtain ⟨a,nodes,j,left,right,read,output,weave,rest,rfl⟩ := w
  have own := outputs form shape h read output
  intro r hit
  rcases List.mem_append.mp hit with one | two
  · exact woven form shape weave own (fun m mem x get => h.member form read mem get) r one
  exact own _ (List.mem_of_mem_drop (numbered rest r two))

private theorem queued (form : Layout g q d) {e : scope.Entry} (h : Reach d (.Body e.body))
    (read : g.bodies.val[e.body.val]? = some a) {rows work}
    (inside : ∀ r ∈ rows, Reach d (.Expr r.value)) (new : adopted g e rows a work) :
    ∀ x ∈ work, Due d x := by
  intro x hit
  unfold adopted at new
  split at new
  · rename_i kind
    obtain ⟨len,each⟩ := new
    obtain ⟨j,atX⟩ := List.mem_iff_getElem?.mp hit
    have low : j < a.arms.val.length := len ▸ (List.getElem?_eq_some_iff.mp atX).choose
    have cap := low.trans_le a.arms.property
    obtain ⟨k,rfl⟩ : ∃ k : Usize, k.val = j := ⟨Usize.ofNatCore j (by
      simp [Usize.max,Usize.numBits] at cap ⊢
      omega),rfl⟩
    cases Option.some.inj (atX.symm.trans (each k _ (List.getElem?_eq_getElem low)))
    exact h.arm form read kind (List.getElem_mem low)
  obtain ⟨targets,opens,rfl⟩ := new
  rcases List.mem_append.mp hit with front | row
  · rcases List.mem_append.mp front with head | prop
    · obtain ⟨n,mem,rfl⟩ := List.mem_map.mp head
      obtain ⟨v,get,rfl⟩ := opens
      exact (h.opens form read).entry form get mem
    obtain ⟨m,mem,made⟩ := List.mem_filterMap.mp prop
    obtain ⟨x',get,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨b,_,made⟩ := Option.bind_eq_some_iff.mp made
    split at made
    · cases made
    cases Option.some.inj made
    exact h.member form read mem get
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp row
  exact inside r mem

private theorem advance (form : Layout g q d) (shape : Shape g) {x ts u us}
    (old : Traced g (fun n => Reach d (.Expr n)) s) (due : ∀ y ∈ x :: ts, Due d y)
    (event : Event g p s ts x u us) :
    Traced g (fun n => Reach d (.Expr n)) u ∧ ∀ y ∈ us, Due d y := by
  have first := due x List.mem_cons_self
  have rest : ∀ y ∈ ts, Due d y := fun y hit => due y (List.mem_cons_of_mem _ hit)
  cases event with
  | shared => exact ⟨old,rest⟩
  | present => exact ⟨old,rest⟩
  | last => exact ⟨old,rest⟩
  | @openLevel e a l outer _ jobs slot _ registered =>
    obtain ⟨v,k,cs,_,_,levels,rows,work⟩ := registered.placed
    have inside := written form shape first rows
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro i l' b atL atB kind r hit
      rw [levels] at atL
      by_cases outside : (container s e).val = i
      · subst outside
        have low := (List.getElem?_eq_some_iff.mp atL).choose
        rw [List.length_set] at low
        rw [List.getElem?_set_self low] at atL
        cases Option.some.inj atL
        exact old.rows _ outer b slot.ancestor atB kind r hit
      rw [List.getElem?_set_ne outside] at atL
      by_cases entered : e.body.val = i
      · subst entered
        have low := (List.getElem?_eq_some_iff.mp slot.level).choose
        rw [List.getElem?_set_self low] at atL
        cases Option.some.inj atL
        exact inside r hit
      rw [List.getElem?_set_ne entered] at atL
      exact old.rows i l' b atL atB kind r hit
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
      exact (List.getElem?_eq_some_iff.mp slot.body).choose
    intro y hit
    rcases List.mem_append.mp hit with new | hit
    · exact queued form first slot.body inside work y new
    exact rest y hit
  | @occurrence n e l r _ next read _ here bound record =>
    obtain ⟨v,added,levels⟩ := record.levels
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro i l' b atL atB kind w hit
      rw [levels] at atL
      by_cases same : r.owner.val = i
      · subst same
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).choose] at atL
        cases Option.some.inj atL
        exact old.rows _ l b here atB kind w hit
      rw [List.getElem?_set_ne same] at atL
      exact old.rows i l' b atL atB kind w hit
    · intro l' mem m hit
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact old.uses l' mem m hit
      change m ∈ v.val at hit
      rw [added] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact old.uses l (List.mem_of_getElem? here) m hit
      cases List.mem_singleton.mp hit
      exact (List.getElem?_eq_some_iff.mp read).choose
    · rw [record.order]
      exact old.order
    intro y hit
    rcases List.mem_cons.mp hit with rfl | hit
    · unfold continues at bound
      split at bound
      · rename_i b term
        obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp bound
        have next := first.block form read term
        unfold below
        split <;> exact next
      cases Option.some.inj bound
      exact first
    exact rest y hit
  | @child n e xs x pos r j k read order index _ =>
    refine ⟨old,?_⟩
    have next := first.child form read order (List.mem_of_getElem? index)
    intro y hit
    rcases List.mem_cons.mp hit with rfl | hit
    · cases pos <;> exact next
    rcases List.mem_cons.mp hit with rfl | hit
    · exact first
    exact rest y hit

private theorem trace (form : Layout g q d) (shape : Shape g) {xs ts}
    (start : Traced g (fun n => Reach d (.Expr n)) s) (due : ∀ y ∈ xs, Due d y)
    (path : Prefix g p s xs t ts) :
    Traced g (fun n => Reach d (.Expr n)) t ∧ ∀ y ∈ ts, Due d y := by
  induction path with
  | refl => exact ⟨start,due⟩
  | next _ event ih => exact advance form shape ih.1 ih.2 event

private theorem begun {base math R} (outer : Outer g p base math) (start : Initial s g p base math)
    (left : base.kind ≠ .Inferred) (right : math.kind ≠ .Inferred) : Traced g R s := by
  obtain ⟨l,u,v,blank,_,_,free,_,levels⟩ := start.levels
  refine ⟨?_,?_,by simp [start.order]⟩
  · intro i l' a atL atA kind r hit
    rw [levels] at atL
    by_cases second : p.math.val = i
    · subst second
      cases Option.some.inj (atA.symm.trans outer.module.1)
      exact (right kind).elim
    rw [List.getElem?_set_ne second] at atL
    by_cases first : p.owner.val = i
    · subst first
      cases Option.some.inj (atA.symm.trans outer.bindings.1)
      exact (left kind).elim
    rw [List.getElem?_set_ne first] at atL
    cases List.eq_of_mem_replicate (List.mem_of_getElem? atL)
    simp [blank] at hit
  intro l' mem n hit
  rw [levels] at mem
  have none : l'.occurrences.val = [] := by
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · cases List.eq_of_mem_replicate mem
        exact free
      exact free
    exact free
  simp [none] at hit

private theorem unflagged {xs ys} (same : List.Forall₂ (fun old now : scope.Level =>
    now = {old with
      reaches := now.reaches
      opens_module := now.opens_module
      fixed_list := now.fixed_list}) xs ys) :
    ∀ (i : Nat) now, ys[i]? = some now → ∃ old, xs[i]? = some old ∧
      now.written = old.written ∧ now.occurrences = old.occurrences := by
  induction same with
  | nil => simp
  | @cons old now _ _ eq _ ih =>
    intro i l read
    cases i with
    | zero =>
      cases Option.some.inj read
      exact ⟨old,rfl,by rw [eq],by rw [eq]⟩
    | succ i => exact ih i l read

/-- Rows, occurrences and enrolled bodies of a finished scope table. -/
theorem traced {entry} (shape : Shape g)
    (outside : ∀ b, g.bodies.val[p.owner.val]? = some b ∨ g.bodies.val[p.math.val]? = some b →
      b.kind ≠ .Inferred) (source : Completion.ScopeOrigins g p entry s)
    (walk : ∀ i, entry = some i → ∃ q d, Layout g q d ∧ Reach d (.Body i)) :
    Traced g (Plain g) s := by
  obtain ⟨base,math,first,last,outer,start,_,_,_,history,_,_,_,_,_,order,_,flags⟩ := source
  have before (R) : Traced g R first := begun outer start
    (outside _ (.inl outer.bindings.1)) (outside _ (.inr outer.module.1))
  have done : Traced g (Plain g) last := by
    cases entry with
    | none =>
      change last = first at history
      rw [history]
      exact before _
    | some i =>
      obtain ⟨a,_,path⟩ := history
      obtain ⟨q,d,form,reach⟩ := walk i rfl
      have run := (trace form shape (before _) (by
        intro y hit
        cases List.mem_singleton.mp hit
        exact reach) path).1
      exact ⟨fun i l a atL atA kind r hit => (run.rows i l a atL atA kind r hit).plain form,
        run.uses,run.order⟩
  refine ⟨?_,?_,by rw [order]; exact done.order⟩
  · intro i l a atL atA kind r hit
    obtain ⟨old,read,rows,_⟩ := unflagged flags i l atL
    exact done.rows i old a read atA kind r (rows ▸ hit)
  intro l mem n hit
  obtain ⟨i,atL⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨old,read,_,uses⟩ := unflagged flags i l atL
  exact done.uses old (List.mem_of_getElem? read) n (uses ▸ hit)

/-- The scope builder records every expression at most once. -/
theorem visited {entry} (source : Completion.ScopeOrigins g p entry s) :
    total occurrences s.levels.val ≤ g.nodes.val.length := by
  obtain ⟨_,_,first,last,_,start,_,_,_,history,_,_,_,_,_,_,_,flags⟩ := source
  have census : Census g last := by
    cases entry with
    | none =>
      change last = first at history
      rw [history]
      exact start.census
    | some i =>
      obtain ⟨_,_,path⟩ := history
      exact path.census start.census
  have same : s.levels.val.map occurrences = last.levels.val.map occurrences := by
    generalize s.levels.val = now, last.levels.val = old at flags
    induction flags with
    | nil => rfl
    | cons eq _ ih =>
      rw [List.map_cons,List.map_cons,ih,eq]
      rfl
  have bound := census.visits
  unfold total at bound ⊢
  rw [same]
  omega

end RustM4.Configured.SourceScheduledTables
