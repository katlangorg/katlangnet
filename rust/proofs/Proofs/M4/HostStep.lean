import Proofs.M4.SavedRegion
import Proofs.M4.HeadTotal
import Proofs.M4.AllChildren

/-! One step of the validation walk: entering a part, and moving on to its
next child. The number of the context stands for the context of the rules,
and the label for the name of the nearest property. -/

namespace RustM4.HostRules

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Finishes Surveyed Marked)

abbrev Point := admission.validation.Frame
abbrev Job := admission.validation.Task

/-- The order and free-name table have already been constructed on this graph. -/
structure World (g : graph.Graph) (d : Network) (root : Part) (s : admission.order.Order)
    (keep : graph.Instance → Bool) (R : Regions.Store) (w : Nat) : Prop where
  table : Table g d
  here : root ∈ d.nodes
  survey : Surveyed g d root s
  marks : ∀ i, keep i = true ↔ Entry s.active i 0#usize ()
  stock : Stocked g w
  storage : Regions.Storage g d root R s.after.val
  names : ∀ q, Reached d root q → ∀ n, Regions.Free R q n ↔ Regions.External g d n q
  reach : Reach g keep (Regions.OpenAt d root) (Regions.Incoming g R)

inductive Tagged (g : graph.Graph) : Option graph.Member → Option graph.Name → Prop where
  | none : Tagged g none none
  | some {m v} : g.members.val[m.val]? = some v → Tagged g (some m) (some v.name)

structure Live (g : graph.Graph) (keep : graph.Instance → Bool) (R : Regions.Store)
    (v : Validation) : Prop where
  contexts : Contexts v.chains
  capacity : v.chains.slots.val.length ≤ v.clock.storage.val
  known : ∃ rows, Known g keep v.chains.slots.val v.chains.known rows ∧
    rows.length ≤ v.clock.storage.val
  heads : ∃ rows, Kept g v.heads rows
  memo : Memo v.visited v.clock
  regions : v.regions = R
  calm : v.error = none
  clean : v.clock.failure = none
  charged : Account g v.clock

variable {g : graph.Graph} {d : Network} {root : Part} {s : admission.order.Order}
  {keep : graph.Instance → Bool} {R : Regions.Store} {w : Nat} {v : Validation}
  {i : graph.Instance} {p : Path} {n : Option graph.Name} {rest : List Job} {k : Usize}

theorem Live.todo (h : Live g keep R v) (t : walk.Pending Job) :
    Live g keep R {v with todo := t} :=
  ⟨h.contexts,h.capacity,h.known,h.heads,h.memo,h.regions,h.calm,h.clean,h.charged⟩

theorem Live.advance (h : Live g keep R v) {m : Meter} {t : catalog.Catalog}
    (adv : Advances v.clock m) (ok : m.failure = none) (memo : Memo t m) :
    Live g keep R {v with visited := t,clock := m} := by
  obtain ⟨rows,known,size⟩ := h.known
  exact ⟨h.contexts,h.capacity.trans adv.size,⟨rows,known,size.trans adv.size⟩,h.heads,memo,
    h.regions,h.calm,ok,adv.charge h.charged⟩

theorem Live.extend (h : Live g keep R v) {c : Chains} {m : Meter}
    (ctx : Contexts c) (grow : Grows v.chains c) (adv : Advances v.clock m)
    (cap : c.slots.val.length ≤ m.storage.val) (ok : m.failure = none) :
    Live g keep R {v with chains := c,clock := m} := by
  obtain ⟨rows,known,size⟩ := h.known
  obtain ⟨more,eq⟩ := grow.slots
  refine ⟨ctx,cap,⟨rows,?_,size.trans adv.size⟩,h.heads,h.memo.grow adv,h.regions,h.calm,ok,adv.charge h.charged⟩
  change Known g keep c.slots.val c.known rows
  rw [eq,grow.known]
  exact known.grow

theorem surveyed_nodes (table : Table g d) (here : root ∈ d.nodes) (sv : Surveyed g d root s) :
    s.after.val ⊆ d.nodes := by
  have stay : ∀ x, Reached d root x → x ∈ d.nodes := by
    intro x hit
    induction hit with
    | here => exact here
    | next _ step ih =>
      obtain ⟨e,edge,rfl⟩ := List.mem_map.mp step
      exact table.closed _ ih e edge
  exact fun x mem => stay x ((sv.reached x).mp mem)

theorem World.nodes (wd : World g d root s keep R w) : s.after.val ⊆ d.nodes :=
  surveyed_nodes wd.table wd.here wd.survey

theorem World.after (wd : World g d root s keep R w) {f : Frame} (seen : Seen g keep root f) :
    f.part ∈ s.after.val := (wd.survey.reached _).mpr (seen.reached wd.table wd.here).1

theorem World.field (wd : World g d root s keep R w) :
    Field g s keep (Occurs g keep root) :=
  HostRules.field wd.table wd.here wd.survey wd.marks

theorem algorithm_at {here : graph.Instance → Path → Prop} {xs : List Part}
    (readers : ∀ q ∈ d.nodes, Children g true q (d.children q))
    (stock : Stocked g w) (fin : Finishes d xs) (inside : xs ⊆ d.nodes)
    (mem : preflight.Part.Body i ∈ xs) (field : Field g s keep here)
    {x : Point} (at' : here i p)
    (tag : Tagged g x.label n) (code : Coded v.chains.slots.val x.context (outside g i p))
    (live : Live g keep R v) :
    ∃ out c h t, admission.validation.Validation.algorithm v g s i x =
        .ok (out,{v with chains := c,heads := h,clock := t}) ∧
      Contexts c ∧ (∃ more, c.slots.val = v.chains.slots.val ++ more) ∧
      c.slots.val.length ≤ t.storage.val ∧ Account g t ∧
      (t.failure = none → Breaks g keep i p n out ∧
        Live g keep R {v with chains := c,heads := h,clock := t}) := by
  obtain ⟨rows,known,space⟩ := live.known
  obtain ⟨old,kept⟩ := live.heads
  obtain ⟨o,h,new,run,kept',one,two⟩ :=
    heads_check_of_children (d := d) (n := n) (p := p) (keep := keep) readers stock fin inside mem kept
  obtain ⟨part,context,label,index⟩ := x
  simp only at tag code
  obtain ⟨a,stored⟩ := field.stored at'
  have read : graph.Graph.body g i = .ok a := (Admit.body_iff ..).mpr stored
  obtain ⟨_,m,bill,adv,_,_⟩ := charged v.clock (alloc.vec.Vec.len a.arms)
  obtain ⟨out,c,t,rows',go,checked⟩ := check field live.contexts known at' code
    (live.capacity.trans adv.size) (space.trans adv.size)
  have eq : admission.validation.Validation.algorithm v g s i ⟨part,context,label,index⟩ =
      if o.isSome then .ok (o,{v with heads := h,clock := m})
      else .ok (out,{v with chains := c,heads := h,clock := t}) := by
    cases tag with
    | none =>
      rw [admission.validation.Validation.algorithm]
      simp only [bind_ok,read,bill,uncurry_apply_pair,run]
      cases o <;> simp [core.option.Option.is_some,go]
    | some get =>
      rw [admission.validation.Validation.algorithm]
      simp only [(Admit.property_iff ..).mpr get,bind_ok,read,bill,uncurry_apply_pair,run]
      cases o <;> simp [core.option.Option.is_some,go]
  rw [eq]
  cases o with
  | some bad =>
    have free : target g i = none := by
      by_contra has
      exact nomatch two has
    exact ⟨some bad,v.chains,h,m,by simp,live.contexts,⟨[],by simp⟩,
      live.capacity.trans adv.size,adv.charge live.charged,fun ok => ⟨one free,live.contexts,live.capacity.trans adv.size,
        ⟨rows,known,space.trans adv.size⟩,⟨new,kept'⟩,live.memo.grow adv,live.regions,live.calm,ok,adv.charge live.charged⟩⟩
  | none =>
    refine ⟨out,c,h,t,by simp,checked.contexts,checked.slots,checked.capacity,
      (adv.trans checked.bills).charge live.charged,fun ok => ?_⟩
    obtain ⟨cert,free,bound⟩ := checked.proved ok
    refine ⟨?_,checked.contexts,checked.capacity,⟨rows',cert,checked.space⟩,⟨new,kept'⟩,
      live.memo.grow (adv.trans checked.bills),live.regions,live.calm,ok,
      (adv.trans checked.bills).charge live.charged⟩
    by_cases tar : target g i = none
    · rw [free tar]
      exact one tar
    · exact bound tar n

theorem algorithm (wd : World g d root s keep R w) {x : Point} (at' : Occurs g keep root i p)
    (tag : Tagged g x.label n) (code : Coded v.chains.slots.val x.context (outside g i p))
    (live : Live g keep R v) :
    ∃ out c h t, admission.validation.Validation.algorithm v g s i x =
        .ok (out,{v with chains := c,heads := h,clock := t}) ∧
      Contexts c ∧ (∃ more, c.slots.val = v.chains.slots.val ++ more) ∧
      c.slots.val.length ≤ t.storage.val ∧ Account g t ∧
      (t.failure = none → Breaks g keep i p n out ∧
        Live g keep R {v with chains := c,heads := h,clock := t}) := by
  have mem : preflight.Part.Body i ∈ s.after.val := by
    obtain ⟨_,seen⟩ := at'
    exact wd.after seen
  exact algorithm_at (d := d) wd.table.read wd.stock wd.survey.finished wd.nodes mem
    wd.field at' tag code live

/-- The names of the properties of a part that declares some. -/
def Owner (g : graph.Graph) (q : Part) (names : List graph.Name) : Prop :=
  match q with
  | .Body i => ∃ a, body g i = some a ∧ Names g a names
  | .Level x => ∃ v a, g.levels.val[x.val]? = some v ∧ body g v.view = some a ∧ Names g a names
  | _ => names = []

/-- The name that a child inherits or gets. -/
def titled (names : List graph.Name) (n : Option graph.Name) (e : Part) (k : Nat) :
    Option graph.Name :=
  match e, k with
  | .Body _, .succ k => (names[k]?).or n
  | _, _ => n

theorem below_get {names : List graph.Name} {arcs : List Arc} {j : Nat} {e : Arc}
    (edge : arcs[j]? = some e) :
    (below p names n arcs)[j]? = some ⟨e.part,p,titled names n e.part j⟩ := by
  simp only [below,List.getElem?_mapIdx,edge,Option.map_some]
  congr 1

theorem named_get {a : graph.Algorithm} {names : List graph.Name} (named : Names g a names)
    {label : Option graph.Member} (tag : Tagged g label n) (j : Nat) :
    Tagged g ((a.properties.val[j]?).or label) ((names[j]?).or n) := by
  unfold Names at named
  generalize a.properties.val = ms at named
  induction named generalizing j with
  | nil => simpa using tag
  | cons one _ ih =>
    cases j with
    | zero =>
      obtain ⟨p,get,rfl⟩ := one
      simpa using Tagged.some get
    | succ j => simpa using ih j

theorem next_end {y : Point} {arcs : List Arc} (kids : Children g true y.part arcs)
    (edge : arcs[y.index.val]? = none) : admission.validation.Validation.next v g y = .ok v := by
  rw [admission.validation.Validation.next,child kids,bind_ok,edge]

/-- The next child is entered below the unfinished parent. -/
theorem next_child {y : Point} {arcs : List Arc} {names : List graph.Name} {e : Arc}
    (kids : Children g true y.part arcs) (owner : Owner g y.part names) (tag : Tagged g y.label n)
    (edge : arcs[y.index.val]? = some e) (stack : Stack v.todo rest)
    (room : rest.length + 1 < Usize.max) :
    ∃ l t, admission.validation.Validation.next v g y = .ok {v with todo := t} ∧
      Stack t (.Enter ⟨e.part,y.context,l,0#usize⟩ ::
        .More {y with index := core.num.Usize.saturating_add y.index 1#usize} :: rest) ∧
      Tagged g l (titled names n e.part y.index.val) := by
  obtain ⟨t,push,stack'⟩ := Stack.push stack
    (.More {y with index := core.num.Usize.saturating_add y.index 1#usize} : Job) (by omega)
  have final (l : Option graph.Member) := Stack.push stack'
    (.Enter ⟨e.part,y.context,l,0#usize⟩ : Job) (by simpa using room)
  obtain ⟨part,context,label,index⟩ := y
  simp only at kids owner tag edge push final ⊢
  have plain (same : titled names n e.part index.val = n)
      (run : ∀ u, walk.Pending.push t (.Enter ⟨e.part,context,label,0#usize⟩ : Job) = .ok u →
        admission.validation.Validation.next v g ⟨part,context,label,index⟩ =
          .ok {v with todo := u}) :
      ∃ l t, admission.validation.Validation.next v g ⟨part,context,label,index⟩ =
          .ok {v with todo := t} ∧
        Stack t (.Enter ⟨e.part,context,l,0#usize⟩ ::
          .More ⟨part,context,label,core.num.Usize.saturating_add index 1#usize⟩ :: rest) ∧
        Tagged g l (titled names n e.part index.val) := by
    obtain ⟨u,push',stack''⟩ := final label
    exact ⟨label,u,run u push',stack'',by rw [same]; exact tag⟩
  by_cases zero : index = 0#usize
  · subst zero
    refine plain (by cases e.part <;> rfl) fun u push' => ?_
    rw [admission.validation.Validation.next]
    simp only [child kids,bind_ok,edge]
    simp [lift,push,push']
  have pos : index > 0#usize := by
    have : index.val ≠ 0 := fun z => zero (eqval.mpr (by simpa using z))
    scalar_tac
  obtain ⟨j,num⟩ : ∃ j, index.val = j+1 := ⟨index.val-1,by scalar_tac⟩
  have low : (core.num.Usize.saturating_sub index 1#usize).val = j := by
    simp [RustM3.sub_val,num]
  obtain ⟨target,site⟩ := e
  cases target with
  | Body b =>
    have named {a : graph.Algorithm} {o : graph.Instance} (get : graph.Graph.body g o = .ok a)
        (names' : Names g a names)
        (run : ∀ l u, l = (a.properties.val[j]?).or label →
          walk.Pending.push t (.Enter ⟨.Body b,context,l,0#usize⟩ : Job) = .ok u →
          admission.validation.Validation.next v g ⟨part,context,label,index⟩ =
            .ok {v with todo := u}) :
        ∃ l t, admission.validation.Validation.next v g ⟨part,context,label,index⟩ =
            .ok {v with todo := t} ∧
          Stack t (.Enter ⟨.Body b,context,l,0#usize⟩ ::
            .More ⟨part,context,label,core.num.Usize.saturating_add index 1#usize⟩ :: rest) ∧
          Tagged g l (titled names n (.Body b) index.val) := by
      obtain ⟨u,push',stack''⟩ := final ((a.properties.val[j]?).or label)
      refine ⟨_,u,run _ u rfl push',stack'',?_⟩
      rw [num]
      exact named_get names' tag j
    cases part with
    | Body o =>
      obtain ⟨a,stored,names'⟩ := owner
      have get : graph.Graph.body g o = .ok a := (Admit.body_iff ..).mpr stored
      refine named get names' fun l u eq push' => ?_
      subst eq
      rw [admission.validation.Validation.next]
      simp only [child kids,bind_ok,edge,pos,↓reduceIte,get,lift,fetch,deref_val,low,
        uncurry_apply_pair]
      cases hit : a.properties.val[j]? <;> simp [hit] at push' ⊢ <;> simp [push,push']
    | Level x =>
      obtain ⟨z,a,level,stored,names'⟩ := owner
      have get : graph.Graph.body g z.view = .ok a := (Admit.body_iff ..).mpr stored
      have read : graph.Graph.level g x = .ok z := by simp [graph.Graph.level,fetch,level]
      refine named get names' fun l u eq push' => ?_
      subst eq
      rw [admission.validation.Validation.next]
      simp only [child kids,bind_ok,edge,pos,↓reduceIte,read,get,lift,fetch,deref_val,low,
        uncurry_apply_pair]
      cases hit : a.properties.val[j]? <;> simp [hit] at push' ⊢ <;> simp [push,push']
    | _ =>
      have none' : names = [] := owner
      refine plain (by rw [none',num]; rfl) fun u push' => ?_
      rw [admission.validation.Validation.next]
      simp only [child kids,bind_ok,edge,pos,↓reduceIte,lift,push,push',uncurry_apply_pair]
  | _ =>
    refine plain rfl fun u push' => ?_
    rw [admission.validation.Validation.next]
    simp only [child kids,bind_ok,edge,pos,↓reduceIte,Bool.false_eq_true,lift,push,push',
      uncurry_apply_pair]

end RustM4.HostRules
