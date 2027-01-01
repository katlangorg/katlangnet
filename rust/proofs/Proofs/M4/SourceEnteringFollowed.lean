import Proofs.M4.SourceEnteringReopened
import Proofs.M4.SourceScheduledSettlementTrace

/-! Follow a resumed run of the builder with the facts that the settlement reads. The old levels
bring their own facts. Everything new lies in a region below the clause that is closed under the
steps of the builder. -/

namespace RustM4.Configured.SourceEntering

open Aeneas.Std katlang_kernel Ownership
open SourceScheduledSettlement (Chain Rise Stays Grows)

/-- The bodies `B` and the expressions `N` that the builder can meet below a clause. A block or a
property can also hold a body that an earlier operation has entered (`O`), for example a module
that the program uses already. The builder does not go into it again, so nothing is asked about
it, except that it is no right side of a deconstruction. Those rows are read with the owner. -/
structure Region (g : graph.Graph) (O B : graph.Instance → Prop) (N : graph.Node → Prop) : Prop where
  written : ∀ n, N n → SourceScheduledSettlement.Written g n
  opens : ∀ i a, B i → g.bodies.val[i.val]? = some a → ∀ v, g.rows.val[a.opens.val]? = some v →
    ∀ n ∈ v.val, N n
  outputs : ∀ i a, B i → g.bodies.val[i.val]? = some a → ∀ v, g.rows.val[a.output.val]? = some v →
    ∀ n ∈ v.val, N n
  members : ∀ i a, B i → g.bodies.val[i.val]? = some a → ∀ m ∈ a.properties.val, ∀ x,
    g.members.val[m.val]? = some x → B x.body ∨ O x.body ∧
      ∀ b, g.bodies.val[x.body.val]? = some b → beforeAssignment b = none
  arms : ∀ i a, B i → g.bodies.val[i.val]? = some a → a.kind = .Family → ∀ x ∈ a.arms.val, B x.body
  blocks : ∀ n e i, N n → g.nodes.val[n.val]? = some e → e.term = .Block i → B i ∨ O i
  children : ∀ n e xs, N n → g.nodes.val[n.val]? = some e → Ownership.children g e.term = some xs →
    ∀ x ∈ xs, N x.1

variable {g : graph.Graph} {O B : graph.Instance → Prop} {N : graph.Node → Prop}
  {p : prelude.Prelude} {s t : scope.Scopes} {i : graph.Instance} {a : graph.Algorithm}

/-- What the builder has recorded so far, in old levels and in new ones. -/
structure Followed (g : graph.Graph) (B : graph.Instance → Prop) (s : scope.Scopes) : Prop where
  uses : ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, SourceScheduledSettlement.Written g n
  order : ∀ i ∈ s.order.val, B i
  idle : ∀ l ∈ s.levels.val, l.ingress = none → l.parent = none
  entered : ∃ d, ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → l.ingress ≠ none →
    Chain s.levels.val d i
  sites : ∀ (n : graph.Node) r, s.sites.val[n.val]? = some (some r) →
    Rise s.sites.val n ∧ SourceScheduledSettlement.Written g n
  kept : ∀ i ∈ s.order.val, ∀ l, s.levels.val[i.val]? = some l →
    ∀ r ∈ l.written.val, SourceScheduledSettlement.Written g r.value
  members : ∀ i n, ∃ v, Exact s.properties i n v ∧ ∀ m, v = some m → m.val < g.members.val.length

/-- A waiting task starts inside the region. -/
def Meets (B : graph.Instance → Prop) (N : graph.Node → Prop) (s : scope.Scopes) : scope.Task → Prop
  | .Enter e => B e.body ∨ hasParent s e.body
  | .Visit n r => N n ∧ ∀ m, r.parent = some m → Rise s.sites.val m
  | .Children n _ _ => N n ∧ Rise s.sites.val n

private theorem Meets.grow {x : scope.Task} (h : Meets B N s x)
    (keep : ∀ i, hasParent s i → hasParent t i) (sites : Grows s.sites.val t.sites.val) :
    Meets B N t x := by
  cases x with
  | Enter e => exact h.imp_right (keep _)
  | Visit n r => exact ⟨h.1,fun m hit => (h.2 m hit).grow sites⟩
  | Children n r i => exact ⟨h.1,h.2.grow sites⟩

private theorem numbered {owner : graph.Instance} {j xs rows}
    (run : Consecutive owner j xs rows) : ∀ r ∈ rows, r.value ∈ xs := by
  induction run with
  | endAt => simp
  | next _ ih =>
    intro r hit
    rcases List.mem_cons.mp hit with rfl | rest
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih r rest)

private theorem woven (area : Region g O B N) {nodes ms j' k' rows}
    (w : Woven g i nodes ms j' k' rows) (own : ∀ n ∈ nodes, N n)
    (held : ∀ m ∈ ms, ∀ x, g.members.val[m.val]? = some x → B x.body ∨ O x.body ∧
      ∀ b, g.bodies.val[x.body.val]? = some b → beforeAssignment b = none) :
    ∀ r ∈ rows, N r.value := by
  induction w with
  | nil => simp
  | skip _ _ _ _ ih => exact ih fun m hit => held m (List.mem_cons_of_mem _ hit)
  | holder get read split rhs part _ ih =>
    intro r hit
    rcases List.mem_append.mp hit with front | rest
    · rcases List.mem_append.mp front with before | side
      · exact own _ (List.mem_of_mem_drop (List.mem_of_mem_take (numbered part r before)))
      obtain ⟨n,mem,rfl⟩ := List.mem_map.mp side
      obtain ⟨v,row,rfl⟩ := rhs
      have new := (held _ List.mem_cons_self _ get).resolve_right fun ⟨_,plain⟩ => by
        cases split.symm.trans (plain _ read)
      exact area.outputs _ _ new read v row n mem
    exact ih (fun m mem => held m (List.mem_cons_of_mem _ mem)) r rest

private theorem rows_within (area : Region g O B N) (h : B i) {rows}
    (w : Ownership.Written g i rows) : ∀ r ∈ rows, N r.value := by
  obtain ⟨a,nodes,j,left,right,read,output,weave,rest,rfl⟩ := w
  obtain ⟨v,row,rfl⟩ := output
  have own := area.outputs i a h read v row
  intro r hit
  rcases List.mem_append.mp hit with one | two
  · exact woven area weave own (area.members i a h read) r one
  exact own _ (List.mem_of_mem_drop (numbered rest r two))

private theorem queued (area : Region g O B N) {e : scope.Entry} (h : B e.body)
    (read : g.bodies.val[e.body.val]? = some a) {rows work}
    (inside : ∀ r ∈ rows, N r.value) (new : adopted g e rows a work)
    (known : ∀ i, O i → hasParent t i) :
    ∀ x ∈ work, Meets B N t x := by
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
    exact .inl (area.arms _ a h read kind _ (List.getElem_mem low))
  obtain ⟨targets,opens,rfl⟩ := new
  rcases List.mem_append.mp hit with front | row
  · rcases List.mem_append.mp front with head | prop
    · obtain ⟨n,mem,rfl⟩ := List.mem_map.mp head
      obtain ⟨v,get,rfl⟩ := opens
      exact ⟨area.opens _ a h read v get n mem,by simp⟩
    obtain ⟨m',mem,made⟩ := List.mem_filterMap.mp prop
    obtain ⟨x',get,made⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨b,_,made⟩ := Option.bind_eq_some_iff.mp made
    split at made
    · cases made
    cases Option.some.inj made
    exact (area.members _ a h read m' mem x' get).imp_right fun old => known _ old.1
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp row
  exact ⟨inside r mem,by simp⟩

private theorem picked {owner : graph.Instance} {n : graph.Name} {m : graph.Member} {j : Usize} :
    ∀ xs : List graph.Member, pick owner j n (xs.filterMap (declared g)) = some m →
      m.val < g.members.val.length
  | [], hit => by cases hit
  | x :: xs, hit => by
    rw [List.filterMap_cons] at hit
    cases at_ : declared g x with
    | none =>
      rw [at_] at hit
      exact picked xs hit
    | some y =>
      rw [at_] at hit
      obtain ⟨q,slot,eq⟩ := Option.map_eq_some_iff.mp at_
      subst eq
      change pick owner j n ((q.name,x) :: _) = _ at hit
      rw [pick] at hit
      split at hit
      · cases Option.some.inj hit
        exact (List.getElem?_eq_some_iff.mp slot).choose
      exact picked xs hit

private theorem entered_step (area : Region g O B N) (old : Followed g B s) {e : scope.Entry}
    {l outer : scope.Level} {ts jobs : Jobs} (here : B e.body) (slot : Fresh g s e a l outer ts)
    (placed : hasParent s (lexical p e a)) (registered : Enrolled g p s e a l outer t jobs)
    (held : ∀ i, O i → hasParent t i) :
    Followed g B t ∧ ∀ y ∈ jobs, Meets B N t y := by
  obtain ⟨v,w,cs,_,_,levels,rows,work⟩ := registered.placed
  have inside := rows_within area here rows
  have low := (List.getElem?_eq_some_iff.mp slot.level).choose
  have apart : (container s e).val ≠ e.body.val :=
    fun same => slot.separate (UScalar.eq_of_val_eq same.symm)
  have mine : t.levels.val[e.body.val]? = some (layer l e a p v w s.earlier outer t.order) := by
    rw [levels,List.getElem?_set_ne apart,List.getElem?_set_self low]
  have near : t.levels.val[(container s e).val]? = some {outer with children := cs} := by
    rw [levels,List.getElem?_set_self (by
      rw [List.length_set]
      exact (List.getElem?_eq_some_iff.mp slot.ancestor).choose)]
  have far : ∀ i : Nat, i ≠ e.body.val → i ≠ (container s e).val →
      t.levels.val[i]? = s.levels.val[i]? := by
    intro i one two
    rw [levels,List.getElem?_set_ne (Ne.symm two),List.getElem?_set_ne (Ne.symm one)]
  have keep : Stays s.levels.val t.levels.val := by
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
  obtain ⟨d,chains⟩ := old.entered
  obtain ⟨_,up,known⟩ := placed
  have own : Chain t.levels.val (d+1) e.body :=
    .up mine (by simp [layer]) (by simp [layer]) ((chains _ _ up known).stay keep)
  refine ⟨⟨?_,?_,?_,⟨d+1,?_⟩,?_,?_,?_⟩,queued area here slot.body inside work held⟩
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
    exact here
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
      exact own
    by_cases two : i.val = (container s e).val
    · obtain rfl : i = container s e := UScalar.eq_of_val_eq two
      rw [near] at read
      cases Option.some.inj read
      exact ((chains _ outer slot.ancestor seen).stay keep).raise (Nat.le_succ d)
    rw [far i.val one two] at read
    exact ((chains i l' read seen).stay keep).raise (Nat.le_succ d)
  · intro n r read
    rw [registered.sites] at read ⊢
    exact old.sites n r read
  · intro i hit l' read r mem
    by_cases one : i.val = e.body.val
    · rw [one,mine] at read
      cases Option.some.inj read
      exact area.written _ (inside r mem)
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
  intro i n
  obtain ⟨v',read,valid⟩ := old.members i n
  refine ⟨_,registered.declarations i n v' read,?_⟩
  intro m hit
  cases v' with
  | none => exact picked _ hit
  | some id => exact valid m hit

private theorem recorded_step (old : Followed g B s) {n : graph.Node} {r : scope.Occurrence}
    {l : scope.Level} (good : SourceScheduledSettlement.Written g n)
    (risen : ∀ m, r.parent = some m → Rise s.sites.val m)
    (free : s.sites.val[n.val]? = some none) (here : s.levels.val[r.owner.val]? = some l)
    (record : Attached s n r l t) :
    Followed g B t ∧ Grows s.sites.val t.sites.val ∧ Rise t.sites.val n := by
  obtain ⟨v,added,levels⟩ := record.levels
  have low := (List.getElem?_eq_some_iff.mp here).choose
  have room := (List.getElem?_eq_some_iff.mp free).choose
  have keep : Stays s.levels.val t.levels.val := by
    intro i l' read seen
    by_cases same : r.owner.val = i.val
    · rw [← same,here] at read
      cases Option.some.inj read
      exact ⟨{l with occurrences := v},by rw [levels,← same,List.getElem?_set_self low],seen,rfl⟩
    exact ⟨l',by rw [levels,List.getElem?_set_ne same,read],seen,rfl⟩
  have grown : Grows s.sites.val t.sites.val := by
    intro m r' read
    by_cases same : n.val = m.val
    · rw [← same,free] at read
      cases read
    rw [record.sites,List.getElem?_set_ne same,read]
  have mine : t.sites.val[n.val]? = some (some r) := by
    rw [record.sites,List.getElem?_set_self room]
  have top : Rise t.sites.val n := by
    cases parent : r.parent with
    | none => exact .top mine parent
    | some m => exact .up mine parent ((risen m parent).grow grown)
  obtain ⟨d,chains⟩ := old.entered
  refine ⟨⟨?_,by rw [record.order]; exact old.order,?_,⟨d,?_⟩,?_,?_,
    by rw [record.properties]; exact old.members⟩,grown,top⟩
  · intro l' mem m hit
    rw [levels] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · exact old.uses l' mem m hit
    change m ∈ v.val at hit
    rw [added] at hit
    rcases List.mem_append.mp hit with hit | hit
    · exact old.uses l (List.mem_of_getElem? here) m hit
    cases List.mem_singleton.mp hit
    exact good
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
      exact (chains _ l here seen).stay keep
    rw [List.getElem?_set_ne same] at read
    exact (chains i l' read seen).stay keep
  · intro m r' read
    by_cases same : n.val = m.val
    · obtain rfl : n = m := UScalar.eq_of_val_eq same
      exact ⟨top,good⟩
    rw [record.sites,List.getElem?_set_ne same] at read
    exact ⟨(old.sites m r' read).1.grow grown,(old.sites m r' read).2⟩
  intro i hit l' read w mem
  rw [record.order] at hit
  rw [levels] at read
  by_cases same : r.owner.val = i.val
  · rw [← same,List.getElem?_set_self low] at read
    cases Option.some.inj read
    exact old.kept i hit l (by rw [← same]; exact here) w mem
  rw [List.getElem?_set_ne same] at read
  exact old.kept i hit l' read w mem

/-- The facts last to the end of the run. -/
theorem Followed.along {xs ts : Jobs} (area : Region g O B N) (path : Prefix g p s xs t ts)
    (old : Followed g B s) (known : ∀ i, O i → hasParent s i) (due : ∀ y ∈ xs, Meets B N s y) :
    Followed g B t ∧ (∀ i, O i → hasParent t i) ∧ ∀ y ∈ ts, Meets B N t y := by
  induction path with
  | refl => exact ⟨old,known,due⟩
  | next _ event ih =>
    obtain ⟨old,known,due⟩ := ih
    have first := due _ List.mem_cons_self
    have rest := fun y hit => due y (List.mem_cons_of_mem _ hit)
    cases event with
    | shared => exact ⟨old,known,rest⟩
    | present => exact ⟨old,known,rest⟩
    | last => exact ⟨old,known,rest⟩
    | openLevel slot placed registered =>
      have here := first.resolve_right (by
        rintro ⟨_,read,used⟩
        cases Option.some.inj (read.symm.trans slot.level)
        exact used slot.unset)
      have keep := (registered.retains slot).1.levels
      obtain ⟨now,new⟩ := entered_step area old here slot placed registered fun i hit =>
        keep i (known i hit)
      refine ⟨now,fun i hit => keep i (known i hit),fun y hit => ?_⟩
      rcases List.mem_append.mp hit with hit | hit
      · exact new y hit
      exact (rest y hit).grow keep fun n r read => by rwa [registered.sites]
    | occurrence read free here bound record =>
      obtain ⟨now,grown,top⟩ := recorded_step old (area.written _ first.1) first.2 free here record
      have keep := (record.retains free here).levels
      refine ⟨now,fun i hit => keep i (known i hit),fun y hit => ?_⟩
      rcases List.mem_cons.mp hit with rfl | hit
      · unfold continues at bound
        split at bound
        · rename_i b term
          obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp bound
          have next := (area.blocks _ _ _ first.1 read term).imp_right fun hit => keep _ (known _ hit)
          unfold below
          split <;> exact next
        cases Option.some.inj bound
        exact ⟨first.1,top⟩
      exact (rest y hit).grow keep grown
    | @child n e xs x pos r w w' read order index _ =>
      refine ⟨old,known,fun y hit => ?_⟩
      have next := area.children _ _ _ first.1 read order _ (List.mem_of_getElem? index)
      rcases List.mem_cons.mp hit with rfl | hit
      · refine ⟨by cases pos <;> exact next,fun m hit => ?_⟩
        cases Option.some.inj hit
        exact first.2
      rcases List.mem_cons.mp hit with rfl | hit
      · exact first
      exact rest y hit

/-- What the scopes of the whole program bring into a resumed run, read in the loaded graph. -/
structure Carried (g : graph.Graph) (s : scope.Scopes) : Prop where
  uses : ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, SourceScheduledSettlement.Written g n
  idle : ∀ l ∈ s.levels.val, l.ingress = none → l.parent = none
  climb : ∃ d, ∀ i : graph.Instance, i.val < s.levels.val.length →
    SourceScheduledSettlement.Climb s d (some i)
  sites : ∀ n : graph.Node, SourceScheduledSettlement.Rising g s n
  recorded : ∀ (n m : graph.Node) r, s.sites.val[n.val]? = some (some r) → r.parent = some m →
    ∃ q, s.sites.val[m.val]? = some (some q)
  found : ∀ (n : graph.Node) r, s.sites.val[n.val]? = some (some r) →
    SourceScheduledSettlement.Written g n
  stored : ∀ i n m, Entry s.properties i n m → m.val < g.members.val.length
  excluded : Aligned s.excluded

private theorem chained (above : ∀ i j : graph.Instance, outgoing s.levels.val i = some j → hasParent s j)
    {k : Nat} {o : Option graph.Instance} (h : SourceScheduledSettlement.Climb s k o) :
    ∀ i, o = some i → hasParent s i → Chain s.levels.val k i := by
  induction h with
  | top => rintro _ ⟨⟩
  | @up k i l read _ ih =>
    rintro _ ⟨⟩ ⟨l',same,known⟩
    cases Option.some.inj (same.symm.trans read)
    cases parent : l.parent with
    | none => exact .top read known parent
    | some j =>
      exact .up read known parent (ih j parent (above i j (by simp [outgoing,read,parent])))

private theorem risen (recorded : ∀ (n m : graph.Node) r, s.sites.val[n.val]? = some (some r) →
      r.parent = some m → ∃ q, s.sites.val[m.val]? = some (some q)) {n : graph.Node}
    (h : SourceScheduledSettlement.Rising g s n) :
    (∃ r, s.sites.val[n.val]? = some (some r)) → Rise s.sites.val n := by
  induction h with
  | top free => exact fun ⟨r,read⟩ => .top read (free r read)
  | up read above _ _ ih => exact fun _ => .up read above (ih (recorded _ _ _ read above))

private theorem Carried.start {l : scope.Scopes} (old : Carried g s) (tables : Tables s)
    (above : ∀ i j : graph.Instance, outgoing s.levels.val i = some j → hasParent s j)
    (open_ : Reopened g s l) : Followed g B l := by
  have each {x : scope.Level} (mem : x ∈ l.levels.val) : x ∈ s.levels.val ∨ x = vacant := by
    rw [open_.levels] at mem
    rcases List.mem_append.mp mem with old | new
    · exact .inl old
    exact .inr (List.eq_of_mem_replicate new)
  have keep : Stays s.levels.val l.levels.val := by
    intro i x read seen
    refine ⟨x,?_,seen,rfl⟩
    rw [open_.levels,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
    exact read
  have grow : Grows s.sites.val l.sites.val := by
    intro n r read
    rw [open_.sites,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
    exact read
  obtain ⟨d,climb⟩ := old.climb
  refine ⟨?_,by simp [open_.order],?_,⟨d,?_⟩,?_,by simp [open_.order],?_⟩
  · intro x mem n hit
    rcases each mem with mem | rfl
    · exact old.uses x mem n hit
    cases hit
  · intro x mem free
    rcases each mem with mem | rfl
    · exact old.idle x mem free
    rfl
  · intro i x read seen
    by_cases low : i.val < s.levels.val.length
    · rw [open_.levels,List.getElem?_append_left low] at read
      exact (chained above (climb i low) i rfl ⟨x,read,seen⟩).stay keep
    rw [open_.levels,List.getElem?_append_right (by omega)] at read
    cases List.eq_of_mem_replicate (List.mem_of_getElem? read)
    exact (seen rfl).elim
  · intro n r read
    by_cases low : n.val < s.sites.val.length
    · rw [open_.sites,List.getElem?_append_left low] at read
      exact ⟨(risen old.recorded (old.sites n) ⟨r,read⟩).grow grow,old.found n r read⟩
    rw [open_.sites,List.getElem?_append_right (by omega)] at read
    cases List.eq_of_mem_replicate (List.mem_of_getElem? read)
  intro i n
  obtain ⟨v,_,exactly⟩ := indexed tables.properties i n
  rw [open_.properties]
  exact ⟨v,exactly,fun m hit => old.stored i n m ((exactly m).mp hit)⟩

private theorem paired {α β : Type} {R : α → β → Prop} {xs ys} (rel : List.Forall₂ R xs ys) :
    ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ R x y := by
  induction rel with
  | nil => simp
  | cons head _ ih =>
    intro i x read
    cases i with
    | zero =>
      cases Option.some.inj read
      exact ⟨_,rfl,head⟩
    | succ i => exact ih i x read

private theorem climbs {last : scope.Scopes} (flags : List.Forall₂ (fun old now : scope.Level =>
    now = {old with
      reaches := now.reaches, opens_module := now.opens_module, fixed_list := now.fixed_list})
    last.levels.val s.levels.val) {k : Nat}
    (h : Chain last.levels.val k i) : SourceScheduledSettlement.Climb s k (some i) := by
  induction h with
  | top read _ free =>
    obtain ⟨u,new,same⟩ := paired flags _ _ read
    exact .up new (by rw [same,free]; exact .top _)
  | up read _ above _ ih =>
    obtain ⟨u,new,same⟩ := paired flags _ _ read
    exact .up new (by rw [same,above]; exact ih)

private theorem rising {last : scope.Scopes} (sites : s.sites = last.sites)
    (held : ∀ (n : graph.Node) r, last.sites.val[n.val]? = some (some r) →
      SourceScheduledSettlement.Written g n) {n : graph.Node}
    (h : Rise last.sites.val n) : SourceScheduledSettlement.Rising g s n := by
  induction h with
  | top read free =>
    refine .top fun r new => ?_
    rw [sites,read] at new
    cases new
    exact free
  | @up n m r read above rest ih =>
    refine .up (by rw [sites]; exact read) above ?_ ih
    cases rest with
    | top known _ => exact held m _ known
    | up known _ _ => exact held m _ known

/-- Everything a resumed operation needs, about the loaded graph and the scopes of the whole
program. The region holds what the builder can meet below the clause. -/
structure Grounded (g : graph.Graph) (p : prelude.Prelude) (s : scope.Scopes) (body : graph.Instance)
    (place : scope.Clause) : Prop where
  state : Resumable g p s body place
  carried : Carried g s
  region : ∃ B N, Region g (hasParent s) B N ∧ B body

/-- `resume` returns, and its scopes have the ground facts of the settlement. -/
theorem grounded_scopes {body : graph.Instance} {place : scope.Clause}
    (ready : Grounded g p s body place) :
    ∃ u, scope.resume g p s body place = .ok u ∧ ∃ h, SourceScheduledSettlement.Ground g u h := by
  obtain ⟨state,carried,B,N,area,here⟩ := ready
  obtain ⟨u,run,first,last,l,b,made⟩ := resume_runs state
  refine ⟨u,run,?_⟩
  have keep : ∀ i, hasParent s i → hasParent first i := fun i ⟨l,read,used⟩ => ⟨l,by
    rw [made.opening.levels,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]
    exact read,used⟩
  obtain ⟨now,_⟩ := (carried.start state.tables state.above made.opening).along area made.run keep (by
    intro y hit
    cases List.mem_singleton.mp hit
    exact .inl here)
  obtain ⟨v,k,same,rfl⟩ := made.kept
  have size : v.levels.val.length = g.bodies.val.length :=
    same.flags.length_eq.symm.trans made.seen.routes.size
  have older := fun (i : Nat) l read => paired (List.Forall₂.flip same.flags) i l read
  have order : v.order = last.order := same.order
  obtain ⟨d,chains⟩ := now.entered
  refine ⟨d+1,size,?_,?_,?_,fun a hit => (state.links.entries a hit).2.1,state.links.members,?_,?_,
    ?_,?_,?_,?_,?_,?_⟩
  · intro i low
    have read := List.getElem?_eq_getElem (size ▸ low : i.val < v.levels.val.length)
    obtain ⟨old,was,eq⟩ := older i.val _ read
    by_cases idle : old.ingress = none
    · refine .up read ?_
      rw [eq,now.idle old (List.mem_of_getElem? was) idle]
      exact .top _
    exact climbs (s := {v with start := k}) same.flags ((chains i old was idle).raise (Nat.le_succ d))
  · intro l mem n hit
    obtain ⟨i,read⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨old,was,eq⟩ := older i l read
    rw [eq] at hit
    exact now.uses old (List.mem_of_getElem? was) n hit
  · intro i hit a read
    have low := (state.links.entries a (List.mem_of_getElem? read)).1
    exact ⟨_,List.getElem?_eq_getElem low,fun n mem => area.written n
      (area.opens i a (now.order i (order ▸ hit)) read _ (List.getElem?_eq_getElem low) n mem)⟩
  · exact same.properties ▸ made.tables.properties
  · intro i n m hit
    obtain ⟨x,exactly,valid⟩ := now.members i n
    exact valid m ((exactly m).mpr (same.properties ▸ hit))
  · exact same.captures ▸ made.tables.binders
  · exact same.inferred ▸ made.tables.promotions
  · have : v.excluded = s.excluded := same.excluded.trans made.excluded
    exact this ▸ carried.excluded
  · intro n
    by_cases known : ∃ r, last.sites.val[n.val]? = some (some r)
    · obtain ⟨r,read⟩ := known
      exact rising (s := {v with start := k}) same.sites (fun n r read => (now.sites n r read).2) (now.sites n r read).1
    refine .top fun r read => (known ⟨r,?_⟩).elim
    rw [← same.sites]
    exact read
  · exact fun i hit => (made.seen.entered i (order ▸ hit)).1
  intro i hit l read r mem
  obtain ⟨old,was,eq⟩ := older i.val l read
  rw [eq] at mem
  exact now.kept i (order ▸ hit) old was r mem

end RustM4.Configured.SourceEntering
