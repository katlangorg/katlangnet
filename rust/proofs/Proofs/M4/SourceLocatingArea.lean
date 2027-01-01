import Proofs.M4.SourceSettlingWalk
import Proofs.M4.SourceReachedSettlementRound

/-! The scope builder enters only bodies and visits only expressions of a part
of the graph that is closed under its steps. It visits every open target of a
body that it enters. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel Ownership SourceScheduledSettlement
open SourceSettling (Placed Seen)

/-- One body of a closed part of the graph. Its output rows satisfy `Q`. -/
structure Yard (g : graph.Graph) (B : graph.Instance → Prop) (P Q : graph.Node → Prop)
    (a : graph.Algorithm) : Prop where
  opens : ∃ v, g.rows.val[a.opens.val]? = some v ∧ (a.kind = .Family → v.val = []) ∧
    ∀ n ∈ v.val, P n
  output : ∃ v, g.rows.val[a.output.val]? = some v ∧ ∀ n ∈ v.val, P n ∧ Q n
  arms : a.kind = .Family → ∀ x ∈ a.arms.val, B x.body
  members : ∀ m ∈ a.properties.val, ∃ p, g.members.val[m.val]? = some p ∧ B p.body

/-- A part of the graph that the scope builder does not leave. -/
structure Area (g : graph.Graph) (B : graph.Instance → Prop) (P Q : graph.Node → Prop) :
    Prop where
  body : ∀ i, B i → ∃ a, g.bodies.val[i.val]? = some a ∧ Yard g B P Q a
  node : ∀ n, P n → ∃ e xs, g.nodes.val[n.val]? = some e ∧ children g e.term = some xs ∧
    (∀ x ∈ xs, P x.1) ∧ ∀ i, e.term = .Block i → B i

variable {g : graph.Graph} {p : prelude.Prelude} {s t u : scope.Scopes} {root : graph.Instance}
  {B : graph.Instance → Prop} {P Q : graph.Node → Prop} {i j : graph.Instance} {n : graph.Node}

/-- A waiting task stays inside the part. -/
private def Due (B : graph.Instance → Prop) (P : graph.Node → Prop) : scope.Task → Prop
  | .Enter e => B e.body
  | .Visit n _ | .Children n _ _ => P n

private structure Tour (g : graph.Graph) (p : prelude.Prelude) (B : graph.Instance → Prop)
    (P : graph.Node → Prop) (s : scope.Scopes) (xs : Jobs) : Prop where
  seen : ∀ n, Seen s n → P n
  inside : ∀ i ∈ s.order.val, B i
  waits : ∀ i ∈ s.order.val, ∀ a v, g.bodies.val[i.val]? = some a →
    g.rows.val[a.opens.val]? = some v → ∀ n ∈ v.val, Seen s n ∨ ∃ r, scope.Task.Visit n r ∈ xs
  listed : ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → l.written.val ≠ [] →
    i = p.owner ∨ i = p.math ∨ i ∈ s.order.val

private theorem Area.opens (part : Area g B P Q) (here : B i) {a v}
    (body : g.bodies.val[i.val]? = some a) (row : g.rows.val[a.opens.val]? = some v) :
    (a.kind = .Family → v.val = []) ∧ ∀ n ∈ v.val, P n := by
  obtain ⟨b,read,yard⟩ := part.body i here
  cases Option.some.inj (body.symm.trans read)
  obtain ⟨w,again,facts⟩ := yard.opens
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

private theorem woven (part : Area g B P Q) {o ns ms k m rs}
    (free : ∀ n ∈ ns, P n ∧ Q n) (rows : Woven g o ns ms k m rs) :
    (∀ m ∈ ms, ∃ p, g.members.val[m.val]? = some p ∧ B p.body) →
      ∀ r ∈ rs, P r.value ∧ Q r.value := by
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
      obtain ⟨b,read,yard⟩ := part.body _ inside
      cases Option.some.inj (body.symm.trans read)
      obtain ⟨v,at_,each⟩ := yard.output
      obtain ⟨w,also,rfl⟩ := stored
      cases Option.some.inj (at_.symm.trans also)
      exact each x mem
    exact ih (fun m hit => all m (List.mem_cons_of_mem _ hit)) r hit

/-- A written row is an output of the body or of one of its holders. -/
private theorem Area.written (part : Area g B P Q) (here : B i) {rs} (rows : Written g i rs) :
    ∀ r ∈ rs, P r.value ∧ Q r.value := by
  obtain ⟨b,read,yard⟩ := part.body i here
  obtain ⟨c,ns,k,left,right,again,⟨v,row,rfl⟩,mixed,tail,rfl⟩ := rows
  cases Option.some.inj (read.symm.trans again)
  obtain ⟨w,same,free⟩ := yard.output
  cases Option.some.inj (row.symm.trans same)
  intro r hit
  rcases List.mem_append.mp hit with hit | hit
  · exact woven part free mixed yard.members r hit
  exact free _ (List.mem_of_mem_drop (consecutive tail r hit))

private theorem advance {x ts us} (part : Area g B P Q)
    (old : Tour g p B P s (x :: ts)) (due : ∀ y ∈ x :: ts, Due B P y)
    (event : Event g p s ts x u us) : Tour g p B P u us ∧ ∀ y ∈ us, Due B P y := by
  have first := due x List.mem_cons_self
  have rest : ∀ y ∈ ts, Due B P y := fun y hit => due y (List.mem_cons_of_mem _ hit)
  cases event with
  | shared | last =>
    refine ⟨⟨old.seen,old.inside,fun i hit a v body row n mem => ?_,old.listed⟩,rest⟩
    refine (old.waits i hit a v body row n mem).imp_right ?_
    rintro ⟨r,wait⟩
    rcases List.mem_cons.mp wait with eq | wait
    · cases eq
    exact ⟨r,wait⟩
  | present r seen =>
    refine ⟨⟨old.seen,old.inside,fun i hit a v body row n mem => ?_,old.listed⟩,rest⟩
    refine (old.waits i hit a v body row n mem).elim .inl ?_
    rintro ⟨r,wait⟩
    rcases List.mem_cons.mp wait with eq | wait
    · cases eq
      exact .inl ⟨_,seen⟩
    exact .inr ⟨r,wait⟩
  | @child m e xs x pos r w w' read order index _ =>
    refine ⟨⟨old.seen,old.inside,fun i hit a v body row n mem => ?_,old.listed⟩,fun y hit => ?_⟩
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
    · exact good
    rcases List.mem_cons.mp hit with rfl | hit
    · exact first
    exact rest y hit
  | @occurrence m e l r _ next read free here bound record =>
    have low := (List.getElem?_eq_some_iff.mp free).choose
    have mine : Seen u m := ⟨r,by rw [record.sites,List.getElem?_set_self low]⟩
    have keep : ∀ n, Seen s n → Seen u n := by
      rintro n ⟨r',at_⟩
      by_cases same : n = m
      · exact same ▸ mine
      refine ⟨r',?_⟩
      rwa [record.sites,List.getElem?_set_ne fun eq => same (UScalar.eq_of_val_eq eq.symm)]
    refine ⟨⟨?_,by rw [record.order]; exact old.inside,?_,?_⟩,fun y hit => ?_⟩
    · rintro n ⟨r',at_⟩
      by_cases same : n = m
      · exact same ▸ first
      rw [record.sites,List.getElem?_set_ne fun eq => same (UScalar.eq_of_val_eq eq.symm)] at at_
      exact old.seen n ⟨r',at_⟩
    · rw [record.order]
      intro i hit a v body row n mem
      rcases old.waits i hit a v body row n mem with done | ⟨r',wait⟩
      · exact .inl (keep n done)
      rcases List.mem_cons.mp wait with eq | wait
      · cases eq
        exact .inl mine
      exact .inr ⟨r',List.mem_cons_of_mem _ wait⟩
    · rw [record.order]
      intro i l' at_ filled
      obtain ⟨v,_,levels⟩ := record.levels
      rw [levels] at at_
      by_cases one : i = r.owner
      · subst one
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).choose] at at_
        cases Option.some.inj at_
        exact old.listed _ l here filled
      rw [List.getElem?_set_ne fun eq => one (UScalar.eq_of_val_eq eq.symm)] at at_
      exact old.listed i l' at_ filled
    rcases List.mem_cons.mp hit with rfl | hit
    · unfold continues at bound
      split at bound
      · next b form =>
        obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp bound
        obtain ⟨e',_,again,_,_,blocks⟩ := part.node m first
        cases Option.some.inj (read.symm.trans again)
        have good := blocks b form
        unfold below
        split <;> exact good
      cases Option.some.inj bound
      exact first
    exact rest y hit
  | @openLevel e a l outer _ jobs slot _ registered =>
    obtain ⟨v,w,cs,_,_,levels,rows,work⟩ := registered.placed
    have body := slot.body
    obtain ⟨a',read,yard⟩ := part.body e.body first
    cases Option.some.inj (body.symm.trans read)
    have sites : ∀ n, Seen u n ↔ Seen s n := fun n => by unfold Seen; rw [registered.sites]
    refine ⟨⟨fun n seen => old.seen n ((sites n).mp seen),?_,?_,?_⟩,fun y hit => ?_⟩
    · intro i hit
      rw [registered.order] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact old.inside i hit
      cases List.mem_singleton.mp hit
      exact first
    · intro i hit b v' known row n mem
      rw [registered.order] at hit
      rcases List.mem_append.mp hit with hit | hit
      · refine (old.waits i hit b v' known row n mem).imp (sites n).mpr ?_
        rintro ⟨r,wait⟩
        rcases List.mem_cons.mp wait with eq | wait
        · cases eq
        exact ⟨r,List.mem_append_right _ wait⟩
      cases List.mem_singleton.mp hit
      cases Option.some.inj (known.symm.trans body)
      unfold adopted at work
      split at work
      · next family =>
        rw [(part.opens first body row).1 family] at mem
        cases mem
      obtain ⟨_,⟨w',stored,rfl⟩,rfl⟩ := work
      cases Option.some.inj (row.symm.trans stored)
      exact .inr ⟨_,List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨n,mem,rfl⟩)))⟩
    · rw [registered.order]
      intro i l' at_ filled
      by_cases two : i = e.body
      · exact .inr (.inr (List.mem_append_right _ (List.mem_singleton.mpr two)))
      have back : ∃ l, s.levels.val[i.val]? = some l ∧ l.written.val ≠ [] := by
        rw [levels] at at_
        by_cases one : i = container s e
        · subst one
          rw [List.getElem?_set_self (by
            rw [List.length_set]
            exact (List.getElem?_eq_some_iff.mp slot.ancestor).choose)] at at_
          cases Option.some.inj at_
          exact ⟨_,slot.ancestor,filled⟩
        rw [List.getElem?_set_ne fun eq => one (UScalar.eq_of_val_eq eq.symm),
          List.getElem?_set_ne fun eq => two (UScalar.eq_of_val_eq eq.symm)] at at_
        exact ⟨_,at_,filled⟩
      obtain ⟨l,was,full⟩ := back
      exact (old.listed i l was full).imp_right (.imp_right (List.mem_append_left _))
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
        exact yard.arms family _ (List.getElem_mem low)
      next kind =>
      obtain ⟨_,⟨w',stored,rfl⟩,rfl⟩ := work
      rcases List.mem_append.mp new with front | row
      · rcases List.mem_append.mp front with head | prop
        · obtain ⟨n,mem,rfl⟩ := List.mem_map.mp head
          exact (part.opens first body stored).2 n mem
        obtain ⟨m,mem,made⟩ := List.mem_filterMap.mp prop
        obtain ⟨q,read,made⟩ := Option.bind_eq_some_iff.mp made
        obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
        split at made
        · cases made
        cases Option.some.inj made
        obtain ⟨_,again,good⟩ := yard.members m mem
        cases Option.some.inj (read.symm.trans again)
        exact good
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp row
      exact (part.written first rows r mem).1
    exact rest y hit

private theorem trace {xs ts} (part : Area g B P Q) (start : Tour g p B P s xs)
    (due : ∀ y ∈ xs, Due B P y) (path : Prefix g p s xs t ts) :
    Tour g p B P t ts ∧ ∀ y ∈ ts, Due B P y := by
  induction path with
  | refl => exact ⟨start,due⟩
  | next _ event ih => exact advance part ih.1 ih.2 event

private theorem begun {base math ts} (start : Initial s g p base math) : Tour g p B P s ts := by
  refine ⟨?_,by simp [start.order],by simp [start.order],?_⟩
  · rintro n ⟨r,read⟩
    rw [start.sites] at read
    cases List.eq_of_mem_replicate (List.mem_of_getElem? read)
  obtain ⟨l,x,y,blank,_,_,_,_,levels⟩ := start.levels
  intro i l' read filled
  by_contra away
  obtain ⟨one,two⟩ := not_or.mp away
  obtain ⟨two,_⟩ := not_or.mp two
  rw [levels,List.getElem?_set_ne fun h => two (UScalar.eq_of_val_eq h.symm),
    List.getElem?_set_ne fun h => one (UScalar.eq_of_val_eq h.symm)] at read
  rw [List.eq_of_mem_replicate (List.mem_of_getElem? read)] at filled
  exact filled blank

/-- What the scope builder keeps inside a closed part: the bodies of its order, the recorded
expressions, the open targets and the written rows. -/
structure Within (g : graph.Graph) (B : graph.Instance → Prop) (P Q : graph.Node → Prop)
    (s : scope.Scopes) : Prop where
  bodies : ∀ i ∈ s.order.val, B i
  nodes : ∀ n, Placed s n → P n
  opens : ∀ i ∈ s.order.val, ∀ a v, g.bodies.val[i.val]? = some a →
    g.rows.val[a.opens.val]? = some v → ∀ n ∈ v.val, Placed s n
  rows : ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l → ∀ r ∈ l.written.val, Q r.value

/-- The settlement stays inside a part that holds the root and is closed under the builder. -/
theorem settled_within {l : Loaded} {a : Analysis} {s f k m} (state : Schedule.Settled l a s f k m)
    (part : Area a.program B P Q) (root : ∀ i, a.root = some i → B i) :
    Within a.program B P Q s := by
  obtain ⟨_,_,_,_,_,_,built,_⟩ := SourceSettling.settled_built state
  have actions := RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs.source_parser_actions
  obtain ⟨input,⟨old,start⟩,run⟩ := state
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  obtain ⟨same,_,made⟩ := SourceScheduledSettlement.opened start
  obtain ⟨_,entry,_⟩ := SourceSettling.begin_fields start
  have kept := Settlement.tracks run
  obtain ⟨base,math,begin_,last,outer,initial,_,_,_,path,_,_,_,_,sites,order,_,flags⟩ :=
    first.owners
  rw [← same] at outer initial path made
  have done : Tour a.program l.prelude B P last [] := by
    cases at_ : l.root with
    | none =>
      rw [at_] at path
      change last = begin_ at path
      rw [path]
      exact begun initial
    | some i =>
      rw [at_] at path
      obtain ⟨b,_,path⟩ := path
      refine (trace part (begun (ts := firstTask l.prelude i b) initial) (fun y hit => ?_) path).1
      cases List.mem_singleton.mp hit
      exact root i (entry.trans at_)
  have seen : ∀ n, Placed s n ↔ Seen last n := fun n => by
    rw [built.seen]
    unfold Seen
    rw [kept.sites,sites]
  have mine : s.order = last.order := kept.order.trans order
  refine ⟨by rw [mine]; exact done.inside,fun n hit => done.seen n ((seen n).mp hit),
    fun i hit b v body row n mem => ?_,fun i w read r mem => ?_⟩
  · rw [mine] at hit
    exact (seen n).mpr ((done.waits i hit b v body row n mem).resolve_right (by simp))
  have filled := List.ne_nil_of_mem mem
  obtain ⟨_,rows,_⟩ := built.owned i w read filled
  have place : (s.levels.val.map Settlement.position)[i.val]? = some (Settlement.position w) := by
    rw [List.getElem?_map,read]
    rfl
  rw [kept.levels,List.getElem?_map] at place
  obtain ⟨x,was,eq⟩ := Option.map_eq_some_iff.mp place
  have one : x.written = w.written := by
    cases x
    cases w
    cases eq
    rfl
  have low := (List.getElem?_eq_some_iff.mp was).choose
  have low' := flags.length_eq.symm ▸ low
  have pair := flags.get low' low
  simp only [List.get_eq_getElem,(List.getElem?_eq_some_iff.mp was).choose_spec] at pair
  have two : x.written = last.levels.val[i.val].written := by rw [pair]
  have here : B i := by
    rcases done.listed i _ (List.getElem?_eq_getElem low') (by rwa [← two,one]) with h | h | h
    · obtain ⟨y,now,nil⟩ := SourceSettling.quiet_levels outer made i (.inl h)
      cases Option.some.inj (was.symm.trans now)
      rw [← one,nil] at filled
      exact (filled rfl).elim
    · obtain ⟨y,now,nil⟩ := SourceSettling.quiet_levels outer made i (.inr h)
      cases Option.some.inj (was.symm.trans now)
      rw [← one,nil] at filled
      exact (filled rfl).elim
    exact done.inside i h
  exact (part.written here rows r mem).2

end RustM4.Configured.SourceLocating
