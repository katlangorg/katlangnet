import Proofs.M4.SourceReachedSettlementLedger
import Proofs.M4.SourceScheduledSettlement

/-! Every recorded expression sits in one level, and its recorded parent
is an expression that has it as an operand. The operand of a mark is a
plain read, so there is at most one mark above a name. The names of one
level are distinct, so the marks of the level are paid by the marks of
the whole program. -/

namespace RustM4.Configured.SourceReachedSettlement.Marks

open Aeneas.Std katlang_kernel Ownership SourceScheduledTables SourceScheduledSettlement
open SourceAdmission.SourceBranches SourceImage

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}

/-- The recorded parent has this expression as an operand. -/
def Real (g : graph.Graph) (n : graph.Node) (r : scope.Occurrence) : Prop :=
  ∀ m, r.parent = some m → ∃ e xs pos, g.nodes.val[m.val]? = some e ∧
    children g e.term = some xs ∧ address (n,pos) ∈ xs

/-- What the scope builder has recorded so far. -/
structure Recorded (g : graph.Graph) (s : scope.Scopes) : Prop where
  once : ∀ l ∈ s.levels.val, l.occurrences.val.Nodup
  seen : ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, s.sites.val[n.val]? ≠ some none
  edge : ∀ (n : graph.Node) r, s.sites.val[n.val]? = some (some r) → Real g n r

private def Due (g : graph.Graph) : scope.Task → Prop
  | .Visit n r => Real g n r
  | _ => True

private theorem advance {x ts u us} (old : Recorded g s) (due : ∀ y ∈ x :: ts, Due g y)
    (event : Event g p s ts x u us) : Recorded g u ∧ ∀ y ∈ us, Due g y := by
  have first := due x List.mem_cons_self
  have rest : ∀ y ∈ ts, Due g y := fun y hit => due y (List.mem_cons_of_mem _ hit)
  cases event with
  | shared => exact ⟨old,rest⟩
  | present => exact ⟨old,rest⟩
  | last => exact ⟨old,rest⟩
  | @openLevel e a l outer _ jobs slot _ registered =>
    obtain ⟨v,w,cs,_,_,levels,rows,work⟩ := registered.placed
    have kept : ∀ l' ∈ u.levels.val, ∃ k ∈ s.levels.val, l'.occurrences = k.occurrences := by
      intro l' mem
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
        · exact ⟨l',mem,rfl⟩
        exact ⟨l,List.mem_of_getElem? slot.level,rfl⟩
      exact ⟨outer,List.mem_of_getElem? slot.ancestor,rfl⟩
    refine ⟨⟨?_,?_,by rw [registered.sites]; exact old.edge⟩,?_⟩
    · intro l' mem
      obtain ⟨k,hit,same⟩ := kept l' mem
      rw [same]
      exact old.once k hit
    · intro l' mem
      obtain ⟨k,hit,same⟩ := kept l' mem
      rw [same,registered.sites]
      exact old.seen k hit
    intro y hit
    rcases List.mem_append.mp hit with new | hit
    · unfold adopted at work
      split at work
      · obtain ⟨len,each⟩ := work
        obtain ⟨j,atX⟩ := List.mem_iff_getElem?.mp new
        have low := len ▸ (List.getElem?_eq_some_iff.mp atX).choose
        have cap := low.trans_le a.arms.property
        obtain ⟨w,rfl⟩ : ∃ w : Usize, w.val = j := ⟨Usize.ofNatCore j (by
          simp [Usize.max,Usize.numBits] at cap ⊢
          omega),rfl⟩
        cases Option.some.inj (atX.symm.trans (each w _ (List.getElem?_eq_getElem low)))
        trivial
      obtain ⟨targets,_,rfl⟩ := work
      rcases List.mem_append.mp new with front | row
      · rcases List.mem_append.mp front with head | prop
        · obtain ⟨n,_,rfl⟩ := List.mem_map.mp head
          exact fun m h => by cases h
        obtain ⟨_,_,made⟩ := List.mem_filterMap.mp prop
        obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
        obtain ⟨_,_,made⟩ := Option.bind_eq_some_iff.mp made
        split at made
        · cases made
        cases Option.some.inj made
        trivial
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp row
      exact fun m h => by cases h
    exact rest y hit
  | @occurrence n e l r _ next read free here bound record =>
    obtain ⟨v,added,levels⟩ := record.levels
    have room := (List.getElem?_eq_some_iff.mp free).choose
    have fresh : ∀ k ∈ s.levels.val, n ∉ k.occurrences.val :=
      fun k hit mem => old.seen k hit n mem free
    have later : ∀ m : graph.Node, m ≠ n → u.sites.val[m.val]? = s.sites.val[m.val]? := by
      intro m apart
      rw [record.sites,List.getElem?_set_ne fun h => apart (UScalar.eq_of_val_eq h.symm)]
    have mine : u.sites.val[n.val]? = some (some r) := by
      rw [record.sites,List.getElem?_set_self room]
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro l' mem
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact old.once l' mem
      change v.val.Nodup
      rw [added]
      have here := List.mem_of_getElem? here
      exact List.nodup_append.mpr ⟨old.once l here,by simp,by
        intro a hit b one same
        cases List.mem_singleton.mp one
        exact fresh l here (same ▸ hit)⟩
    · intro l' mem m hit
      by_cases same : m = n
      · rw [same,mine]
        simp
      rw [later m same]
      rw [levels] at mem
      rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · exact old.seen l' mem m hit
      change m ∈ v.val at hit
      rw [added] at hit
      rcases List.mem_append.mp hit with hit | hit
      · exact old.seen l (List.mem_of_getElem? here) m hit
      exact (same (List.mem_singleton.mp hit)).elim
    · intro m r' at_
      by_cases same : m = n
      · rw [same,mine] at at_
        cases Option.some.inj (Option.some.inj at_)
        rw [same]
        exact first
      rw [later m same] at at_
      exact old.edge m r' at_
    intro y hit
    rcases List.mem_cons.mp hit with rfl | hit
    · unfold continues at bound
      split at bound
      · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp bound
        unfold below
        split <;> trivial
      cases Option.some.inj bound
      trivial
    exact rest y hit
  | @child n e xs x pos r w w' read order index _ =>
    refine ⟨old,?_⟩
    intro y hit
    rcases List.mem_cons.mp hit with rfl | hit
    · intro m same
      cases Option.some.inj same
      exact ⟨e,xs,pos,read,order,List.mem_of_getElem? index⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · trivial
    exact rest y hit

private theorem trace {xs ts} (start : Recorded g s) (due : ∀ y ∈ xs, Due g y)
    (path : Prefix g p s xs t ts) : Recorded g t ∧ ∀ y ∈ ts, Due g y := by
  induction path with
  | refl => exact ⟨start,due⟩
  | next _ event ih => exact advance ih.1 ih.2 event

private theorem begun {base math} (start : Initial s g p base math) : Recorded g s := by
  obtain ⟨l,u,v,_,_,_,none,_,levels⟩ := start.levels
  have blank : ∀ k ∈ s.levels.val, k.occurrences.val = [] := by
    intro k mem
    rw [levels] at mem
    rcases List.mem_or_eq_of_mem_set mem with mem | rfl
    · rcases List.mem_or_eq_of_mem_set mem with mem | rfl
      · rw [List.eq_of_mem_replicate mem]
        exact none
      exact none
    exact none
  refine ⟨fun k mem => by rw [blank k mem]; exact .nil,fun k mem n hit => ?_,?_⟩
  · rw [blank k mem] at hit
    cases hit
  intro n r read
  rw [start.sites] at read
  cases List.eq_of_mem_replicate (List.mem_of_getElem? read)

private theorem shared {xs ys : List scope.Level}
    (same : List.Forall₂ (fun old now => now.occurrences = old.occurrences) xs ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, y.occurrences = x.occurrences := by
  induction same with
  | nil => simp
  | cons head _ ih =>
    intro y hit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨_,List.mem_cons_self,head⟩
    obtain ⟨x,mem,same⟩ := ih y hit
    exact ⟨x,List.mem_cons_of_mem _ mem,same⟩

/-- The finished walk of the scope builder. -/
theorem recorded {entry} (source : Completion.ScopeOrigins g p entry s) : Recorded g s := by
  obtain ⟨base,math,first,last,_,start,_,_,_,history,_,_,_,_,sites,_,_,flags⟩ := source
  have before : Recorded g first := begun start
  have done : Recorded g last := by
    cases entry with
    | none =>
      change last = first at history
      rw [history]
      exact before
    | some i =>
      obtain ⟨a,_,path⟩ := history
      refine (trace before ?_ path).1
      intro y hit
      cases List.mem_singleton.mp hit
      trivial
  have older := shared (flags.imp fun _ _ eq => by rw [eq])
  refine ⟨fun k mem => ?_,fun k mem => ?_,by rw [sites]; exact done.edge⟩
  · obtain ⟨l,hit,same⟩ := older k mem
    rw [same]
    exact done.once l hit
  obtain ⟨l,hit,same⟩ := older k mem
  rw [same,sites]
  exact done.seen l hit

/-- What the known marks pay for one name. -/
private def share (known : List (Nat × Nat)) (n : Nat) : Nat :=
  ((known.filter fun y => y.1 = n).map Prod.snd).sum

private theorem one_share (y : Nat × Nat) {ns : List graph.Node} (once : ns.Nodup) :
    (ns.map fun n => if y.1 = n.val then y.2 else 0).sum ≤ y.2 := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    obtain ⟨fresh,once⟩ := List.nodup_cons.mp once
    rw [List.map_cons,List.sum_cons]
    split
    · rename_i same
      have none : (ns.map fun n => if y.1 = n.val then y.2 else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro x hit
        obtain ⟨m,mem,rfl⟩ := List.mem_map.mp hit
        rw [ite_eq_right]
        exact fun other => fresh (UScalar.eq_of_val_eq (same.symm.trans other) ▸ mem)
      omega
    have := ih once
    omega

private theorem shares (known : List (Nat × Nat)) {ns : List graph.Node} (once : ns.Nodup) :
    (ns.map fun n => share known n.val).sum ≤ (known.map Prod.snd).sum := by
  induction known with
  | nil => simp [share]
  | cons y known ih =>
    have split : (fun n : graph.Node => share (y :: known) n.val) =
        fun n => (if y.1 = n.val then y.2 else 0) + share known n.val := by
      funext n
      unfold share
      by_cases same : y.1 = n.val <;> simp [same]
    rw [split,List.sum_map_add,List.map_cons,List.sum_cons]
    have := one_share y once
    omega

/-- Marks that are paid once fit into a counter. -/
theorem weighed {n : Nat} (ledger : Ledger g n) (small : n ≤ 4294967295) (kept : Recorded g s) :
    Weighed g s := by
  obtain ⟨plain,known,all,sum⟩ := ledger
  have operand : ∀ {n m : graph.Node} {r e x l q}, s.sites.val[n.val]? = some (some r) →
      r.parent = some m → g.nodes.val[m.val]? = some e → e.term = .Grace x l q → n = x := by
    intro n m r e x l q read above stored mark
    obtain ⟨e',xs,pos,again,order,hit⟩ := kept.edge n r read m above
    cases Option.some.inj (stored.symm.trans again)
    rw [mark] at order
    cases Option.some.inj order
    have same := congrArg Prod.fst (List.mem_singleton.mp hit)
    cases pos <;> exact same
  have pick : ∀ n : graph.Node, ∃ a b, Marked g s n a b ∧ a + b ≤ share known n.val := by
    intro n
    by_cases held : ∃ r m e x l q, s.sites.val[n.val]? = some (some r) ∧ r.parent = some m ∧
        g.nodes.val[m.val]? = some e ∧ e.term = .Grace x l q
    · obtain ⟨r,m,e,x,l,q,read,above,stored,mark⟩ := held
      refine ⟨l.val + 0,q.val + 0,.next read above stored mark (.ends fun r' m' e' read' above'
        stored' x' l' q' mark' => ?_),?_⟩
      · obtain ⟨c,k,atX,bare⟩ := plain e' (List.mem_of_getElem? stored') x' l' q' mark'
        rw [← operand read' above' stored' mark',stored] at atX
        cases Option.some.inj atX
        rw [mark] at bare
        cases bare
      have entry := all e (List.mem_of_getElem? stored) x l q mark
      rw [← operand read above stored mark] at entry
      unfold share
      exact List.single_le_sum (by simp) _
        (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨entry,by simp⟩,rfl⟩)
    exact ⟨0,0,.ends fun r m e read above stored x l q mark =>
      held ⟨r,m,e,x,l,q,read,above,stored,mark⟩,Nat.zero_le _⟩
  choose left right marked bound using pick
  have platform := RustM3.Driver.platform
  refine ⟨left,right,marked,fun l hit => ?_⟩
  have total := shares known (kept.once l hit)
  have one : (l.occurrences.val.map left).sum ≤
      (l.occurrences.val.map fun n => share known n.val).sum :=
    List.sum_le_sum fun n _ => (Nat.le_add_right _ _).trans (bound n)
  have two : (l.occurrences.val.map right).sum ≤
      (l.occurrences.val.map fun n => share known n.val).sum :=
    List.sum_le_sum fun n _ => (Nat.le_add_left _ _).trans (bound n)
  constructor <;> omega

/-- The marks of every admitted opening fit into the two counters. -/
theorem input_weighed (actions : Expansion.ParserJobs.Actions) {l : Loaded}
    (input : Schedule.Input l) {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) : Weighed a.program a.scopes := by
  obtain ⟨_,_,call,first,_⟩ := Schedule.initial_lookup actions input
  cases Result.ok_injective (call.symm.trans start)
  rw [(opened start).1]
  exact weighed (input_ledger actions input) (by omega) (recorded first.owners)

end RustM4.Configured.SourceReachedSettlement.Marks
