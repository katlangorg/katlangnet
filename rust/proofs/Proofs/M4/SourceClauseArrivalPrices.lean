import Proofs.M4.SourceClauseArrivalSuffix
import Proofs.M4.SourceSettlingLists
import Proofs.M4.SourceClauseArrivalCredit
import Proofs.M4.SourceClauseArrivalVisits

/-! A price for each marked pattern address. New addresses receive only
the charge of their disjoint expansion. Old marks retain their price. -/

namespace RustM4.Configured.SourceClauseArrival

open Aeneas.Std katlang_kernel RustM3.Projection Ownership SourceEntering HeadLists
open SourceAdmission SourceAdmission.SourceBranches SourceAdmission.SourceBranches.Expansion

local infixl:65 (priority := high) " + " => HAdd.hAdd

variable {g h a source : graph.Graph} {s : scope.Scopes} {cost : Nat → Nat} {p extra : Nat}

def EmptyAtZero (g : graph.Graph) :=
  ∃ v, g.patterns.val[(0#usize : Usize).val]? = some v ∧ v.val = []

private theorem frontier_cost {front slots} (allowed : Available g front slots) :
    ∃ w, total w (slotsOf g) ≤ total (width g) slots ∧
      (∀ i ∈ front, Sized g w i) ∧ (∀ i, i ∉ front → w i = 0) := by
  obtain ⟨k,le,each⟩ := allowed.account
  refine ⟨fun i => if i ∈ front then k i else 0,
    ((prior% ScopeForestBudget Ownership.HeadLists.reserve) List.nodup_range k front).trans le,
    fun i hit => ?_,fun _ h => ite_eq_right h⟩
  obtain ⟨v,xs,read,tree,size⟩ := each i hit
  exact ⟨v,xs,read,tree,by simp [size,hit]⟩

private theorem plus (f k : Nat → Nat) (xs : List Nat) :
    total (fun i => f i + k i) xs = total f xs + total k xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢; omega

private theorem trim {m n} (f : Nat → Nat) (le : m ≤ n) :
    total (fun i => if i < m then f i else 0) (List.range n) = total f (List.range m) := by
  induction n,le using Nat.le_induction with
  | base =>
    exact congrArg List.sum (List.map_congr_left fun i mem => ite_eq_left (List.mem_range.mp mem))
  | succ n le ih =>
    rw [List.range_succ,total,List.map_append,List.sum_append]
    simpa [not_lt.mpr le,total] using ih

private theorem initial_cost {l : Loaded} (input : Schedule.Input l) :
    ∃ cost, Charges l.program cost ∧ total cost (slotsOf l.program) ≤ 134217728 := by
  have actions := ParserJobs.source_parser_actions
  have safe := (SourceSettling.Order.input_ordered actions input).2
  let g := l.program
  let front := (slotsOf g).filter fun i => decide (i ∉ Absent.Forest.edges g)
  have both : ∀ i, i ∈ front ↔ i < g.patterns.val.length ∧ i ∉ Absent.Forest.edges g := by
    intro i
    simp [front,slotsOf]
  have entry : Available g front (slotsOf g) := by
    refine ⟨?_,?_,List.nodup_range,fun _ => List.mem_range.mp⟩
    · rw [Absent.Forest.all_edges,List.nodup_append]
      refine ⟨List.nodup_range.filter _,safe.unique,?_⟩
      rintro i active _ kid rfl
      exact ((both i).mp active).2 kid
    rw [Absent.Forest.all_edges]
    intro i hit
    apply List.mem_range.mpr
    rcases List.mem_append.mp hit with used | kid
    · exact ((both i).mp used).1
    exact safe.bounded i kid
  obtain ⟨w,small,each,_⟩ := frontier_cost entry
  refine ⟨w,fun i hit => ?_,?_⟩
  · have clear : Absent.Forest.Clear g i.val := by
      obtain ⟨a,mem,rfl|⟨b,arm,rfl⟩⟩ := hit
      · exact (safe.stored _ mem).head
      exact (safe.stored _ mem).arms _ arm
    obtain ⟨v,ys,read,tree,eq⟩ := each _ ((both _).mpr clear)
    exact ⟨ys,⟨v,read,tree⟩,eq.le⟩
  have size := (Schedule.initial_counts actions input).2.2.2
  rw [all_widths] at small
  unfold HostRules.linkUnits at size
  unfold g at small
  omega

structure Wallet (s : scope.Scopes) (g : graph.Graph) (p extra : Nat) : Prop where
  blank : EmptyAtZero g
  paid : ∃ w, Charges g w ∧ BinderCredit s w ∧
    13 * total w (slotsOf g) + 2 * p ≤ 13 * (268435456 + extra) + 2 * 3187751280

theorem Wallet.budget (wallet : Wallet s g p extra)
    (bound : 2 * extra + 1517717460 ≤ Usize.max) :
    ∃ w, HeadBudget g w ∧ BinderCredit s w := by
  obtain ⟨w,each,marks,spent⟩ := wallet.paid
  exact ⟨w,⟨by unfold slotsOf at spent; omega,each⟩,marks⟩

private theorem Wallet.grow {t cap profile d unit q} (wallet : Wallet s g p extra)
    (read : parser.parse t cap profile = .ok d)
    (clean : d.diagnostics.errors.val = 0)
    (index : Words.Indexed g.names) (fit : Lowering.Budget unit g t d)
    (call : lower.append unit t d g = .ok (Lowering.baseOf unit g,h))
    (keep : g.patterns.val <+: h.patterns.val) (paid : q + 380 * t.val.length + 301 ≤ p)
    (marks : s.indexed.val.length ≤ g.patterns.val.length) : Wallet s h q extra := by
  obtain ⟨v,zero,nil⟩ := wallet.blank
  obtain ⟨f,heads,credit,spent⟩ := wallet.paid
  have low : ∀ i, DeclaredHead g i → i.val < g.patterns.val.length := by
    intro i used
    obtain ⟨_,⟨_,hit,_⟩,_⟩ := heads i used
    exact (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨slots,front,available,after,fee,declared⟩ := Suffix.frontier read clean
    ((List.getElem?_eq_some_iff.mp zero).choose) low index fit call keep
  obtain ⟨k,small,each,_⟩ := frontier_cost available
  let prev := fun i => if i < g.patterns.val.length then f i else 0
  refine ⟨⟨_,Clauses.CopyWalk.at_old keep zero,nil⟩,fun i => prev i + k i,?_,?_,?_⟩
  · intro i used
    rcases declared i used with (empty|⟨j,same,was⟩)|new
    · have eq : i = 0#usize := UScalar.eq_of_val_eq empty
      subst i
      exact ⟨[],⟨_,Clauses.CopyWalk.at_old keep zero,by rw [nil]; exact .empty⟩,Nat.zero_le _⟩
    · cases UScalar.eq_of_val_eq same
      obtain ⟨xs,entry,le⟩ := heads _ was
      refine ⟨xs,extend_heads keep entry,?_⟩
      simp only [prev,ite_eq_left (low _ was)]
      omega
    obtain ⟨_,xs,hit,tree,size⟩ := each _ new
    exact ⟨xs,⟨_,hit,tree⟩,size.le.trans (Nat.le_add_left _ _)⟩
  · obtain ⟨ids,once,seen,bound⟩ := credit
    refine ⟨ids,once,seen,bound.trans (List.sum_le_sum fun i mem => ?_)⟩
    have inside := (List.getElem?_eq_some_iff.mp (seen i mem)).choose.trans_le marks
    simp [prev,inside]
  · rw [plus,show total prev (slotsOf h) = total f (slotsOf g) from trim f keep.length_le]
    omega

private theorem Wallet.same (wallet : Wallet s g p extra) (ps : h.patterns = g.patterns)
    (old : ∀ i, DeclaredHead h i → DeclaredHead g i) : Wallet s h p extra := by
  obtain ⟨v,read,nil⟩ := wallet.blank
  obtain ⟨w,heads,marks,bound⟩ := wallet.paid
  refine ⟨⟨v,by rw [ps]; exact read,nil⟩,w,?_,marks,by rwa [slotsOf,ps]⟩
  intro i hit
  obtain ⟨xs,get,le⟩ := heads i (old i hit)
  exact ⟨xs,extend_heads (by rw [ps]) get,le⟩

private theorem Wallet.edit (wallet : Wallet s g p extra) {i : graph.Instance} {x y}
    (read : g.bodies.val[i.val]? = some x) (ps : h.patterns = g.patterns)
    (bs : h.bodies.val = g.bodies.val.set i.val y)
    (params : y.parameters = x.parameters) (arms : y.arms = x.arms) : Wallet s h p extra := by
  apply wallet.same ps
  rintro k ⟨z,mem,hit⟩
  rw [bs] at mem
  rcases List.mem_or_eq_of_mem_set mem with old | rfl
  · exact ⟨z,old,hit⟩
  rw [params,arms] at hit
  exact ⟨x,List.mem_of_getElem? read,hit⟩

theorem Trail.budget (path : Trail source a g p)
    (blank : EmptyAtZero a) (kept : source.patterns.val <+: a.patterns.val)
    (prior : Charges source cost) (current : Charges a cost)
    (credit : BinderCredit s cost) (marks : s.indexed.val.length ≤ a.patterns.val.length)
    (paid : total cost (slotsOf a) ≤ 268435456 + extra) : Wallet s g p extra := by
  induction path with
  | @start base item n x q first _ read limit =>
    have own : Wallet s base q extra := by
      refine ⟨by rwa [EmptyAtZero,first.patterns],cost,?_,credit,?_⟩
      · rintro i ⟨y,mem,used⟩
        obtain ⟨k,get⟩ := List.mem_iff_getElem?.mp mem
        have lists : a.patterns.val <+: base.patterns.val := by rw [first.patterns]
        by_cases low : k < a.bodies.val.length
        · have original := List.getElem?_eq_getElem low
          cases Option.some.inj (get.symm.trans (first.saved.2.2.1 _ _ original))
          obtain ⟨xs,hit,le⟩ := current i ⟨_,List.getElem_mem low,used⟩
          exact ⟨xs,extend_heads lists hit,le⟩
        obtain ⟨xs,hit,le⟩ := prior i
          ((first.copied k y (Nat.le_of_not_gt low) get).2 i used)
        exact ⟨xs,extend_heads (kept.trans lists) hit,le⟩
      unfold slotsOf at paid ⊢
      rw [first.patterns]
      omega
    exact own.edit (y := {x with pending := false}) read rfl (RustM3.write_val _ _ _) rfl rfl
  | spend _ _ ih =>
    obtain ⟨w,heads,ok,small⟩ := ih.paid
    exact ⟨ih.blank,w,heads,ok,by omega⟩
  | words _ _ ih => exact ih.same rfl fun _ hit => hit
  | @mark _ _ _ _ unit _ edit ih =>
    obtain ⟨_,_,read,rfl,set⟩ := edit
    cases unit <;> exact ih.edit read rfl set rfl rfl
  | @splice _ _ _ _ x _ _ _ edit ih =>
    cases sel : x.holder with
    | none | some =>
      rw [sel] at edit
      obtain ⟨_,_,_,rfl,_⟩ := edit
      exact ih.same rfl fun _ hit => hit
  | append path _ _ read clean index fit call stay room ih =>
    have len := (prior% SourceEnteringRested Configured.SourceEntering.Extends.size) path.keeps
    have lists := List.prefix_iff_getElem?.mpr fun i low =>
      stay.2.2.2.2.2.1 i _ (List.getElem?_eq_getElem low)
    exact ih.grow read clean index fit call lists room (marks.trans len.2.2.1)

/-- The measured excess is on the accepted graph, before the second
load. The credit and every expansion exist independently of its size. -/
theorem names (facts : SourceScheduledChecks.Standings)
    {t cap profile ops policy table} (fit : CallerTables.Fits ops (some table))
    (legal : ¬Loading.Over t (some table)) {a : Analysis}
    (call : with_modules t cap profile ops policy (some table) = .ok a)
    (admitted : a.admission = some .Admitted)
    {l} (acquired : acquire t a.document profile ops policy (some table) = .ok l)
    (first : Analyzed l a) {place body} (result : Outcome l.program a place g body) :
    ∃ seen, Visits a.program (changed l a) seen ∧
      ∃ w, Charges g w ∧ BinderCredit a.scopes w ∧
        2 * total w (slotsOf g) ≤ 2 * repeats a.program seen + 1517717460 := by
  obtain ⟨f,old,small⟩ := initial_cost first.input
  obtain ⟨k,seen,walk,amount,extra⟩ := first.changed_cost
  have storage := (accepted_size call admitted).2
  unfold HostRules.linkUnits at storage
  have over := walk.charge
  let prev := fun i => if i < l.program.patterns.val.length then f i else 0
  let w := fun i => prev i + k i
  have bound : total w (slotsOf a.program) ≤ 268435456 + repeats a.program seen := by
    unfold w
    rw [plus,show total prev (slotsOf a.program) = total f (slotsOf l.program) from
      trim f first.patterns.length_le]
    omega
  have earlier : HeadBudget l.program f :=
    ⟨by have := RustM3.Driver.platform; unfold slotsOf at small; omega,old⟩
  have orig : Charges l.program w := by
    intro i hit
    obtain ⟨xs,⟨v,entry,tree⟩,le⟩ := old i hit
    refine ⟨xs,⟨v,entry,tree⟩,?_⟩
    simp only [w,prev,ite_eq_left (List.getElem?_eq_some_iff.mp entry).choose]
    omega
  have current : Charges a.program w := by
    intro i used
    by_cases prior : DeclaredHead l.program i
    · obtain ⟨xs,head,le⟩ := orig i prior
      exact ⟨xs,extend_heads first.patterns head,le⟩
    obtain ⟨x,hit,kind⟩ := used
    rcases kind with rfl | ⟨arm,mem,rfl⟩
    · obtain ⟨xs,head,le⟩ := extra x hit prior
      exact ⟨xs,head,le.trans (Nat.le_add_left _ _)⟩
    have listed : Access.Placement.retained x ∈ l.program.bodies.val.map Access.Placement.retained :=
      first.same.fields ▸ List.mem_map_of_mem hit
    obtain ⟨y,mem',eq⟩ := List.mem_map.mp listed
    have arms : y.arms = x.arms := (congrArg (·.arms) eq :)
    exact (prior ⟨y,mem',.inr ⟨arm,by rw [arms]; exact mem,rfl⟩⟩).elim
  have credit := accepted_credit facts fit legal call admitted l acquired earlier
    (fun i low => by simp [w,prev,low]) current
  obtain ⟨_,⟨v,read,empty⟩,_⟩ := SourceRecording.loaded_empty first.input
  have blank : EmptyAtZero a.program := ⟨_,Clauses.CopyWalk.at_old first.patterns read,empty⟩
  obtain ⟨_,path⟩ := result.trail
  have wallet := path.budget blank first.patterns orig current credit result.old.indexed bound
  obtain ⟨price,lists,paid,cap⟩ := wallet.paid
  exact ⟨seen,walk,price,lists,paid,by omega⟩

end RustM4.Configured.SourceClauseArrival
