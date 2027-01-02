import Proofs.M4.SourceKeepingNoted
import Proofs.M4.SourceKeepingDetect
import Proofs.M4.SourceKeepingCaptures
import Proofs.M4.SourceKeepingCarried

/-! The names of all parameter lists of a resolved program, each once in its list, fit into one
table with the captures of the scopes. A list that a loaded or a detected body had is used once at
most, so all these lists together are at most as long as the table. The rewrite paid for each name
of any other list. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas Aeneas.Std Result katlang_kernel RustM2
open Access.Root
open Ownership (Aligned Entry)
open Ownership.HeadLists
open Absent.Forest (edges all_edges)
open SourceRecording (Shut Sited Row)
open SourceReplaying (Assured RowRoom source_choice_elects source_choice_suffices source_choice_lists)
open SourceScheduledSettlement (opened)
open SourceAdmission.SourceBranches
open SourceSettling (expansion_kept)

variable {l : Loaded} {a b : Analysis} {k : «structure».solve.Layers} {m n : budget.Meter}
  {g h : graph.Graph} {t : overlay.Map} {c : signature.Selection} {e o : reports.Reports}

/-! ## Counting -/

private theorem picked (P : Nat → Prop) [DecidablePred P] (w : Nat → Nat) (xs : List Nat) :
    (xs.map fun i => if P i then w i else 0).sum =
      ((xs.filter fun i => decide (P i)).map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases h : P x <;> simp [h]

/-- Different pairs with an entry each are at most as many as the entries. -/
private theorem pairs_few {α : Type} {t : scope.Index α} (table : Aligned t) {xs : List (Nat × Nat)}
    (once : xs.Nodup) (all : ∀ x ∈ xs, ∃ (i j : Usize) (z : α), i.val = x.1 ∧ j.val = x.2 ∧ Entry t i j z) :
    xs.length ≤ t.entries.val.length := by
  have inj : Function.Injective fun x : Nat × Nat => [x.1,x.2] := by
    rintro ⟨_,_⟩ ⟨_,_⟩ eq
    simpa using eq
  have part := (once.map inj).subperm
    (l₂ := t.keys.keys.val.map fun key => key.symbols.val.map (·.val)) (by
      intro y hit
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp hit
      obtain ⟨i,j,z,one,two,u,key,read,symbols,_⟩ := all x mem
      exact List.mem_map.mpr ⟨key,List.mem_of_getElem? read,by simp [symbols,one,two]⟩)
  have := part.length_le
  rw [List.length_map,List.length_map,table.size] at this
  exact this

private theorem binders_few (ys : List graph.Pattern) : (binders ys).length ≤ ys.length :=
  (List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)

private theorem binders_mem {ys : List graph.Pattern} {x : Nat} (hit : x ∈ binders ys) :
    ∃ p ∈ ys, ∃ b, p.kind = .Bind b ∧ b.name.val = x := by
  obtain ⟨p,mem,eq⟩ := List.mem_filterMap.mp (List.mem_dedup.mp hit)
  refine ⟨p,mem,?_⟩
  cases kind : p.kind <;> rw [kind] at eq <;> dsimp only at eq <;> cases eq
  exact ⟨_,rfl,rfl⟩

/-! ## The lists of a detected program -/

/-- The lists that no other list names. -/
private def roots (g : graph.Graph) : List Nat := (slotsOf g).filter fun i => decide (i ∉ edges g)

/-- The flat forms of the roots together are at most as long as the whole table. -/
private theorem roots_sized (once : (edges g).Nodup)
    (inside : ∀ i ∈ edges g, i < g.patterns.val.length) :
    ∃ cost, Ownership.total cost (roots g) ≤ (g.patterns.val.map fun v => v.val.length).sum ∧
      ∀ i ∈ roots g, Sized g cost i := by
  have space : Available g (roots g) (slotsOf g) := by
    refine ⟨?_,?_,List.nodup_range,fun i hit => List.mem_range.mp hit⟩
    · rw [all_edges]
      refine List.nodup_append.mpr ⟨List.nodup_range.filter _,once,?_⟩
      rintro i root _ kid rfl
      exact of_decide_eq_true (List.mem_filter.mp root).2 kid
    · rw [all_edges]
      intro i hit
      rcases List.mem_append.mp hit with root | kid
      · exact (List.mem_filter.mp root).1
      · exact List.mem_range.mpr (inside i kid)
  obtain ⟨cost,small,sized⟩ := space.account
  rw [all_widths] at small
  exact ⟨cost,small,sized⟩

/-- Each body of the detected program has a root as its list. -/
private theorem Reached.rooted (R : Reached l a b k m g t h c n e o) (q : Assured) :
    (edges g).Nodup ∧ (∀ i ∈ edges g, i < g.patterns.val.length) ∧
      ∀ x ∈ g.bodies.val, x.parameters.val ∈ roots g := by
  have handles := SourceReplaying.source_detected_handles q.narrow q.few R.chosen.toMapped R.fine
  obtain ⟨news,more⟩ := R.found.patterns
  have flat := R.found.flat
  obtain ⟨settled,x,extend,detect,_⟩ := R.chosen.toMapped
  have safe : Absent.Forest.Safe a.program := by
    obtain ⟨input,⟨_,start⟩,_⟩ := settled
    rw [(opened start).1]
    exact (SourceSettling.Order.input_ordered Expansion.ParserJobs.source_parser_actions input).2
  have renamed := detected_lists (detect R.fine)
  have plain : ∀ v ∈ news, children v.val = [] := by
    intro v hit
    obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp hit
    have here : g.patterns.val[a.program.patterns.val.length+j]? = some v := by
      rw [← more,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      exact read
    have all := flat _ v (Nat.le_add_right _ _) here
    refine List.filterMap_eq_nil_iff.mpr fun p mem => ?_
    obtain ⟨b,kind⟩ := all p mem
    simp [Patterns.child,kind]
  have same : edges g = edges a.program := by
    unfold edges
    rw [← more,List.flatMap_append,List.flatMap_eq_nil_iff.mpr plain,List.append_nil]
  have longer : a.program.patterns.val.length ≤ g.patterns.val.length := by rw [← more]; simp
  refine ⟨same ▸ safe.unique,fun i hit => (safe.bounded i (same ▸ hit)).trans_le longer,
    fun x hit => List.mem_filter.mpr ⟨List.mem_range.mpr ?_,decide_eq_true ?_⟩⟩
  · exact (handles.bodies x hit).2.2.1
  · rw [same]
    rcases renamed.lists x hit with ⟨y,mem,eq⟩ | new
    · rw [eq]
      exact (safe.stored y mem).head.2
    · exact fun kid => absurd (safe.bounded _ kid) (by omega)

/-! ## The lists of a resolved program -/

/-- Each body has the list of a detected body, or one table of at most 16777216 entries has an entry
for the body and each name of its list. -/
private theorem Reached.lifted (R : Reached l a b k m g t h c n e o) (q : Assured)
    (clear : b.meter.failure = none) :
    ∃ r : rewrite.Rewrites, Aligned r.lifted ∧ r.lifted.entries.val.length ≤ 16777216 ∧
      ∀ (i : graph.Instance) x, b.program.bodies.val[i.val]? = some x →
        (∃ y ∈ g.bodies.val, x.parameters = y.parameters) ∨ Lifted h r i x.parameters := by
  have bodies : h.bodies = g.bodies := by rw [R.more.program]
  have run := R.rewrote
  by_cases done : c.finished = true
  · have limit := (source_choice_suffices q).limit _ _ _ _ _ _ _ _ _ _ _ R.chosen R.fine
    obtain ⟨sited,blank⟩ := R.unplaced
    have known : ∀ p ∈ c.plans.val, ∃ v ys, h.patterns.val[p.parameters.val]? = some v ∧
        Patterns.Expansion h v.val ys := fun p hit => by
      obtain ⟨v,ys,read,flat,_⟩ := source_choice_lists q R.chosen R.fine p.parameters
        (.inr ⟨done,p,hit,rfl⟩)
      exact ⟨v,ys,read,flat⟩
    have last := ((notes (S := fun _ => False) (N := h.nodes.val.length) (P := 16777216)
      (Q := fun _ => True) (g0 := g) le_rfl (fun _ _ => trivial) known (R.unpaid q done)).applied
        (fun _ ⟨⟨T,K⟩,note⟩ => ⟨⟨T,K.same rfl rfl⟩,⟨note.table,note.paid,note.patterns,note.lists⟩⟩)
        (fun _ => ((source_choice_elects q).elected _ _ _ _ _ _ _ _ _ _ _ R.chosen done).nodes)
        (fun e new => ⟨⟨.start sited blank,blank_kept new⟩,by
          have note := (SourceRenewing.blank_booked (K := fun _ => True) (p := h) new).1
          have zero := (SourceRenewing.blank_booked (K := fun _ => True) (p := h) new).2
          refine ⟨note.lifted,?_,rfl,fun _ i x read => .inl ⟨x,?_,rfl⟩⟩
          · unfold SourceRenewing.spent at zero
            unfold SourceRenewing.left
            omega
          · exact List.mem_of_getElem? (bodies ▸ read)⟩) run).2
    refine ⟨_,last.table,?_,last.lists clear⟩
    have := last.paid
    omega
  · unfold katlang_kernel.rewrite.apply at run
    obtain ⟨_,_,run⟩ := returned run
    rw [ite_eq_right done] at run
    have one : h = b.program := congrArg (fun p => p.2.1) (Result.ok_injective run)
    obtain ⟨r,new⟩ : ∃ r, rewrite.Rewrites.empty = .ok r := ⟨_,‹_›⟩
    have note := (SourceRenewing.blank_booked (K := fun _ => True) (p := h) new).1
    have zero := (SourceRenewing.blank_booked (K := fun _ => True) (p := h) new).2
    refine ⟨r,note.lifted,?_,fun i x read => .inl ⟨x,?_,rfl⟩⟩
    · unfold SourceRenewing.spent at zero
      omega
    · rw [← one,bodies] at read
      exact List.mem_of_getElem? read

/-- **The names of all parameter lists fit into one table**, on both address widths. A list of a
detected body pays for its patterns, and any other list for its names. -/
theorem source_kept_names (q : Assured) (rows : RowRoom) (state : Stood l a b) : Named b := by
  classical
  obtain ⟨_,_,g,_,_,_,_,_,_,R⟩ := reached q rows state
  obtain ⟨once,inside,rooted⟩ := R.rooted q
  obtain ⟨cost,small,sized⟩ := roots_sized once inside
  have sum := (SourceSettling.source_detected_lists q.narrow q.few R.chosen.toMapped R.fine).2
  obtain ⟨r,table,few,all⟩ := R.lifted q state.clear
  have uses := (SourceRecording.recorded R.chosen.toSettled).2
  have C := R.carried (S := fun _ => False) q nofun fun x hit n use => (uses x hit n use).stored
  have patterns := R.done.patterns
  have more : g.patterns.val <+: b.program.patterns.val := by rw [patterns]; exact R.more.patterns
  let fresh : Nat → Prop := fun k => k ∉ roots g ∧ ∃ x ∈ b.program.bodies.val, x.parameters.val = k
  have each : ∀ k, ∃ (i : Usize) (ys : List graph.Pattern), fresh k →
      (∃ x, b.program.bodies.val[i.val]? = some x ∧ x.parameters.val = k) ∧
      (∃ v, b.program.patterns.val[k]? = some v ∧ Patterns.Expansion b.program v.val ys) ∧
      ∀ p ∈ ys, ∀ b, p.kind = .Bind b → ∃ z, Entry r.lifted i b.name z := by
    intro k
    by_cases new : fresh k
    swap
    · exact ⟨0#usize,[],fun yes => absurd yes new⟩
    obtain ⟨apart,x,hit,rfl⟩ := new
    obtain ⟨j,read⟩ := List.mem_iff_getElem?.mp hit
    have low := (List.getElem?_eq_some_iff.mp read).choose
    have top := b.program.bodies.property
    obtain ⟨i,rfl⟩ : ∃ i : Usize, i.val = j := ⟨Usize.ofNatCore j (by
      simp [Usize.max,Usize.numBits] at top ⊢
      omega),rfl⟩
    rcases all i x read with ⟨y,mem,eq⟩ | ⟨v,ys,at_,flat,names⟩
    · exact absurd (eq ▸ rooted y mem) apart
    · exact ⟨i,ys,fun _ => ⟨⟨x,read,rfl⟩,⟨v,by rw [patterns]; exact at_,
        SourceScheduledRewriting.expansion_same patterns flat⟩,names⟩⟩
  choose owner walk spec using each
  refine ⟨fun k => (if k ∈ roots g then cost k else 0) +
    if fresh k then (binders (walk k)).length else 0,fun i _ x at_ => ?_,?_⟩
  · have hit := List.mem_of_getElem? at_
    obtain ⟨v,ys,read,tree,_⟩ := C.lists x hit
    refine ⟨v,ys,read,tree,?_⟩
    dsimp only
    by_cases root : x.parameters.val ∈ roots g
    · rw [ite_eq_left root]
      obtain ⟨v',ps,read',tree',size⟩ := sized _ root
      have here := (List.prefix_iff_getElem?.mp more _ (List.getElem?_eq_some_iff.mp read').choose).trans
        ((List.getElem?_eq_getElem _).symm.trans read')
      cases Option.some.inj (read.symm.trans here)
      have same := tree.unique (expansion_kept more tree')
      have := binders_few ys
      rw [same] at this ⊢
      omega
    · have here : fresh x.parameters.val := ⟨root,x,hit,rfl⟩
      rw [ite_eq_right root,ite_eq_left here]
      obtain ⟨_,⟨v',read',tree'⟩,_⟩ := spec _ here
      cases Option.some.inj (read.symm.trans read')
      rw [tree.unique tree']
      omega
  · rw [List.sum_map_add,picked,picked]
    have part (P : Nat → Prop) [DecidablePred P] :
        ((List.range b.program.patterns.val.length).filter fun i => decide (P i)).Nodup :=
      List.nodup_range.filter _
    have one : (((List.range b.program.patterns.val.length).filter
        fun i => decide (i ∈ roots g)).map cost).sum ≤ Ownership.total cost (roots g) :=
      Ownership.subcost ((part _).subperm fun i hit =>
        of_decide_eq_true (List.mem_filter.mp hit).2) cost
    have two := pairs_few table (xs := ((List.range b.program.patterns.val.length).filter
        fun i => decide (fresh i)).flatMap fun i => (binders (walk i)).map fun x => ((owner i).val,x))
      (by
        refine List.nodup_flatMap.mpr ⟨fun i _ => (List.nodup_dedup _).map fun _ _ eq =>
          (Prod.mk.inj eq).2,?_⟩
        refine (part fresh).imp_of_mem fun {i j} left right ne => ?_
        intro x first second
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp first
        obtain ⟨_,_,eq⟩ := List.mem_map.mp second
        obtain ⟨⟨y,read,one⟩,_⟩ := spec i (of_decide_eq_true (List.mem_filter.mp left).2)
        obtain ⟨⟨z,read',two⟩,_⟩ := spec j (of_decide_eq_true (List.mem_filter.mp right).2)
        rw [(Prod.mk.inj eq).1] at read'
        cases Option.some.inj (read.symm.trans read')
        exact ne (one.symm.trans two))
      (by
        intro x hit
        obtain ⟨i,mem,hit⟩ := List.mem_flatMap.mp hit
        obtain ⟨name_,inside,rfl⟩ := List.mem_map.mp hit
        obtain ⟨_,_,names⟩ := spec i (of_decide_eq_true (List.mem_filter.mp mem).2)
        obtain ⟨p,at_,b,kind,rfl⟩ := binders_mem inside
        obtain ⟨z,seen⟩ := names p at_ b kind
        exact ⟨_,_,z,rfl,rfl,seen⟩)
    rw [List.length_flatMap] at two
    simp only [List.length_map] at two
    have half : 2 * b.scopes.captures.entries.val.length ≤ Usize.max := by
      obtain ⟨input,⟨old,start⟩,run⟩ := R.chosen.toSettled
      rw [(Ownership.Settlement.tracks run).captures]
      exact begin_captures input start
    have platform := RustM3.Driver.platform
    omega

end RustM4.Configured.SourceKeeping
