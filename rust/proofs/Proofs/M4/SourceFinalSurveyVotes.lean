import Proofs.M4.SourceReplayingBegin

/-! A returned vote has already passed both checked additions. Its new
weights are machine words. Only its place and source are used to pick
the inputs, so there is no need to sum weights of shared fallbacks. -/

namespace RustM4.Configured.SourceFinalSurvey

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open Access.Root SourceScheduledResolution
open katlang_kernel.«structure».inputs (Votes Vote)

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {d : Nat}
  {v u : Votes} {m : Nat} {key : Usize}

private def Ballots (g : graph.Graph) (m : Nat) (v : Votes) :=
  Tally g v m Usize.max Usize.max ∧ Placed v

private theorem weighted {x y : Vote} {l r : Usize} (run : Vote.weight x l r = .ok y) :
    y.place = x.place ∧ y.first = x.first := by
  unfold Vote.weight at run
  obtain ⟨o,_,run⟩ := returned run
  obtain ⟨p,_,run⟩ := returned run
  cases o with
  | none => simp at run
  | some _ =>
    cases p with
    | none => simp at run
    | some _ => cases Result.ok_injective run; exact ⟨rfl,rfl⟩

private theorem marks_placed (m : Nat) (g : graph.Graph) (s : scope.Scopes) (key : Usize) :
    ∀ n v, Ballots g m v → key.val < v.values.val.length →
      Returns (Ballots g m) (Votes.record_loop n v g s key) := by
  apply Votes.record_loop.fixpoint_induct g s key
    (motive := fun loop => ∀ n v, Ballots g m v → key.val < v.values.val.length →
      Returns (Ballots g m) (loop n v))
  · frame_admissible
  intro loop ih n v h low u run
  dsimp only at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some r =>
    cases above : r.parent <;> simp only [above] at run
    · cases Result.ok_injective run; exact h
    obtain ⟨e,_,run⟩ := returned run
    cases term : e.term <;> simp only [term] at run <;>
      try (cases Result.ok_injective run; exact h)
    obtain ⟨⟨w,back⟩,edit,run⟩ := returned run
    obtain ⟨⟨_,_⟩,known,read,rfl⟩ := finishes (vote_edit low)
    cases Result.ok_injective (known.symm.trans edit)
    obtain ⟨x,weight,run⟩ := returned run
    obtain ⟨place,first⟩ := weighted weight
    have mem := List.mem_of_getElem? read
    refine ih _ _ ⟨h.1.write le_rfl le_rfl (by scalar_tac) (by scalar_tac) ?_,h.2.write ?_⟩
      (by simpa [RustM3.write_val] using low) u run
    · rw [first]; exact h.1.first w mem
    · rw [place]; exact h.2.places w mem

private theorem id_placed {word : graph.Name} (h : Placed v) (room : v.values.val.length < Usize.max)
    (run : Votes.id v word = .ok (key,u)) : Placed u := by
  unfold Votes.id at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | some k => cases Result.ok_injective run; exact h
  | none =>
    obtain ⟨⟨_,i⟩,_,run⟩ := returned run
    obtain ⟨x,new,run⟩ := returned run
    cases Result.ok_injective new
    obtain ⟨w,push,eq⟩ := RustM2.push v.values
      (⟨word,none,false,0#usize,0#usize,0#usize⟩ : Vote) room
    obtain ⟨w',again,run⟩ := returned run
    cases Result.ok_injective (push.symm.trans again)
    cases Result.ok_injective run
    refine ⟨fun x hit => ?_,fun x hit => ?_⟩
    · simp only [eq,List.length_append,List.length_singleton]
      exact (h.original x hit).trans (Nat.lt_succ_self _)
    · simp only [eq,List.mem_append,List.mem_singleton] at hit
      rcases hit with old | rfl
      · exact h.places x old
      · exact .inl rfl

private theorem recorded (h : Tally g v m Usize.max Usize.max) (p : Placed v)
    (room : m < Usize.max) {n : graph.Node} (at_ : Written g n) (word : graph.Name)
    (guard : Option graph.Node)
    (run : «structure».inputs.Votes.record v g s ⟨word,n,guard⟩ (some true) = .ok u) :
    Ballots g (m+1) u := by
  unfold «structure».inputs.Votes.record at run
  obtain ⟨⟨key,w⟩,call,run⟩ := returned run
  have p := id_placed p (h.values.trans_lt room) call
  obtain ⟨_,again,tally,low,order,original⟩ := finishes (id_runs h word room)
  cases Result.ok_injective (again.symm.trans call)
  dsimp only at tally low order original
  simp only [uncurry_apply_pair,bind_ok,Bool.false_eq_true,↓reduceIte] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨y,step,run⟩ := returned run
  refine marks_placed _ _ _ _ _ _ ?_ ?_ _ run
  all_goals
    split at step
    case isFalse =>
      cases Result.ok_injective step
      first | exact ⟨tally,p⟩ | exact low
    obtain ⟨o,one,step⟩ := returned step
    obtain ⟨r,two,step⟩ := returned step
    obtain ⟨⟨_,_⟩,write,step⟩ := returned step
    cases Result.ok_injective step
    obtain ⟨⟨x,back⟩,edit,known,rfl⟩ :=
      finishes (vote_edit (v := {w with order := o, original := r}) low)
    cases Result.ok_injective (edit.symm.trans write)
  swap
  · simpa [RustM3.write_val] using low
  have eq := appended one
  have same := appended two
  have next : Tally g {w with order := o, original := r} (m+1) Usize.max Usize.max := by
    refine ⟨tally.index,tally.keys,tally.size,tally.values,?_,?_,?_,tally.marks,tally.first⟩
    · simpa [eq,order] using h.order
    · simpa [same,original] using h.original
    · intro x hit
      simp only [eq,List.mem_append,List.mem_singleton] at hit
      rcases hit with old | rfl
      · exact tally.listed x old
      · exact low
  have more : Placed {w with order := o, original := r} := by
    refine ⟨fun x hit => ?_,fun x hit => ?_⟩
    · simp only [same,List.mem_append,List.mem_singleton] at hit
      rcases hit with old | rfl
      · exact p.original x old
      · exact low
    · simp only [eq,List.length_append,List.length_singleton]
      rcases p.places x hit with zero | inside
      · exact .inl zero
      · exact .inr (by omega)
  refine ⟨next.write le_rfl le_rfl (by scalar_tac) (by scalar_tac) ?_,more.write (.inr ?_)⟩
  · intro y hit
    cases hit
    exact at_.low
  · simp [eq]

private theorem tally_loop (q : Ground g s d) (h : Held g f) (i : graph.Instance) :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (v : Votes) (m : Nat), Rest it xs →
      (∀ n ∈ xs, Written g n) → Ballots g m v → m + xs.length ≤ Usize.max →
      «structure».inputs.Facts.tally_loop it f g s i v = .ok u → Ballots g (m + xs.length) u := by
  intro xs
  induction xs with
  | nil =>
    intro it v m pending _ tally _ run
    rw [«structure».inputs.Facts.tally_loop.eq_def,exhausted pending,bind_ok] at run
    cases Result.ok_injective run
    exact tally
  | cons n ns ih =>
    intro it v m pending written votes room run
    obtain ⟨next,get,later⟩ := RustM2.more pending
    have low := written n List.mem_cons_self
    simp only [List.length_cons] at room ⊢
    rw [show m + (ns.length+1) = m+1 + ns.length by omega]
    rw [«structure».inputs.Facts.tally_loop.eq_def,get,bind_ok] at run
    simp only [uncurry_apply_pair] at run
    obtain ⟨o,call,step⟩ := returned run
    obtain ⟨_,again,first⟩ := finishes (counted_runs (i := i) q h low)
    cases Result.ok_injective (again.symm.trans call)
    have rest := ih next
    have tail : ∀ n ∈ ns, Written g n := fun x hit => written x (List.mem_cons_of_mem _ hit)
    cases o with
    | none =>
      exact rest v (m+1) later tail
        ⟨votes.1.weaken (Nat.le_succ m) le_rfl le_rfl,votes.2⟩ (by omega) step
    | some x =>
      obtain ⟨word,k,guard⟩ := x
      obtain rfl : k = n := first _ rfl
      obtain ⟨_,record,last⟩ := returned step
      exact rest _ _ later tail (recorded votes.1 votes.2 (by omega) low word guard record)
        (by omega) last

theorem tally_kept {i : graph.Instance} {ns : alloc.vec.Vec graph.Node}
    (q : Ground g s d) (h : Held g f) (written : ∀ n ∈ ns.val, Written g n)
    (call : «structure».inputs.Facts.tally f g s i (alloc.vec.Vec.deref ns) = .ok v) :
    Tally g v ns.val.length Usize.max Usize.max ∧ Placed v := by
  obtain ⟨t,new,good,none⟩ := Ownership.empty Usize
  obtain ⟨it,iter,pending⟩ := finishes (iter_runs ns)
  unfold «structure».inputs.Facts.tally «structure».inputs.Votes.new at call
  simp only [new,iter,bind_ok] at call
  have start : Ballots g 0 ⟨t,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ :=
    ⟨by constructor <;> simp [none,good],by constructor <;> simp⟩
  have votes := tally_loop q h i _ it _ 0 pending written start (by simp) call
  simpa [Ballots] using votes

end RustM4.Configured.SourceFinalSurvey
