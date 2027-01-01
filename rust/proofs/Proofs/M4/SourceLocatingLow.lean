import Proofs.M4.SourceSettlingOffers
import Proofs.M4.SourceScheduledReportsMark
import Proofs.M4.SourceLocatingLog
import Proofs.M4.SourceLocatingVotes

/-! What the settlement records. A resolution names a level that the walk has
read, the head of an open target is an expression of its path, the ordered
occurrences come from the level, and an input has the name of a stored read. All
three layers keep these facts through every run that returns. -/

namespace RustM4.Configured.SourceLocating

open Aeneas.Std katlang_kernel RustM2 Ownership Access.Root Lookup.Census
open katlang_kernel.«structure» katlang_kernel.«structure».solve
open Ownership.Settlement
open Ownership.Settlement.Trace (thread)
open SourceScheduledSettlement (Reads)
open SourceScheduledReports (Stands)

/-- The stored handles of one summary. -/
def Resting (g : graph.Graph) (x : Summary) : Prop :=
  (∀ n ∈ x.detected.val, n.val < g.nodes.val.length) ∧
    ∀ p ∈ x.inputs.val, p.name.val < g.names.words.val.length

/-- The head of a refused open target is stored. -/
def Headed (g : graph.Graph) (o : Open) : Prop :=
  ∀ n, o = .Parameter n → n.val < g.nodes.val.length

/-- What the settlement records stays inside the program. -/
structure Lodged (g : graph.Graph) (f : «structure».Facts) : Prop where
  size : f.summaries.val.length = g.bodies.val.length
  kept : ∀ x ∈ f.summaries.val, Resting g x
  levels : ∀ r ∈ f.references.val, Stands g r.resolution
  heads : ∀ r ∈ f.references.val, Headed g r.open
  answers : ∀ r ∈ f.offers.answers.entries.val, Stands g r

/-- The answers that a change record carries name stored levels. -/
def Fair (g : graph.Graph) (c : Changes) : Prop := ∀ a ∈ c.answers.val, Stands g a.found

variable {g : graph.Graph} {s : scope.Scopes} {f t : «structure».Facts} {c d : Changes}

/-- A record with the same answers is as fair. -/
theorem Fair.same (h : Fair g c) (same : d.answers = c.answers) : Fair g d := by
  unfold Fair
  rw [same]
  exact h

/-- A new record carries no answer. -/
theorem fair_new {k : Usize} (run : Changes.new k = .ok c) : Fair g c := by
  rw [Changes.new] at run
  cases Result.ok_injective run
  intro a hit
  simp at hit

/-- A reader of a level has found it. -/
private theorem level_low {i : graph.Instance} {l} (run : scope.Scopes.level s i = .ok l) :
    i.val < s.levels.val.length :=
  (List.getElem?_eq_some_iff.mp ((SourceScheduledTables.level_iff _).mp run)).choose

private theorem summary_low {i : graph.Instance} {x} (run : Facts.summary f i = .ok x) :
    i.val < f.summaries.val.length := by
  cases read : f.summaries.val[i.val]? with
  | none => simp [Facts.summary,fetch,deref_val,read] at run
  | some _ => exact (List.getElem?_eq_some_iff.mp read).choose

/-- An expression that the program returns is stored. -/
theorem expr_stored {n : graph.Node} {e} (run : graph.Graph.expr g n = .ok e) :
    n.val < g.nodes.val.length :=
  (List.getElem?_eq_some_iff.mp ((Admit.expr_iff ..).mp run)).choose

/-- The writer of a reference replaces one entry of its table. -/
theorem at_write {i : graph.Node} {x back} (run : Facts.at f i = .ok (x,back)) :
    x ∈ f.references.val ∧
      back = fun v => {f with references := RustM3.write f.references i v} := by
  have get : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Reference)
      f.references.slice i = .ok (f.references.val[i.val]?,f.references.slice.set_opt i) :=
    RustM3.update _ _
  cases read : f.references.val[i.val]? with
  | none => simp [Facts.at,lift,alloc.vec.Vec.deref_mut,get,read] at run
  | some _ =>
    simp only [Facts.at,lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,get,read] at run
    cases Result.ok_injective run
    exact ⟨List.mem_of_getElem? read,rfl⟩

/-- A summary with stored handles can be written back. -/
theorem Lodged.write {i : graph.Instance} {x back} (h : Lodged g f)
    (run : Facts.edit f i = .ok (x,back)) (v : Summary) (fine : Resting g v) :
    Lodged g (back v) := by
  rw [(SourceScheduledRewriting.edited_at run).2]
  refine ⟨?_,fun y hit => ?_,h.levels,h.heads,h.answers⟩
  · change (RustM3.write f.summaries i v).val.length = _
    rw [RustM3.write_val,List.length_set]
    exact h.size
  change y ∈ (RustM3.write f.summaries i v).val at hit
  rw [RustM3.write_val] at hit
  rcases List.mem_or_eq_of_mem_set hit with hit | rfl
  · exact h.kept y hit
  · exact fine

/-- A summary with the same occurrences and inputs can be written back. -/
theorem Lodged.edit {i : graph.Instance} {x back} (h : Lodged g f)
    (run : Facts.edit f i = .ok (x,back)) (v : Summary)
    (same : v.detected = x.detected ∧ v.inputs = x.inputs := by exact ⟨rfl,rfl⟩) :
    Lodged g (back v) :=
  h.write run v (by
    unfold Resting
    rw [same.1,same.2]
    exact h.kept x (SourceScheduledRewriting.edited_at run).1)

/-- A reference with a stored level and a stored head can be written back. -/
theorem Lodged.refer {i : graph.Node} {x back} (h : Lodged g f)
    (run : Facts.at f i = .ok (x,back)) (v : Reference) (one : Stands g v.resolution)
    (two : Headed g v.open) : Lodged g (back v) := by
  have all : ∀ y ∈ (RustM3.write f.references i v).val, y ∈ f.references.val ∨ y = v := by
    intro y hit
    rw [RustM3.write_val] at hit
    exact List.mem_or_eq_of_mem_set hit
  rw [(at_write run).2]
  refine ⟨h.size,h.kept,fun y hit => ?_,fun y hit => ?_,h.answers⟩
  · rcases all y hit with hit | rfl
    · exact h.levels y hit
    · exact one
  · rcases all y hit with hit | rfl
    · exact h.heads y hit
    · exact two

/-- A reference with the same level and head can be written back. -/
theorem Lodged.mark {i : graph.Node} {x back} (h : Lodged g f)
    (run : Facts.at f i = .ok (x,back)) (v : Reference)
    (same : v.resolution = x.resolution ∧ v.open = x.open := by exact ⟨rfl,rfl⟩) :
    Lodged g (back v) := by
  have old := (at_write run).1
  refine h.refer run v ?_ ?_
  · rw [same.1]; exact h.levels x old
  · rw [same.2]; exact h.heads x old

private theorem head_low {o : Open} {n : graph.Node}
    (run : opens.Facts.open_head f g n = .ok o) : Headed g o := by
  unfold opens.Facts.open_head at run
  obtain ⟨e,read,run⟩ := returned run
  have low := expr_stored read
  intro i same
  subst same
  cases term : e.term <;> simp only [term] at run <;> try (cases Result.ok_injective run)
  · obtain ⟨r,_,run⟩ := returned run
    cases known : r.resolution <;> simp only [known] at run <;>
      try (cases Result.ok_injective run)
    · exact low
    · obtain ⟨_,_,run⟩ := returned run
      cases Result.ok_injective run
  · exact low

private theorem step_low {o r : Open} {n : graph.Node} (h : Headed g o)
    (run : opens.Facts.open_step f g s n o = .ok r) : Headed g r := by
  unfold opens.Facts.open_step at run
  cases o <;> dsimp only at run <;> try (cases Result.ok_injective run; exact h)
  obtain ⟨e,_,run⟩ := returned run
  cases term : e.term <;> simp only [term] at run <;>
    try (cases Result.ok_injective run; intro _ same; cases same)
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none =>
    obtain ⟨_,_,run⟩ := returned run
    split at run <;> cases Result.ok_injective run <;> intro _ same <;> cases same
  | some _ =>
    obtain ⟨_,_,run⟩ := returned run
    cases Result.ok_injective run
    intro _ same
    cases same

private theorem space_low {o r : Open} (h : Headed g o)
    (run : opens.Facts.open_namespace f o c = .ok (r,d)) : Headed g r := by
  unfold opens.Facts.open_namespace at run
  cases o <;> dsimp only at run <;> try (cases Result.ok_injective run; exact h)
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨n,_⟩,_,run⟩ := returned run
  cases n <;> cases Result.ok_injective run <;> intro _ same <;> cases same

private theorem path_low (g : graph.Graph) (s : scope.Scopes) :
    ∀ work x c a, Lodged g x → Headed g a →
      Returns (fun p => Lodged g p.2.1) (opens.Facts.target_loop work x g s c a) := by
  apply opens.Facts.target_loop.fixpoint_induct g s
    (motive := fun loop => ∀ work x c a, Lodged g x → Headed g a →
      Returns (fun p => Lodged g p.2.1) (loop work x c a))
  · frame_admissible
  intro loop ih work x c a h low p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run; exact h
  | some n =>
    obtain ⟨_,one,run⟩ := returned run
    obtain ⟨⟨now,_⟩,two,run⟩ := returned run
    obtain ⟨⟨old,_⟩,write,run⟩ := returned run
    have next := space_low (step_low low one) two
    exact ih j _ _ _ (h.refer write {old with «open» := now} (h.levels old (at_write write).1)
      next) next _ run

/-- Recording an open target keeps every stored handle. -/
theorem Lodged.target {n r} (h : Lodged g f)
    (run : opens.Facts.target f g s n c = .ok (r,t,d)) : Lodged g t := by
  rw [opens.Facts.target] at run
  obtain ⟨⟨_,steps⟩,_,run⟩ := returned run
  obtain ⟨_,one,run⟩ := returned run
  obtain ⟨⟨now,_⟩,two,run⟩ := returned run
  obtain ⟨⟨old,_⟩,write,run⟩ := returned run
  have next := space_low (head_low one) two
  exact path_low g s steps _ _ _
    (h.refer write {old with «open» := now} (h.levels old (at_write write).1) next) next (r,t,d) run

/-- A value read from an index is one of its entries. -/
theorem get_mem {α : Type} {x : scope.Index α} {i j : Usize} {v : α}
    (run : scope.Index.get x i j = .ok (some v)) : v ∈ x.entries.val := by
  rw [scope.Index.get] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | none => cases Result.ok_injective run
  | some k =>
    dsimp only at run
    rw [fetch,deref_val] at run
    exact List.mem_of_getElem? (Result.ok_injective run)

/-- An insertion adds at most the given value. -/
theorem insert_mem {α : Type} {x y : scope.Index α} {i j : Usize} {v : α} {b : Bool}
    (run : scope.Index.insert x i j v = .ok (b,y)) : ∀ e ∈ y.entries.val,
      e ∈ x.entries.val ∨ e = v := by
  rw [scope.Index.insert] at run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨⟨_,fresh⟩,_⟩,_,run⟩ := returned run
  simp only [uncurry_apply_pair] at run
  intro e hit
  split at run
  · obtain ⟨_,push,run⟩ := returned run
    cases Result.ok_injective run
    change e ∈ _ at hit
    rw [Access.Root.appended push] at hit
    rcases List.mem_append.mp hit with hit | hit
    · exact .inl hit
    · exact .inr (List.mem_singleton.mp hit)
  cases Result.ok_injective run
  exact .inl hit

private theorem offers_low {i : graph.Instance} {n r} (h : Lodged g f) (fair : Fair g c)
    (run : opens.Facts.offers f g s i n c = .ok (r,d)) : Stands g r ∧ Fair g d := by
  rw [opens.Facts.offers] at run
  obtain ⟨o,get,run⟩ := returned run
  cases o with
  | some v => cases Result.ok_injective run; exact ⟨h.answers _ (get_mem get),fair⟩
  | none =>
    obtain ⟨_,read,run⟩ := returned run
    have low : i.val < g.bodies.val.length := h.size ▸ summary_low read
    obtain ⟨closed,_,run⟩ := returned run
    obtain ⟨c1,wait,run⟩ := returned run
    have one : Fair g c1 := by
      split at wait
      · cases Result.ok_injective wait; exact fair
      exact fair.same (wait_log wait)
    obtain ⟨⟨k,c2⟩,count,run⟩ := returned run
    have two : Fair g c2 := one.same (count_log count)
    obtain ⟨_,_,run⟩ := returned run
    split at run
    case isFalse => cases Result.ok_injective run; exact ⟨trivial,two⟩
    obtain ⟨found,pick,run⟩ := returned run
    have stands : Stands g found := by
      cases k <;> dsimp only at pick <;> first
        | (split at pick <;> cases Result.ok_injective pick <;> trivial)
        | (cases Result.ok_injective pick; exact low)
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      split at run
      · obtain ⟨_,push,run⟩ := returned run
        cases Result.ok_injective run
        refine ⟨stands,?_⟩
        intro a hit
        change a ∈ _ at hit
        rw [Access.Root.appended push] at hit
        rcases List.mem_append.mp hit with hit | hit
        · exact two a hit
        · cases List.mem_singleton.mp hit
          exact stands
      cases Result.ok_injective run
      exact ⟨stands,two⟩
    cases Result.ok_injective run
    exact ⟨stands,two⟩

private theorem walk_low (h : Lodged g f) (n : graph.Name) :
    ∀ o c b, Fair g c → Returns (fun p => Stands g p.1 ∧ Fair g p.2)
      (opens.Facts.opened_loop o f g s n c b) := by
  apply opens.Facts.opened_loop.fixpoint_induct f g s n
    (motive := fun loop => ∀ o c b, Fair g c →
      Returns (fun p => Stands g p.1 ∧ Fair g p.2) (loop o c b))
  · frame_admissible
  intro loop ih o c b fair p run
  dsimp only at run
  cases o with
  | none =>
    dsimp only at run
    split at run <;> cases Result.ok_injective run <;> exact ⟨trivial,fair⟩
  | some i =>
    obtain ⟨⟨go,c1⟩,read,run⟩ := returned run
    have one := fair.same (read_log read)
    cases go with
    | false => cases Result.ok_injective run; exact ⟨trivial,one⟩
    | true =>
      obtain ⟨⟨r,c2⟩,offer,run⟩ := returned run
      obtain ⟨stands,two⟩ := offers_low h one offer
      cases r <;> first
        | (split at run <;> cases Result.ok_injective run <;> first
            | exact ⟨trivial,two⟩
            | exact ⟨stands,two⟩)
        | (obtain ⟨_,_,run⟩ := returned run
           exact ih _ _ _ two _ run)

/-- An open lookup finds a stored level. -/
theorem opened_low {i : graph.Instance} {n r} (h : Lodged g f) (fair : Fair g c)
    (run : opens.Facts.opened f g s i n c = .ok (r,d)) : Stands g r ∧ Fair g d :=
  walk_low h n _ _ _ fair (r,d) run

private theorem select_low (n : graph.Name) (chain : scope.Chain) :
    ∀ o, Returns (fun r => ∀ i b, r = some (.Parameter i b) → i.val < s.levels.val.length)
      (scope.Scopes.select_loop o s n chain) := by
  apply scope.Scopes.select_loop.fixpoint_induct s n chain
    (motive := fun loop => ∀ o, Returns
      (fun r => ∀ i b, r = some (.Parameter i b) → i.val < s.levels.val.length) (loop o))
  · frame_admissible
  intro loop ih o r run
  dsimp only at run
  cases o with
  | none => cases Result.ok_injective run; intro _ _ same; cases same
  | some i =>
    obtain ⟨a,here,run⟩ := returned run
    cases a with
    | none =>
      obtain ⟨_,_,run⟩ := returned run
      exact ih _ _ run
    | some a =>
      cases a with
      | Property => cases Result.ok_injective run; intro _ _ same; cases same
      | Parameter b =>
        cases Result.ok_injective run
        intro _ _ same
        cases same
        unfold scope.Scopes.here at here
        obtain ⟨_,_,here⟩ := returned here
        obtain ⟨p,bound,_⟩ := returned here
        have known : ∀ {q}, scope.Scopes.binding s i n = .ok q → i.val < s.levels.val.length := by
          intro q bound
          rw [scope.Scopes.binding] at bound
          obtain ⟨_,level,_⟩ := returned bound
          exact level_low level
        split at bound
        · obtain ⟨_,level,_⟩ := returned bound
          exact level_low level
        exact known bound

/-- A lookup finds a stored level. -/
theorem resolve_low {i : graph.Instance} {n chain r} (h : Lodged g f) (fair : Fair g c)
    (levels : s.levels.val.length = g.bodies.val.length)
    (run : queries.Facts.resolve f g s i n chain c = .ok (r,d)) : Stands g r ∧ Fair g d := by
  unfold queries.Facts.resolve at run
  obtain ⟨o,select,run⟩ := returned run
  cases o with
  | some a =>
    cases a with
    | Parameter i b =>
      cases Result.ok_injective run
      have low := select_low n chain _ _ select i b rfl
      rw [levels] at low
      exact ⟨low,fair⟩
    | Property =>
      obtain ⟨_,_,run⟩ := returned run
      split at run
      · dsimp only at run
        split at run <;> cases Result.ok_injective run <;> exact ⟨trivial,fair⟩
      cases Result.ok_injective run
      exact ⟨trivial,fair⟩
  | none =>
    obtain ⟨⟨pending,c1⟩,gain,run⟩ := returned run
    have one := fair.same (gain_log gain)
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · split at run <;> cases Result.ok_injective run <;> exact ⟨trivial,one⟩
    obtain ⟨⟨r1,c2⟩,look,run⟩ := returned run
    obtain ⟨stands,two⟩ := opened_low h one look
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      split at run <;> cases Result.ok_injective run <;> exact ⟨trivial,two⟩
    cases Result.ok_injective run
    exact ⟨stands,two⟩

end RustM4.Configured.SourceLocating
