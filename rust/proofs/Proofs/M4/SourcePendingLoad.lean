import Proofs.M4.PendingSteps
import Proofs.M4.SourceAppendPending

/-! Every clause that the initial load leaves waiting is flagged in the
graph it returns. A record enters the table in one place, which flags the
body in the same step. The rest of the load appends bodies, stamps a
module root and redirects a member or an expression, and none of that
clears a flag. The flag of a selected clause is cleared in require, which
is outside this claim. Nothing is assumed of the given graph. A body that
arrives with its flag set is never recorded, so the converse can fail. -/

namespace RustM4.Clauses

open Aeneas.Std katlang_kernel modules.source

namespace SourcePendingLoad

open Access.Root modules.acquire

variable {g h : graph.Graph}

/-- The index names a stored body whose flag is set. -/
private def Waits (g : graph.Graph) (i : graph.Instance) : Prop :=
  ∃ b, g.bodies.val[i.val]? = some b ∧ b.pending = true

/-- Each record of the table names a waiting body. -/
private def Held (g : graph.Graph) (m : Modules) : Prop :=
  ∀ x ∈ m.deferred.val, Waits g x.body

/-- No waiting body is lost or released on the way from one graph to the next. -/
private def Keeps (g h : graph.Graph) : Prop := ∀ i, Waits g i → Waits h i

private theorem Keeps.trans {v} (first : Keeps g h) (next : Keeps h v) : Keeps g v :=
  fun _ waits => next _ (first _ waits)

/-- A step that leaves the table alone only has to keep the flags. -/
private theorem Held.carry {m n : Modules} (prior : Held g m)
    (same : n.deferred = m.deferred) (keep : Keeps g h) : Held h n := by
  intro x mem
  rw [same] at mem
  exact keep _ (prior x mem)

/-! Steps on the graph alone. -/

/-- A write that does not clear the flag of its own slot clears none. -/
private theorem edited {i a back} (call : graph.Graph.edit g i = .ok (a,back))
    {b : graph.Algorithm} (flag : a.pending = true → b.pending = true) : Keeps g (back b) := by
  obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf call
  rintro j ⟨c,hit,waits⟩
  by_cases same : j = i
  · subst j
    cases Option.some.inj (read.symm.trans hit)
    exact ⟨b,Lowering.put_self read b,flag waits⟩
  · exact ⟨c,(Lowering.put_other g same b).trans hit,waits⟩

/-- A document adds its bodies after the old ones, whose flags stay as they were. -/
private theorem appended {unit text d r}
    (call : lower.append unit text d g = .ok (r,h)) : Keeps g h := by
  rintro i ⟨b,hit,waits⟩
  have inside : i.val < (g.bodies.val.map fun b => b.pending).length := by
    simpa using (List.getElem?_eq_some_iff.mp hit).choose
  have flags := congrArg (·[i.val]?) (SourceAdmission.source_append_pending call).2
  simp only [List.getElem?_append_left inside,List.getElem?_map,hit,Option.map_some,waits] at flags
  exact Option.map_eq_some_iff.mp flags

/-! Steps of the loader that defer nothing. Each graph keeps its flags. -/

variable {l k : Loader} {notes out : reports.Reports}

/-- A splice writes a member or an expression, never a body. -/
private theorem spliced {r unit cached}
    (call : cache.Loader.splice l g r unit cached = .ok (k,h)) : Keeps g h := by
  unfold cache.Loader.splice at call
  obtain ⟨source,_,call⟩ := returned call
  cases source with
  | none => simp at call
  | some s =>
    dsimp only at call
    cases root : s.root <;> rw [root] at call
    · simp at call
    obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    cases Result.ok_injective call
    exact fun _ waits => waits

private theorem reused {r unit}
    (call : cache.Loader.hit l g notes r unit = .ok (k,h,out)) : Keeps g h := by
  unfold cache.Loader.hit at call
  obtain ⟨source,_,call⟩ := returned call
  cases source with
  | none => simp at call
  | some =>
    obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
    simp only [uncurry_apply_pair] at call
    split at call
    · obtain ⟨⟨_,_⟩,change,call⟩ := returned call
      obtain ⟨_,_,call⟩ := returned call
      cases Result.ok_injective call
      exact spliced change
    · cases Result.ok_injective call
      exact fun _ waits => waits

private theorem completed {r unit prior}
    (call : cache.Loader.finish l g notes r unit prior = .ok (k,h)) : Keeps g h := by
  unfold cache.Loader.finish at call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,change,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact spliced change
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨⟨_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  cases Result.ok_injective call
  exact spliced change

/-- A module of an allowed height is appended and its root is stamped with
its unit. A module that is too high is refused before the graph is touched. -/
private theorem entered {r unit room}
    (call : Loader.parsed l g notes r unit room = .ok (k,h,out)) : Keeps g h := by
  unfold Loader.parsed at call
  obtain ⟨source,_,call⟩ := returned call
  cases source with
  | none => simp at call
  | some s =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases height : s.tree.height <;> rw [height] at call <;> dsimp only at call
    on_goal 2 =>
      split at call
      · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        cases Result.ok_injective call
        exact fun _ waits => waits
    all_goals
      obtain ⟨⟨_,_⟩,add,call⟩ := returned call
      obtain ⟨root,_,call⟩ := returned call
      cases root with
      | none => simp at call
      | some =>
        obtain ⟨⟨_,_⟩,body,call⟩ := returned call
        obtain ⟨⟨entry,_⟩,_,call⟩ := returned call
        obtain ⟨⟨_,arena⟩,stamp,call⟩ := returned call
        have step : Keeps g arena := by
          cases entry <;> cases Result.ok_injective stamp <;>
            exact (appended add).trans (edited body id)
        obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        obtain ⟨_,_,call⟩ := returned call
        cases Result.ok_injective call
        exact step

private theorem accepted {r room text}
    (call : Loader.accept l g notes r room text = .ok (k,h,out)) : Keeps g h := by
  unfold Loader.accept at call
  dsimp only at call
  split at call
  · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact fun _ waits => waits
  obtain ⟨⟨_,_,_⟩,_,call⟩ := returned call
  simp only [uncurry_apply_pair] at call
  split at call
  · obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call
    · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
      cases Result.ok_injective call
      exact fun _ waits => waits
    · exact entered call
  · cases Result.ok_injective call
    exact fun _ waits => waits

/-- A failed answer interns its text. A cancelled one leaves the graph alone. -/
private theorem fetched {table r}
    (call : Loader.fetch l g notes table r = .ok (k,h,out)) : Keeps g h := by
  unfold Loader.fetch at call
  split at call
  · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact fun _ waits => waits
  dsimp only at call
  split at call
  · obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact fun _ waits => waits
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨room,_,call⟩ := returned call
  cases room with
  | none =>
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective call
    exact fun _ waits => waits
  | some =>
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨resource,_,call⟩ := returned call
    cases resource with
    | none => simp at call
    | some x =>
      dsimp only at call
      cases reply : x.response <;> rw [reply] at call
      case Source => exact accepted call
      case Failed =>
        obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        obtain ⟨⟨_,_⟩,_,call⟩ := returned call
        cases Result.ok_injective call
        exact fun _ waits => waits
      case Cancelled =>
        cases Result.ok_injective call
        exact fun _ waits => waits

/-! The table and the graph together. -/

/-- The one step that adds a record. A body that already waits is left as
it is. Any other body is flagged, and the new record names that body. -/
private theorem deferred {clause load c}
    (call : Loader.defer l g clause load c = .ok (k,h)) (prior : Held g l.state) :
    Held h k.state := by
  unfold Loader.defer at call
  obtain ⟨_,_,call⟩ := returned call
  dsimp only at call
  split at call
  · cases Result.ok_injective call
    exact prior
  obtain ⟨⟨_,_⟩,mark,call⟩ := returned call
  obtain ⟨v,push,call⟩ := returned call
  cases Result.ok_injective call
  intro x mem
  change x ∈ v.val at mem
  rw [Host.pushedAny push] at mem
  rcases List.mem_append.mp mem with old | new
  · exact edited mark (fun _ => rfl) _ (prior x old)
  · cases List.mem_singleton.mp new
    obtain ⟨read,rfl⟩ := SourceImage.PropertyOwners.slotOf mark
    exact ⟨_,Lowering.put_self read _,rfl⟩

/-- A clause is deferred before the form of its request is read. Reporting
a bad form then changes neither the table nor a flag. -/
private theorem spelled {load c word}
    (call : Loader.spelling l g notes load c = .ok (word,k,h,out)) (prior : Held g l.state) :
    Held h k.state := by
  unfold Loader.spelling at call
  obtain ⟨⟨mid,arena,_⟩,mark,call⟩ := returned call
  have step : Held arena mid.state := by
    cases place : load.branch <;> rw [place] at mark
    · cases Result.ok_injective mark
      exact prior
    obtain ⟨⟨_,_⟩,wait,mark⟩ := returned mark
    cases Result.ok_injective mark
    exact deferred wait prior
  dsimp only at call
  cases form : load.form <;> rw [form] at call
  case Static =>
    cases Result.ok_injective call
    exact step
  case Recovered =>
    simp only [uncurry_apply_pair] at call
    split at call <;> cases Result.ok_injective call <;> exact step
  all_goals
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨_,_,call⟩ := returned call
    split at call <;> cases Result.ok_injective call <;> exact step

private theorem visited {table c load}
    (call : Loader.visit l g notes table c load = .ok (k,h,out)) (prior : Held g l.state) :
    Held h k.state := by
  unfold Loader.visit at call
  obtain ⟨⟨word,_,_,_⟩,read,call⟩ := returned call
  have start := spelled read prior
  cases word with
  | none => cases Result.ok_injective call; exact start
  | some =>
    dsimp only at call
    split at call
    · cases Result.ok_injective call
      exact start
    obtain ⟨_,_,call⟩ := returned call
    obtain ⟨target,_,call⟩ := returned call
    cases target with
    | none =>
      obtain ⟨⟨_,_⟩,bad,call⟩ := returned call
      cases Result.ok_injective call
      exact start.carry (Cache.refused bad) fun _ waits => waits
    | some =>
      obtain ⟨_,_,call⟩ := returned call
      split at call
      · obtain ⟨⟨_,_⟩,bad,call⟩ := returned call
        cases Result.ok_injective call
        exact start.carry (Cache.refused bad) fun _ waits => waits
      obtain ⟨known,_,call⟩ := returned call
      rcases known with _ | _ | _
      iterate 2
        dsimp only at call
        split at call
        · cases Result.ok_injective call
          exact start
        · exact start.carry (Cache.fetched call) (fetched call)
      dsimp only at call
      split at call
      · obtain ⟨_,_,call⟩ := returned call
        split at call
        · obtain ⟨⟨_,_⟩,bad,call⟩ := returned call
          cases Result.ok_injective call
          exact start.carry (Cache.refused bad) fun _ waits => waits
        · exact start.carry (Cache.hit call) (reused call)
      · exact start.carry (Cache.hit call) (reused call)

private theorem stepped {table task}
    (call : Loader.step l g notes table task = .ok (k,h,out)) (prior : Held g l.state) :
    Held h k.state := by
  unfold Loader.step at call
  cases task with
  | Visit => exact visited call prior
  | Complete =>
    obtain ⟨⟨_,_⟩,done,call⟩ := returned call
    cases Result.ok_injective call
    exact prior.carry (Cache.finished done) (completed done)

/-- The loop returns when no work is left, or with one task taken off if
the run was cancelled. Both exits return the table and the graph as they stand. -/
private theorem drained {table} : ∀ (l : Loader) g notes,
    Returns (fun out => Held g l.state → Held out.2.2.2.2.2.2.2.2.2.2.1 out.2.2.2.2.2.2.2.2.1)
      (Loader.execute_loop l g notes table) := by
  apply Loader.execute_loop.fixpoint_induct table
    (motive := fun loop => ∀ (l : Loader) g notes,
      Returns (fun out => Held g l.state → Held out.2.2.2.2.2.2.2.2.2.2.1 out.2.2.2.2.2.2.2.2.1)
        (loop l g notes))
  · frame_admissible
  intro loop ih l g notes out call prior
  dsimp only at call
  obtain ⟨⟨task,_⟩,_,call⟩ := returned call
  cases task with
  | none => cases Result.ok_injective call; exact prior
  | some =>
    split at call
    · cases Result.ok_injective call
      exact prior
    obtain ⟨⟨_,_,_⟩,step,call⟩ := returned call
    exact ih _ _ _ _ call (stepped step prior)

private theorem executed {table}
    (call : Loader.execute l g notes table = .ok (k,h,out)) (prior : Held g l.state) :
    Held h k.state := by
  unfold Loader.execute at call
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_⟩,run,call⟩ := returned call
  cases Result.ok_injective call
  exact drained _ _ _ _ run prior

/-- A new loader has an empty table, so the graph does not matter yet. -/
private theorem created {settings table}
    (call : Loader.new g settings table = .ok (l,h)) : Held h l.state := by
  unfold Loader.new at call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨⟨_,_,_,_⟩,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,_,call⟩ := returned call
  obtain ⟨_,start,call⟩ := returned call
  cases Result.ok_injective start
  cases Result.ok_injective call
  intro _ mem
  simp at mem

end SourcePendingLoad

/-- Every record in the table of a returned initial load names a stored
body whose flag is set. This holds for every return. Without inputs or
without a root the table is empty. Refusing or skipping a request writes
neither the table nor a flag, and a cancelled load returns both as they stand. -/
theorem source_pending_load {g root p s inputs n m h result}
    (call : modules.acquire.load g root p s inputs n = .ok (m,h,result)) :
    ∀ x ∈ m.deferred.val, ∃ b, h.bodies.val[x.body.val]? = some b ∧ b.pending = true := by
  unfold modules.acquire.load at call
  cases inputs with
  | none =>
    obtain ⟨_,start,call⟩ := returned call
    obtain ⟨⟨_,_⟩,_,call⟩ := returned call
    cases Result.ok_injective start
    cases Result.ok_injective call
    simp
  | some =>
    obtain ⟨⟨_,_⟩,start,call⟩ := returned call
    cases root with
    | none => cases Result.ok_injective call; exact SourcePendingLoad.created start
    | some =>
      obtain ⟨_,scan,call⟩ := returned call
      obtain ⟨⟨_,_,_⟩,run,call⟩ := returned call
      cases Result.ok_injective call
      apply SourcePendingLoad.executed run
      rw [Cache.discovered scan]
      exact SourcePendingLoad.created start

end RustM4.Clauses
