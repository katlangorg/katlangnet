import Proofs.M4.SourceScheduledResolutionCounts

/-! The reading order of one body. Each recorded expression gives itself and
at most one callee, so the list is at most twice as long as the level. The
marks above its entries must fit into the counters of a vote. -/

namespace RustM4.Configured.SourceScheduledResolution

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement
open katlang_kernel.«structure».inputs (Votes Vote Direction)

variable {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {d : Nat}
  {i : graph.Instance} {n : graph.Node}

/-- What the passes after the solver read beside the fixed facts. -/
structure Deep (g : graph.Graph) (s : scope.Scopes) : Prop where
  uses : ∀ l ∈ s.levels.val, ∀ n ∈ l.occurrences.val, Whole g n
  above : ∀ (n : graph.Node) r m, s.sites.val[n.val]? = some (some r) → r.parent = some m →
    Whole g m
  entrances : ∀ l ∈ s.levels.val, ∀ m, l.ingress = some (.Member m) →
    m.val < g.members.val.length
  properties : ∀ a ∈ g.bodies.val, ∀ m ∈ a.properties.val, m.val < g.members.val.length

/-- The name to which a dot leads when its member is missing. -/
def Leads (g : graph.Graph) (n x : graph.Node) : Prop :=
  ∃ e m k y o c, g.nodes.val[n.val]? = some e ∧ e.term = .Dot m k y o c ∧
    «structure».plain g c = .ok x

open Classical in
/-- The same name as a function. -/
noncomputable def callee (g : graph.Graph) (n : graph.Node) : Option graph.Node :=
  if h : ∃ x, Leads g n x then some h.choose else none

theorem Leads.callee {x : graph.Node} (h : Leads g n x) : callee g n = some x := by
  have known : ∃ x, Leads g n x := ⟨x,h⟩
  unfold SourceScheduledResolution.callee
  rw [dite_eq_left known]
  obtain ⟨e,m,k,y,o,c,read,term,run⟩ := h
  obtain ⟨e',m',k',y',o',c',read',term',run'⟩ := known.choose_spec
  cases Option.some.inj (read.symm.trans read')
  cases term.symm.trans term'
  exact congrArg some (Result.ok_injective (run'.symm.trans run))

/-- The guard of a fallback reference is stored with everything below it. -/
theorem fallback_whole (q : Ground g s d) (deep : Deep g s) (n : graph.Node) :
    «structure».fallback g s n ⦃ o => ∀ m, o = some m → Whole g m ⦄ := by
  have up := q.sites n
  unfold «structure».fallback
  induction up with
  | @top n free =>
    rw [«structure».fallback_loop.eq_def]
    refine via _ (site_reads s n) (fun o read => ?_)
    cases o with
    | none => exact returns rfl (by simp)
    | some r =>
      have known : s.sites.val[n.val]? = some (some r) := by
        cases site : s.sites.val[n.val]? <;> simp_all
      have none := free r known
      dsimp only
      refine via (fun _ => True) (by choices) (fun b _ => ?_)
      split
      · exact returns rfl (by simp [none])
      rw [none]
      exact returns rfl (by simp)
  | @up n m r known above held _ ih =>
    rw [«structure».fallback_loop.eq_def]
    refine via _ (site_reads s n) (fun o read => ?_)
    obtain rfl : o = some r := by rw [read,known]; rfl
    dsimp only
    refine via (fun _ => True) (by choices) (fun b _ => ?_)
    split
    · refine returns rfl fun p hit => ?_
      exact deep.above n r p known hit
    simp only [above]
    refine via _ (truly (expr_runs held)) (fun e _ => ?_)
    refine via (fun _ => True) (by choices) (fun b _ => ?_)
    split
    · exact ih
    exact returns rfl (by simp)

theorem leading_whole (q : Ground g s d) (h : Held g f) (w : Whole g n) (guess : Bool) :
    «structure».order.Facts.leading f g s n guess
      ⦃ o => ∀ m, o = some m → Whole g m ∧ callee g n = some m ⦄ := by
  unfold «structure».order.Facts.leading
  refine via _ (expr_runs w.written) (fun e ok => ?_)
  obtain ⟨read,_⟩ := ok
  cases term : e.term
  case Dot m k x o c =>
    have taken : (do
        let n1 ← «structure».plain g c
        .ok (some n1)) ⦃ o => ∀ m, o = some m → Whole g m ∧ callee g n = some m ⦄ := by
      refine via _ (both (plain_whole (w.receiver read term).2)
        (Q := fun x => «structure».plain g c = .ok x) (fun _ run => run)) (fun k call => ?_)
      refine returns rfl fun x hit => ?_
      cases hit
      exact ⟨call.1,Leads.callee ⟨e,m,_,x,o,c,read,term,call.2⟩⟩
    dsimp only
    refine via _ (reference_runs h w.written) (fun r _ => ?_)
    split
    · exact taken
    split
    · refine via _ (unsure_runs q h w) (fun b _ => ?_)
      split
      · exact taken
      · exact returns rfl (by simp)
    · exact returns rfl (by simp)
  all_goals exact returns rfl (by simp)

/-- What a reading order lists. -/
structure Listing (g : graph.Graph) (ns us : List graph.Node) : Prop where
  whole : ∀ x ∈ us, Whole g x
  few : us.length ≤ 2*ns.length
  often : ∀ x, us.count x ≤ ns.count x + (ns.filterMap (callee g)).count x

private theorem arranged_loop (q : Ground g s d) (deep : Deep g s) (h : Held g f) (guess : Bool) :
    ∀ (xs : List graph.Node) (it : Iter graph.Node) (v : alloc.vec.Vec graph.Node)
      (seen : List graph.Node), Rest it xs → (∀ n ∈ xs, Whole g n) → Listing g seen v.val →
      2*(seen.length + xs.length) ≤ Usize.max →
      «structure».order.Facts.arranged_loop it f g s guess v
        ⦃ u => Listing g (seen ++ xs) u.val ⦄ := by
  intro xs
  induction xs with
  | nil =>
    intro it v seen pending _ list _
    rw [«structure».order.Facts.arranged_loop.eq_def,exhausted pending,bind_ok]
    exact returns rfl (by simpa using list)
  | cons n ns ih =>
    intro it v seen pending whole list room
    obtain ⟨next,get,later⟩ := RustM2.more pending
    simp only [List.length_cons] at room
    have here := whole n List.mem_cons_self
    have few := list.few
    have go : ∀ w : alloc.vec.Vec graph.Node, Listing g (seen ++ [n]) w.val →
        «structure».order.Facts.arranged_loop next f g s guess w
          ⦃ u => Listing g (seen ++ n :: ns) u.val ⦄ := by
      intro w ok
      have := ih next w (seen ++ [n]) later (fun x hit => whole x (List.mem_cons_of_mem _ hit)) ok
        (by simp only [List.length_append,List.length_singleton]; omega)
      simpa using this
    have entry : (do
        let v1 ← alloc.vec.Vec.push v n
        let o ← «structure».order.Facts.leading f g s n guess
        match o with
        | none => «structure».order.Facts.arranged_loop next f g s guess v1
        | some x => do
          let v2 ← alloc.vec.Vec.push v1 x
          «structure».order.Facts.arranged_loop next f g s guess v2)
        ⦃ u => Listing g (seen ++ n :: ns) u.val ⦄ := by
      obtain ⟨v1,push,eq⟩ := RustM2.push v n (by omega)
      rw [push,bind_ok]
      refine via _ (leading_whole q h here guess) (fun o ok => ?_)
      cases o with
      | none =>
        refine go v1 ⟨?_,?_,?_⟩
        · intro x hit
          rw [eq] at hit
          rcases List.mem_append.mp hit with old | new
          · exact list.whole x old
          · cases List.mem_singleton.mp new
            exact here
        · simp only [eq,List.length_append,List.length_singleton]
          omega
        · intro x
          have := list.often x
          simp only [eq,List.count_append,List.filterMap_append]
          omega
      | some c =>
        obtain ⟨good,known⟩ := ok c rfl
        obtain ⟨v2,push,eq2⟩ := RustM2.push v1 c (by
          simp only [eq,List.length_append,List.length_singleton]
          omega)
        dsimp only
        rw [push,bind_ok]
        refine go v2 ⟨?_,?_,?_⟩
        · intro x hit
          rw [eq2,eq] at hit
          rcases List.mem_append.mp hit with hit | new
          · rcases List.mem_append.mp hit with old | new
            · exact list.whole x old
            · cases List.mem_singleton.mp new
              exact here
          · cases List.mem_singleton.mp new
            exact good
        · simp only [eq2,eq,List.length_append,List.length_singleton]
          omega
        · intro x
          have := list.often x
          simp only [eq2,eq,List.count_append,List.filterMap_append,List.filterMap_cons,known,
            List.filterMap_nil]
          omega
    have skip := go v ⟨list.whole,by simp only [List.length_append,List.length_singleton]; omega,
      fun x => by
        have := list.often x
        simp only [List.count_append,List.filterMap_append]
        omega⟩
    rw [«structure».order.Facts.arranged_loop.eq_def,get,bind_ok]
    simp only [uncurry_apply_pair]
    refine via _ (truly (expr_runs here.written)) (fun e _ => ?_)
    cases term : e.term
    case Read k =>
      dsimp only
      refine via _ (fallback_whole q deep n) (fun guard ok => ?_)
      cases guard with
      | none => exact entry
      | some dot =>
        dsimp only
        refine via _ (truly (leading_whole q h (ok dot rfl) guess)) (fun o _ => ?_)
        split
        · exact skip
        · exact entry
    all_goals exact entry

theorem arranged_runs (q : Ground g s d) (deep : Deep g s) (h : Held g f)
    (low : i.val < g.bodies.val.length) (room : 2*span s i ≤ Usize.max) (guess : Bool) :
    «structure».order.Facts.arranged f g s i guess ⦃ u => ∃ l, s.levels.val[i.val]? = some l ∧
      Listing g l.occurrences.val u.val ⦄ := by
  unfold «structure».order.Facts.arranged
  refine via _ (level_runs q low) (fun l ok => ?_)
  obtain ⟨read,_⟩ := ok
  refine via _ (iter_runs l.occurrences) (fun it pending => ?_)
  obtain ⟨u,run,list⟩ := finishes (arranged_loop q deep h guess _ it (alloc.vec.Vec.new _) []
    pending (deep.uses l (List.mem_of_getElem? read)) ⟨by simp,by simp,by simp⟩ (by
      have : span s i = l.occurrences.val.length := by simp only [span,read]
      simp only [List.length_nil]
      omega))
  exact returns run ⟨l,read,by simpa using list⟩

end RustM4.Configured.SourceScheduledResolution
