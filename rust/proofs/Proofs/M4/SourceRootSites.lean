import Proofs.M4.SourceRootOutput

/-! A waiting directive in an inferred root's output must be owned
by that same unit. The stack saves a parent's directive as a
completion, with the original node and owner. Fresh child visits
cannot coincide with output rows of earlier sources. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire

def OwnOutput (g : graph.Graph) (i : graph.Instance) (j : graph.Unit) (tasks : List Step) :=
  ∀ x ∈ tasks, Gives g i (pendingNode x) → ownerOf x = j

def RootSites (l : Loader) (g : graph.Graph) (units : List graph.Unit) (tasks : List Step) :=
  ∀ j ∈ units, ∃ s i, Recorded l.state j s ∧ s.root = some i ∧
    i.val < g.bodies.val.length ∧ OwnOutput g i j tasks

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {price : Nat} {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource} {x : Step}
  {i : graph.Instance} {j : graph.Unit}

theorem RootSites.tail (prior : RootSites l g units (x :: todo)) (later : RetainedBy l k x)
    (keep : RetainsOutputs g h) : RootSites k h units todo := by
  intro u mem
  obtain ⟨s,id,entry,root,low,own⟩ := prior u mem
  obtain ⟨t,read,same⟩ := later.sources u s entry
  exact ⟨t,id,read,same.root.trans root,low.trans_le keep.size,fun y hit row =>
    own y (List.mem_cons_of_mem _ hit) (keep.back _ low _ row)⟩

private theorem caller (own : OwnOutput g i j (.Visit r.context r.literal :: todo))
    (u : graph.Unit) (errors : Usize) :
    OwnOutput g i j (.Complete r u errors :: todo) := by
  intro y hit row
  rcases List.mem_cons.mp hit with rfl | old
  · exact own (.Visit r.context r.literal) (List.mem_cons_self ..) row
  exact own _ (List.mem_cons_of_mem _ old) row

private theorem prior_nodes (before : PendingNodes g (.Visit r.context r.literal :: todo))
    (u : graph.Unit) (errors : Usize) : ∀ task ∈ Step.Complete r u errors :: todo,
      (pendingNode task).val < g.nodes.val.length := by
  intro task mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact before.inside (.Visit r.context r.literal) (List.mem_cons_self ..)
  exact before.inside _ (List.mem_cons_of_mem _ old)

private theorem arrived {xs : Sites} {held} {u : graph.Unit} {errors}
    (nodes : PendingNodes g (.Visit r.context r.literal :: todo))
    (region : Region g h i) :
    OwnOutput h i u (Loading.visits (child u r held) xs.val ++ .Complete r u errors :: todo) := by
  intro task hit row
  rcases List.mem_append.mp hit with new | prior
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp new
    rfl
  exact False.elim ((Nat.not_lt_of_ge (row.fresh region)) (prior_nodes nodes u errors _ prior))

private theorem earlier {xs : Sites} {held} {u : graph.Unit} {errors}
    (edges : Ownership.Edges g) (stay : RetainsOutputs g h)
    (bound : i.val < g.bodies.val.length)
    (own : OwnOutput g i j (.Visit r.context r.literal :: todo))
    (fresh : ∀ y ∈ xs.val, g.nodes.val.length ≤ y.node.val) :
    OwnOutput h i j (Loading.visits (child u r held) xs.val ++ .Complete r u errors :: todo) := by
  intro task hit row
  have old := stay.back _ bound _ row
  rcases List.mem_append.mp hit with new | prior
  · obtain ⟨y,mem,rfl⟩ := List.mem_map.mp new
    exact False.elim ((Nat.not_lt_of_ge (fresh y mem)) (old.inside edges))
  exact caller own u errors _ prior old

theorem fetch_units (step : Fetch l g n r item units todo k h out ids tasks) :
    ∀ u ∈ ids, u ∈ units ∨ (u = Imported.next l ∧ todo.length < tasks.length) := by
  cases step with
  | depth | count | nested => exact fun _ h => .inl h
  | request _ _ _ _ answer =>
    generalize item.response = response at answer
    cases answer with
    | failed | cancelled => exact fun _ h => .inl h
    | source reply =>
      cases reply with
      | length | aggregate | invalid | deep => exact fun _ h => .inl h
      | entered =>
        intro u mem
        rcases List.mem_append.mp mem with old | new
        · exact .inl old
        exact .inr ⟨List.mem_singleton.mp new,by simp only [List.length_append,List.length_cons]; omega⟩

theorem RootSites.issued (prior : RootSites l g units (.Visit r.context r.literal :: todo))
    (nodes : PendingNodes g (.Visit r.context r.literal :: todo))
    (edges : Ownership.Edges g) (later : RetainedBy l k (.Visit r.context r.literal))
    (ranges : ∀ s, Recorded k.state (Imported.next l) s → NewRegions l g r item)
    (added : ∀ u ∈ ids, u ∈ units ∨ (u = Imported.next l ∧ todo.length < tasks.length))
    (step : Issued l g r item k h out todo tasks) : RootSites k h ids tasks := by
  cases step with
  | unchanged same =>
    have keep : RetainsOutputs g h := by
      rw [same]
      exact ⟨le_rfl,fun _ _ _ row => row⟩
    intro u mem
    exact prior.tail later keep u ((added u mem).resolve_right (fun eq => Nat.lt_irrefl _ eq.2))
  | @child room text v s sources arena root a left held xs depth count nested log response
      saved clean low put tagged scan record =>
    have region := ((ranges _ record).children depth count room nested text response v log)
      s sources saved clean low arena root a left put
    subst h
    have keep := (RetainsOutputs.preserved edges put.appended.2.2.1).trans
      (RetainsOutputs.marked put.tagged)
    intro u mem
    rcases added u mem with old | ⟨rfl,_⟩
    · obtain ⟨source,id,entry,rooted,inside,own⟩ := prior u old
      obtain ⟨t,read,same⟩ := later.sources u source entry
      refine ⟨t,id,read,same.root.trans rooted,inside.trans_le keep.size,?_⟩
      apply earlier edges keep inside own
      intro y hit
      exact region.fresh _ (source_site_reachable region.edges region.readable scan y hit).1
    refine ⟨_,root,record,rfl,?_,arrived nodes region⟩
    simpa only [Imported.tag,Lowering.put,RustM3.write_val,List.length_set] using
      (List.getElem?_eq_some_iff.mp put.atRoot).choose

end RustM4.SourceAdmission.SourceBranches
