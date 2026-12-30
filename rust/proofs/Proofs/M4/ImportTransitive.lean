import Proofs.M4.ImportPayload

/-! Publishing a successful result changes neither the direct imports
nor the source text of any unit. If the completed children have exact
closures, the cache records the transitive closure and its exact,
unsaturated weight. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel

variable {m : modules.source.Modules} {u : graph.Unit} {s : modules.source.Source}
    {v : alloc.vec.Vec graph.Unit} {weight : Usize}

private theorem stable (entry : Recorded m u s) (i j : graph.Unit) :
    Reaches (replace m u (completed s v weight)) i j ↔ Reaches m i j := by
  constructor
  · intro hit
    induction hit with
    | self => exact .self
    | step read edge _ ih =>
      rcases read_after entry _ read with ⟨rfl,rfl⟩|⟨_,prior⟩
      · exact .step entry edge ih
      exact .step prior edge ih
  intro hit
  induction hit with
  | self => exact .self
  | @step i _ _ a read edge _ ih =>
    by_cases same : i = u
    · subst i
      cases Option.some.inj (read.2.symm.trans entry.2)
      exact .step (written entry _) edge ih
    exact .step (other entry read same _) edge ih

def Descendants (m : modules.source.Modules) (s : modules.source.Source) :=
  ∀ j ∈ s.imports.val, ∃ t, Recorded m j t ∧
    (∀ i, i ∈ t.closure.val ↔ Reaches m j i) ∧
    ∀ i ∈ t.closure.val, ∃ a, Recorded m i a ∧ a.completed = true

theorem Descendants.ready (h : Descendants m s) : ChildrenReady m s.imports.val := by
  intro j hit
  obtain ⟨t,record,_,known⟩ := h j hit
  refine ⟨t,record,fun i mem => ?_⟩
  obtain ⟨a,get,_⟩ := known i mem
  exact ⟨a,get⟩

private theorem descendants (entry : Recorded m u s) (prior : Descendants m s)
    (ok : Resolved m u s v weight) (j : graph.Unit) :
    j ∈ v.val ↔ Reaches m u j := by
  rw [ok.members]
  constructor
  · rintro (rfl|⟨i,hit,t,get,mem⟩)
    · exact .self
    obtain ⟨_,read,iff,_⟩ := prior i hit
    cases Option.some.inj (read.2.symm.trans get.2)
    exact .step entry hit ((iff _).mp mem)
  intro reach
  cases reach with
  | self => exact .inl rfl
  | @step _ i _ _ get hit below =>
    cases Option.some.inj (get.2.symm.trans entry.2)
    obtain ⟨t,read,iff,_⟩ := prior i hit
    exact .inr ⟨i,hit,t,read,(iff _).mpr below⟩

theorem Resolved.exact {ops : Slice prelude.Operation} {inputs : Option modules.source.Inputs}
    {cap profile base g units}
    (ok : Resolved m u s v weight) (entry : Recorded m u s) (fresh : Unclaimed m u s)
    (files : Files (CallerTables.resources inputs) cap profile base m g units)
    (fit : CallerTables.Fits ops inputs) (words : Words.Identifies g.names)
    (prior : Descendants m s) :
    let n := replace m u (completed s v weight)
    v.val.Nodup ∧ (∀ j, j ∈ v.val ↔ Reaches n u j) ∧
      weight.val = (v.val.map (lengthOfUnit n)).sum ∧
      ∀ j ∈ v.val, ∃ t, Recorded n j t ∧ t.completed = true := by
  let n := replace m u (completed s v weight)
  have ready : ∀ j ∈ v.val, ∃ t, Recorded n j t ∧ t.completed = true := by
    intro j mem
    by_cases same : j = u
    · subst j
      exact ⟨_,written entry _,rfl⟩
    obtain ⟨i,hit,t,get,atJ⟩ := ((ok.members j).mp mem).resolve_left same
    obtain ⟨_,read,_,done⟩ := prior i hit
    cases Option.some.inj (read.2.symm.trans get.2)
    obtain ⟨a,found,yes⟩ := done j atJ
    exact ⟨a,other entry found same _,yes⟩
  have now : Files (CallerTables.resources inputs) cap profile base n g units :=
    files.completed_entry v weight entry fresh
  have bound := now.weight_bound fit words ok.once ready
  have same : v.val.map (textLength m) = v.val.map (lengthOfUnit n) := by
    apply List.map_congr_left
    intro j mem
    obtain ⟨t,record⟩ := ok.recorded j mem
    by_cases eq : j = u
    · subst j
      have put : Recorded n u (completed s v weight) := written entry _
      simp [textLength,lengthOfUnit,entry.2,put.2,completed]
    have put : Recorded n j t := other entry record eq _
    simp [textLength,lengthOfUnit,record.2,put.2]
  exact ⟨ok.once,fun j => (descendants entry prior ok j).trans (stable entry u j).symm,
    by rw [ok.amount,same,min_eq_right bound],ready⟩

theorem resolved_closure {ops : Slice prelude.Operation} {inputs : Option modules.source.Inputs}
    {cap profile base g units}
    (entry : Recorded m u s) (fresh : Unclaimed m u s)
    (files : Files (CallerTables.resources inputs) cap profile base m g units)
    (fit : CallerTables.Fits ops inputs) (words : Words.Identifies g.names)
    (space : m.sources.val.length < Usize.max) (prior : Descendants m s) :
    ∃ v weight, modules.acquire.cache.resolved m u = .ok (v,weight) ∧
      let n := replace m u (completed s v weight)
      Recorded n u (completed s v weight) ∧ v.val.Nodup ∧
      (∀ j, j ∈ v.val ↔ Reaches n u j) ∧
      weight.val = (v.val.map (lengthOfUnit n)).sum ∧
      ∀ j ∈ v.val, ∃ t, Recorded n j t ∧ t.completed = true := by
  obtain ⟨v,weight,run,ok⟩ := resolve space entry prior.ready
  exact ⟨v,weight,run,written entry _,ok.exact entry fresh files fit words prior⟩

end RustM4.SourceImage.Imported
