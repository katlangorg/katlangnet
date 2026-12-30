import Proofs.M4.ImportFinish

/-! Distinct completed units are charged against distinct resources.
Failed attempts can repeat a URL but cannot consume a second copy of
the payload in a completed closure. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel

variable {m : modules.source.Modules} {g : graph.Graph} {xs : List graph.Unit}
    {rs : List Resource} {cap : Usize} {profile : reader.Profile}
    {base : graph.Graph} {units : List graph.Unit}

private theorem selected {word r} (choice : Selects rs word r) : r ∈ rs := by
  induction choice with
  | here => simp
  | earlier _ _ _ ih => simp [ih]

private def Payload (m : modules.source.Modules) (g : graph.Graph)
    (i : graph.Unit) (r : Resource) :=
  ∃ s, Recorded m i s ∧ s.completed = true ∧
    Words.Spells g.names s.url (.text r.canonical.val) ∧ r.response = .Source s.text

private theorem covers (files : Files rs cap profile base m g units)
    (words : Words.Identifies g.names) (one : xs.Nodup)
    {pool : List Resource} (paid : ∀ i ∈ xs, ∃ r ∈ pool, Payload m g i r) :
    (xs.map (lengthOfUnit m)).sum ≤ (pool.map CallerTables.resourceUnits).sum := by
  induction xs generalizing pool with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨r,mem,s,record,ok,spelling,reply⟩ := paid i List.mem_cons_self
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp mem
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp one
    have left := ih tail (pool := a ++ b) (by
      intro j hit
      obtain ⟨p,hp,h⟩ := paid j (List.mem_cons_of_mem _ hit)
      refine ⟨p,?_,h⟩
      rcases List.mem_append.mp hp with prev|next
      · exact List.mem_append_left _ prev
      rcases List.mem_cons.mp next with rfl|later
      · obtain ⟨t,read,done,named,_⟩ := h
        have eq := (words _ _ _ _ spelling named).mpr rfl
        exact (fresh ((files.unique i j s t record read eq ok done).symm ▸ hit)).elim
      exact List.mem_append_right _ later)
    have unit : lengthOfUnit m i ≤ CallerTables.resourceUnits r := by
      simp only [lengthOfUnit,record.2,CallerTables.resourceUnits,reply,CallerTables.responseUnits]
      omega
    simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at left ⊢
    omega

theorem Files.weight_bound {ops : Slice prelude.Operation} {inputs : Option modules.source.Inputs}
    (files : Files (CallerTables.resources inputs) cap profile base m g units)
    (fit : CallerTables.Fits ops inputs) (words : Words.Identifies g.names)
    (one : xs.Nodup) (ready : ∀ i ∈ xs, ∃ s, Recorded m i s ∧ s.completed = true) :
    (xs.map (lengthOfUnit m)).sum ≤ Usize.max := by
  have enough := covers files words one (pool := CallerTables.resources inputs) (by
    intro i hit
    obtain ⟨s,get,ok⟩ := ready i hit
    obtain ⟨w,r,_,spelling,choice,word,reply,_⟩ := files.parsed s (List.mem_of_getElem? get.2)
    exact ⟨r,selected choice,s,get,ok,word.symm ▸ spelling,reply⟩)
  unfold CallerTables.Fits at fit
  dsimp only at fit
  omega

end RustM4.SourceImage.Imported
