import Proofs.M4.SourceSheetResolutionSpine
import Proofs.M4.SourceLocatingLoaded
import Proofs.M4.SourceReachedSettlementReads

/-! Initial addresses from the actual admission to the schedule. The
subsequent estimates need only the extra storage and the addresses in
changed records. They also work with the smaller word size. -/

namespace RustM4.Sheet.SourceSheetResolution

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms

open Host.Storage HostRules

variable {g h : graph.Graph} {o : Opening}

theorem Opening.input (o : Opening) : Configured.Schedule.Input o.l := by
  obtain ⟨d,read,call,load⟩ := o.entry.acquired
  have image := SourceImage.no_table_image read blank_fits call
  have root : d.root = some 0#usize := by
    obtain ⟨_,_,_,_,_,_,_,_,eq,_⟩ := image
    exact eq.symm.trans load.root
  open Configured.Absent in
    exact ⟨_,_,_,_,_,_,_,_,blank_fits,by simp [Loading.Over],read,root,call,image,
      Wiring.route (available read blank_fits call) (Wiring.connected read blank_fits call)
        (Wiring.lists read blank_fits call),
      (Configured.initial_stop o.start.policy.start).symm.trans o.start.clear,
      o.start.policy.quiet,o.start.policy.measured⟩

theorem Opening.size (o : Opening) :
    nodeUnits o.l.program ≤ 4700000 ∧ linkUnits o.l.program ≤ 1570000 ∧
      cells o.l.program ≤ 3200000 := by
  obtain ⟨d,read,call,_⟩ := o.entry.acquired
  have width := SourceSheetWidths.source_widths_le_length o.entry.input read
  obtain ⟨ns,ls,cs,_⟩ := SourceSheetSpace.acquired_bounds read rfl call
  have price := ParserRoom.Meter.narrow_cells read
  have short := o.entry.input.length
  omega

/-- A record is new if the preceding graph did not contain it.
This accounts also for replacement in place. -/
structure Fresh (g h : graph.Graph) : Prop where
  bodies : ∀ a ∈ h.bodies.val, a ∉ g.bodies.val → Host.Bounds.Body h h.bodies.val.length a
  terms : ∀ e ∈ h.nodes.val, e ∉ g.nodes.val → TermAddress h h.bodies.val.length e.term
  rows : ∀ v ∈ h.rows.val, v ∉ g.rows.val → ∀ i ∈ v.val, i.val < h.nodes.val.length
  operands : ∀ v ∈ h.links.val, v ∉ g.links.val → ∀ l ∈ v.val, l.operand.val < h.nodes.val.length
  patterns : ∀ v ∈ h.patterns.val, v ∉ g.patterns.val → ∀ p ∈ v.val, Host.Bounds.Pattern h p

structure Increase (g h : graph.Graph) : Prop where
  rows : g.rows.val.length ≤ h.rows.val.length
  chains : g.links.val.length ≤ h.links.val.length
  nodes : nodeUnits h ≤ nodeUnits g + 8388608
  links : linkUnits h ≤ linkUnits g + 33554432
  space : cells h ≤ cells g + 536870912

private structure Valid (g : graph.Graph) : Prop where
  bodies : ∀ a ∈ g.bodies.val, Host.Bounds.Body g g.bodies.val.length a
  terms : ∀ e ∈ g.nodes.val, TermAddress g g.bodies.val.length e.term
  rows : ∀ r ∈ g.rows.val, ∀ i ∈ r.val, i.val < g.nodes.val.length
  operands : ∀ v ∈ g.links.val, ∀ l ∈ v.val, l.operand.val < g.nodes.val.length
  patterns : ∀ ps ∈ g.patterns.val, ∀ p ∈ ps.val, Host.Bounds.Pattern g p

private theorem valid (o : Opening) : Valid o.l.program := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,edges,_⟩ := o.input
  refine ⟨edges.entries,?_,edges.rows,edges.chains,Configured.SourceLocating.source_loaded_patterns o.input⟩
  intro e mem
  rcases edges.termsAt e mem with stored|⟨k,read⟩
  · exact stored
  rw [read]
  exact .ordinary (Configured.SourceReachedSettlement.input_reads o.input e mem k read)

private theorem Valid.grow (old : Valid g) (delta : Fresh g h) (inc : Increase g h)
    (up : Kept g h) : Valid h := by
  have stable := up.stable
  have nodes := up.nodes.length_le
  have ps := up.patterns.length_le
  have rows := inc.rows
  have links := inc.chains
  have count := stable.fixed.length
  constructor
  · intro a hit
    by_cases mem : a ∈ g.bodies.val
    case neg => exact delta.bodies a hit mem
    obtain ⟨x,y,z,levels,target,arms⟩ := old.bodies a mem
    refine ⟨by omega,by omega,by omega,by rwa [stable.levels],?_,?_⟩
    · cases k : a.kind <;> simp only [k] at target ⊢
      omega
    intro arm here
    have := arms arm here
    omega
  · intro e hit
    by_cases mem : e ∈ g.nodes.val
    case neg => exact delta.terms e hit mem
    have term := old.terms e mem
    generalize e.term = t at term ⊢
    cases term with
    | hole => exact .hole
    | grace inside => exact .grace (inside.trans_le nodes)
    | ordinary addr =>
      apply TermAddress.ordinary
      cases t <;> simp only [Host.Bounds.Term,stable.names] at addr ⊢
      all_goals first
        | exact addr
        | omega
        | exact ⟨by omega,addr.2.1,by omega,fun r h => (addr.2.2.2 r h).trans_le rows⟩
  · intro v hit
    by_cases mem : v ∈ g.rows.val
    · exact fun i hi => (old.rows v mem i hi).trans_le nodes
    exact delta.rows v hit mem
  · intro v hit
    by_cases mem : v ∈ g.links.val
    · exact fun i hi => (old.operands v mem i hi).trans_le nodes
    exact delta.operands v hit mem
  intro v hit
  by_cases mem : v ∈ g.patterns.val
  case neg => exact delta.patterns v hit mem
  intro p here
  obtain ⟨addr,site⟩ := old.patterns v mem p here
  refine ⟨?_,site⟩
  cases k : p.kind <;> simp only [k,stable.names] at addr ⊢ <;> first | exact addr | omega

private theorem Valid.arena (ok : Valid g) (small : cells g ≤ 1613812736)
    (low : linkUnits g < 134217728) : Configured.Schedule.Arena g := by
  have wide : 4294967295 ≤ Usize.max := by scalar_tac
  unfold linkUnits at low
  refine ⟨by omega,?_,?_,ok.bodies,ok.terms,ok.rows,ok.operands,ok.patterns⟩
  · intro v mem
    have bound : v.val.length ≤ (g.patterns.val.map fun w => w.val.length).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨_,mem,rfl⟩)
    omega
  intro v mem
  have bound : v.val.length ≤ (g.links.val.map fun w => w.val.length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨_,mem,rfl⟩)
  omega

theorem Opening.arena (o : Opening) : Configured.Schedule.Arena o.l.program := by
  have bounds := o.size
  exact (valid o).arena (by omega) (by omega)

structure Extra (g h : graph.Graph) : Prop where
  increase : Increase g h
  fresh : Fresh g h

/-- Only signature computation can overwrite a pattern. -/
theorem Picked.kept (q : Picked o) (old : q.h.patterns.val <+: q.k.patterns.val) :
    Kept q.h q.k := ⟨q.lists.spine.stable,q.lists.spine.nodes,old,q.lists.spine.stamps⟩

theorem Edited.storage (q : Edited o)
    (old : q.h.patterns.val <+: q.k.patterns.val)
    (one : Extra o.l.program q.h) (two : Extra q.h q.k) (three : Extra q.k q.z) :
    Configured.Schedule.Arena q.z ∧ nodeUnits q.z < 33554432 ∧ linkUnits q.z < 134217728 := by
  have a := (valid o).grow one.fresh one.increase q.toDetected.kept
  have b := a.grow two.fresh two.increase (q.toPicked.kept old)
  have c := b.grow three.fresh three.increase q.kept
  have initial := o.size
  obtain ⟨_,_,n₁,l₁,s₁⟩ := one.increase
  obtain ⟨_,_,n₂,l₂,s₂⟩ := two.increase
  obtain ⟨_,_,n₃,l₃,s₃⟩ := three.increase
  exact ⟨c.arena (by omega) (by omega),by omega,by omega⟩

end RustM4.Sheet.SourceSheetResolution
