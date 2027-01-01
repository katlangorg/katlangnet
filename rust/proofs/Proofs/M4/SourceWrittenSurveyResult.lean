import Proofs.M4.SourceWrittenSurveyUses

/-! What remains after tracking the scans and transporting the queries
is a property of the forest of detected consumers. Shared nodes need a
single incoming role. The property makes no reference to a use table,
a selected row or the rewriting pass. -/

namespace RustM4.Configured.SourceWrittenSurvey

open Aeneas.Std katlang_kernel Ownership SourceFinalSurvey

variable {b : Analysis} {x : Run b} {m : Roles.Inputs} {spell : Spell}

def Coherent (g : graph.Graph) (r : Roles.References) (m : Roles.Inputs) : Prop :=
  ∀ n a z, InBody g r m (n,a) → InBody g r m (n,z) → a = z

/-- All the recorded positions, in order, and a trace containing their
visits. This also accounts for the uses which were overwritten. -/
structure Surveyed (x : Run b) (m : Roles.Inputs) : Prop where
  frame : Bridge x
  order : b.scopes.order.val ⊆ b.selection.system.order.val
  row : ∀ i l, Applies b i l → Row x.picked (priorRefs x) m i l (output x.picked i) b.selection
  last : ∀ i l, Applies b i l → ∀ xs,
    Roles.Uses x.picked (priorRefs x) m i l (output x.picked i) l.written.val xs →
    ∀ p ∈ xs, ∃ a u, InBody x.picked (priorRefs x) m (p.1,a) ∧
      b.selection.system.uses.val[p.1.val]? = some u ∧ Mark b.program (refs b) p.1 a u

theorem surveyed (x : Run b) (inj : Function.Injective spell)
    (ask : Roles.Queries b.selection b.program (refs b) spell m)
    (unique : b.facts.recovered.entries.val = []) : Surveyed x m := by
  obtain ⟨c,w,d,u,start,call,clean,same,cache⟩ := closing_cached x
  have z := bridge x m unique
  have old : View x.picked (priorRefs x) x.picked (priorRefs x) :=
    ⟨.refl _,z.view.before,z.view.before⟩
  obtain ⟨_,trees⟩ := planted x
  obtain ⟨paid,record,h⟩ := traced old (.refl _) m trees (output x.picked) start call clean
  have fields : Columns c b.selection :=
    ⟨same.alike.signatures.trans h.columns.signatures,same.earlier.trans h.columns.earlier,
      same.alike.equations.trans h.columns.equations,same.alike.answers.trans h.columns.answers⟩
  obtain ⟨ys,marks,origin,covers⟩ := h.scan_all (inside x) old trees (z.answers fields inj ask) (cache paid)
  have live : ∀ i l, Applies b i l → i ∈ c.system.order.val ∧ Live x.picked (priorRefs x) c i l := by
    rintro i l ⟨level,hit,off,a,read,kind,none⟩
    obtain ⟨old,found,was,assignment,_⟩ := z.body i a read kind
    refine ⟨start.all hit,level,?_,old,found,was.symm ▸ kind,assignment.trans none⟩
    rw [← record.blocked]
    unfold Lifting.blocked at off
    rw [same.alike.ranges,same.alike.interrupted] at off
    exact off
  refine ⟨z,by rw [same.order]; exact record.entered.all,?_,?_⟩
  · intro i l on
    unfold Row
    rw [same.rows]
    exact record.rows i (live i l on).1 l (live i l on).2
  · intro i l on xs path p mem
    obtain ⟨zs,steps,sub⟩ := covers i (live i l on).1 l (live i l on).2
    cases uses_unique path steps
    have visited := List.mem_map_of_mem (f := Prod.fst) (sub mem)
    obtain ⟨a,u,hit,atU,role,callee⟩ := marks.mark p.1 visited
    obtain ⟨y,atY,mode,call⟩ := same.read atU
    refine ⟨a,y,origin _ hit,atY,mode.trans role,?_⟩
    intro e atE bare
    have low := marks.low p.1 visited
    have before := List.getElem?_eq_getElem low
    cases Option.some.inj ((SourceRecording.prefix_read z.view.more.nodes before).symm.trans atE)
    exact call.trans ((callee _ before bare).trans (callee_same z.toReturned low).symm)

theorem Surveyed.survey (done : Surveyed x m) (agree : Coherent x.picked (priorRefs x) m) :
    Completion.WrittenSurvey b.selection b.program (refs b) m := by
  intro i a l body kind level hit off assign _
  have on : Applies b i l := ⟨level,hit,off,a,body,kind,assign⟩
  obtain ⟨old,stored,was,_,rows⟩ := done.frame.body i a body kind
  obtain ⟨xs,v,steps,read,order⟩ := done.row i l on
  refine ⟨done.order hit,_,xs,v,rows,done.frame.uses stored (was.symm ▸ kind) steps,read,order,?_⟩
  intro p mem
  obtain ⟨a,u,prior,atU,mode,target⟩ := done.last i l on xs steps p mem
  exact ⟨u,atU,mode.trans (agree p.1 a p.2 prior ⟨i,l,xs,level,steps,mem⟩),target⟩

end RustM4.Configured.SourceWrittenSurvey
