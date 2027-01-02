import Proofs.M4.PassIndexes
import Proofs.M4.ActiveEntry
import Proofs.M4.OriginRank
import Proofs.M4.SelectionReceipt
import Proofs.M4.SettlementKeys

/-! Resolution preserves all body slots and all spellings, including
after the identifier pass and the synthetic admission wrapper. The
extension of the scope table therefore adds no lexical levels. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel Ownership Access

variable {l : Loaded} {a b x z : Analysis} {s : scope.Scopes}

theorem preserved_parents {root old exit}
    (pass : passes l = .ok z) (pub : publish z = .ok a)
    (start : katlang_kernel.begin l = .ok (x,old,root)) (same : x.program = l.program)
    (next : resolve x root = .ok b) (trace : Applied.Resolution x {b with meter := exit})
    (aligned : Tables x.scopes)
    (size : x.scopes.levels.val.length = l.program.bodies.val.length) :
    Lineage x.scopes a.scopes l.program ∧ a.program.names = l.program.names ∧
    a.program.members = l.program.members ∧ a.scopes.properties = x.scopes.properties ∧
    Tables a.scopes ∧ (Aligned x.scopes.excluded → Aligned a.scopes.excluded) := by
  obtain ⟨index,names,members⟩ := Placement.published_index pub
  obtain ⟨frame,copy⟩ := Placement.after_resolution pass start next trace
  rw [same] at frame
  obtain ⟨_,_,_,_,_,_,_,_,_,settle,_⟩ := trace.stages
  have updates := Settlement.updates settle
  have hist := updates.tracks (.refl _)
  have before : Tables b.scopes :=
    ⟨by rw [hist.properties]; exact aligned.properties,
      by rw [hist.captures]; exact aligned.binders,updates.indexes.1 aligned.promotions⟩
  rw [index]
  have final : z.scopes.properties = x.scopes.properties ∧ Tables z.scopes ∧
      (Aligned x.scopes.excluded → Aligned z.scopes.excluded) := by
    rcases copy with eq | build
    · rw [eq]
      exact ⟨hist.properties,before,updates.indexes.2⟩
    obtain ⟨keep,names,keys,ok⟩ := completed_indices build
    refine ⟨keep.trans hist.properties,⟨?_,ok before.binders,?_⟩,?_⟩
    · rw [keep]; exact before.properties
    · rw [names]; exact before.promotions
    rw [keys]; exact updates.indexes.2
  refine ⟨?_,names.trans frame.names,members.trans frame.members,final⟩
  have levels : z.scopes.levels.val = b.scopes.levels.val := by
    rcases copy with eq | build
    · rw [eq]
    rw [completed_levels build,hist.length,size,frame.fixed.length]
    simp
  constructor
  · rw [levels,hist.levels,size,Nat.sub_self]
    simp
  rcases copy with eq | build
  · exact ⟨0,by rw [eq,hist.sites]; simp⟩
  rw [completed_sites build,hist.sites]
  exact ⟨_,rfl⟩

theorem ranked_submission {t cap profile ops policy inputs d}
    (call : with_modules t cap profile ops policy inputs = .ok a)
    (within : ¬Loading.Over t inputs)
    (read : parser.parse t cap profile = .ok d)
    (run : acquire t d profile ops policy inputs = .ok l)
    (active : a.rewrites.complete = true)
    (build : scope.build l.program l.prelude l.root = .ok s)
    (source : Completion.ScopeOrigins l.program l.prelude l.root s) (initial : Tables s) :
    a.scopes.levels.val.length = l.program.bodies.val.length ∧
    a.scopes.levels.val.length < Usize.max ∧ a.program.names = l.program.names ∧
    a.program.members = l.program.members ∧ a.scopes.properties = s.properties ∧
    Tables a.scopes ∧ (Aligned s.excluded → Aligned a.scopes.excluded) ∧
    ∃ height, Ranked a.scopes height := by
  obtain ⟨_,_,first,old,root,staged,parse,take,entry,step,_,changes,_,_,get,graph,_,ready⟩ :=
    Applied.receipt call within
  cases Result.ok_injective (parse.symm.trans read)
  cases Result.ok_injective (take.symm.trans run)
  obtain ⟨⟨_,_,_,trace,_⟩,rfl⟩ := ready (by rwa [←changes])
  cases Result.ok_injective (get.symm.trans build)
  obtain ⟨size,_,rank⟩ := ordered_origins source
  rw [Route.normal within,read,bind_ok,run,bind_ok,katlang_kernel.complete] at call
  obtain ⟨z,pass,pub⟩ := returned call
  obtain ⟨history,names,members,properties,tables,excluded⟩ :=
    preserved_parents pass pub entry graph step trace initial size
  have count : a.scopes.levels.val.length = l.program.bodies.val.length :=
    history.length.trans (by rw [size,Nat.max_self])
  exact ⟨count,by rw [count]; exact starting_room entry trace.clean,names,members,
    properties,tables,excluded,_,history.order rank⟩

end RustM4.Configured
