import Proofs.M4.SourceScheduledEntry
import Proofs.M4.SourceScheduleVolume
import Proofs.M4.SourceScheduleEntry
import Proofs.M4.SourceSettlingLists
import Proofs.M4.SourceParserActions

/-! The first scopes record the names of each list once. The entry meter of a program with a root
pays twice for these lists, so the recorded names fill at most half of a table. -/

namespace RustM4.Configured.SourceKeeping

open Aeneas.Std katlang_kernel Ownership SourceImage SourceAdmission.SourceBranches

variable {g : graph.Graph} {p : prelude.Prelude} {s t : scope.Scopes}
  {a base math : graph.Algorithm} {i : graph.Instance} {cost : Nat → Nat} {ts : Jobs}

/-- The traversal keeps the account of the recorded names. -/
private theorem run_credit {w : Work} {t : scope.Scopes} {ts : Jobs} (space : TraversalSpace g cost)
    (start : Initial s g p base math) (data : Outer g p base math)
    (read : g.bodies.val[i.val]? = some a) (trace : Prefix g p s (firstTask p i a) t ts)
    (credit : BinderCredit t cost) (tables : Tables t) (dir : Directory g t) (work : Stack w ts) :
    ∃ u, scope.Builder.run_loop ⟨t,w,p⟩ g = .ok (u,p) ∧ BinderCredit u cost ∧ Census g u := by
  cases chosen : ts with
  | nil =>
    rw [chosen] at work
    exact ⟨t,by rw [scope.Builder.run_loop]; simp [Stack.nil work],credit,trace.census start.census⟩
  | cons x tail =>
    rw [chosen] at work trace
    obtain ⟨r,pop,stack⟩ := Stack.pop work
    have allowed := space.next start data read trace credit
    obtain ⟨u,z,ys,reuse,step,tabs,d,ready,ev⟩ := event_once allowed tables dir stack
    have kept := credit.after space.heads (trace.keys (first_keys p read)) ev reuse
    obtain ⟨v,run,done⟩ := run_credit space start data read (.next trace ev) kept tabs d ready
    refine ⟨v,?_,done⟩
    rw [scope.Builder.run_loop,pop,bind_ok]
    simp [step,run]
termination_by (rooms t,total charge ts)
decreasing_by subst ts; exact consumes ev

private theorem build_half (space : TraversalSpace g cost) (data : Outer g p base math)
    (read : g.bodies.val[i.val]? = some a) (call : scope.build g p (some i) = .ok s) :
    2 * s.captures.entries.val.length ≤ Usize.max := by
  obtain ⟨first,w,init,_,pending,run⟩ := Ownership.start data read
  obtain ⟨t,done,credit,count⟩ := run_credit space init.initial data read .refl init.initial.credit
    init.tables init.directory pending
  have whole : scope.build g p (some i) = inspected t g p := by rw [run,done,bind_ok]; rfl
  have same := inspection_keeps_sites (s := t) (p := p) (g := g) (whole.symm.trans call)
  obtain ⟨ids,once,seen,spent⟩ := credit
  have within : ids.Subperm (List.range g.patterns.val.length) := by
    apply once.subperm
    intro i hit
    exact List.mem_range.mpr
      (count.indexed ▸ (List.getElem?_eq_some_iff.mp (seen i hit)).choose)
  have old : total cost ids ≤ total cost (List.range g.patterns.val.length) := subcost within cost
  have room := space.heads.room
  rw [same.captures]
  omega

/-- The first scopes are those of the root. -/
private theorem begin_scopes {l : Loaded} {a : Analysis} {old}
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) :
    scope.build l.program l.prelude l.root = .ok a.scopes := by
  rw [katlang_kernel.begin] at start
  obtain ⟨⟨_,_,_⟩,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨⟨_,root⟩,_,start⟩ := returned start
  obtain ⟨_,built,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  obtain ⟨_,_,start⟩ := returned start
  have same : root = l.root := congrArg (fun p => p.2.2) (Result.ok_injective start)
  rw [← congrArg (fun p => p.1.scopes) (Result.ok_injective start),← same]
  exact built

/-- **The names that the first scopes record fill at most half of a table.** -/
theorem begin_captures {l : Loaded} {a : Analysis} {old} (input : Schedule.Input l)
    (start : katlang_kernel.begin l = .ok (a,old,l.root)) :
    2 * a.scopes.captures.entries.val.length ≤ Usize.max := by
  obtain ⟨single,_,live⟩ := Expansion.ParserJobs.source_parser_actions.documents
  obtain ⟨t,cap,profile,ops,policy,inputs,d,j,fit,legal,read,root,run,image,_,active⟩ := input
  have built := begin_scopes start
  have entry : l.root = some j := by
    obtain ⟨_,_,_,_,_,_,_,_,same,_⟩ := image
    exact same.trans root
  obtain ⟨_,_,outer⟩ := image.outer read ParserRoom.Meter.parser_storage fit
  obtain ⟨_,_,_,get⟩ := image.position read entry
  rw [entry] at built
  by_cases localOnly : Unloaded.Local l inputs
  · obtain ⟨_,room⟩ := Unloaded.space read fit run image localOnly active.1
      (Unloaded.local_shape read fit run image localOnly)
    exact build_half room outer get built
  cases inputs with
  | none => exact (localOnly (.inl rfl)).elim
  | some table =>
    obtain ⟨_,room⟩ := (single.single.imported live fit legal read run
      (fun h => localOnly (.inr h))).2 policy active.1
    exact build_half room outer get built

end RustM4.Configured.SourceKeeping
