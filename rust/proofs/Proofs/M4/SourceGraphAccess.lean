import Proofs.M4.SourceInstalledRoot
import Proofs.M4.SourceVisitFacts
import Proofs.M4.SourceSpliceAccess
import Proofs.M4.UnloadedSupport

/-! Address bounds before a new child scan. A prior installation was
already checked before issuing that child's visits. A cache hit or
completion can redirect a member or install a block. In both cases
the source table supplies the exact destination of the write. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery
open modules.acquire Configured

structure GraphAccess (g : graph.Graph) : Prop where
  edges : Ownership.Edges g
  safe : Absent.Readable g

variable {l k : Loader} {g h : graph.Graph} {n out : reports.Reports}
  {price : Nat} {o : Origin} {units ids : List graph.Unit} {todo tasks : List Step}
  {r : Request} {item : SourceImage.Resource} {x : Step}

namespace GraphAccess

theorem initial (first : Departure price o l g n tasks) : GraphAccess g := by
  cases first with
  | start fit _ read _ stage _ _ _ _ _ built _ _ _ _ =>
    let policy : budget.Policy := ⟨budget.MAX_BYTES,none⟩
    obtain ⟨edges,safe⟩ := addresses stage read (Unloaded.without_resources fit) policy
    exact ⟨Unloaded.extended built.names edges,Unloaded.readable safe _⟩

private theorem pending {i} (edit : Marked g h i none) : Unloaded.Flags g h := by
  obtain ⟨a,bs,get,rfl,set⟩ := edit
  refine ⟨rfl,.refl _,?_,?_,?_⟩
  · change bs.val.length = _
    rw [set,List.length_set]
  · change Ownership.total Ownership.propertyCount bs.val = _
    rw [set]
    have delta := Ownership.change_total Ownership.propertyCount get {a with pending := true}
    exact Nat.add_right_cancel delta
  intro b hit
  change b ∈ bs.val at hit
  rw [set] at hit
  rcases List.mem_or_eq_of_mem_set hit with old|rfl
  · exact ⟨b,old,b.pending,rfl⟩
  exact ⟨a,List.mem_of_getElem? get,true,rfl⟩

theorem flags {ps} (prior : GraphAccess g) (edits : SourceImage.Flags g ps h) :
    GraphAccess h := by
  induction edits with
  | none => exact prior
  | next edit _ ih =>
    have keep := pending edit
    exact ih ⟨keep.edges prior.edges,keep.readable prior.safe⟩

theorem issued (prior : GraphAccess g) (words : Words.Embeds g.names h.names)
    (ranges : ∀ s, Recorded k.state (Imported.next l) s → NewRegions l g r item)
    (step : Issued l g r item k h out todo tasks) : GraphAccess h := by
  cases step with
  | unchanged same =>
    rw [same]
    exact ⟨Unloaded.extended words prior.edges,Unloaded.readable prior.safe _⟩
  | @child room text v s sources arena root a left held xs depth count nested log response
      saved clean low put tagged scan record =>
    have region := ((ranges _ record).children depth count room nested text response v log)
      s sources saved clean low arena root a left put
    rw [tagged]
    exact ⟨region.edges,region.readable⟩

theorem after (prior : GraphAccess g) (before : Walking price o l g units (x :: todo))
    (head : AtHead o l g x) (call : Loader.step l g n o.table x = .ok (k,h,out))
    (step : Effect o l g n units todo x k h out ids tasks) : GraphAccess h := by
  have words := step.words
  have files := before.loaded.state.files
  cases step with
  | refused => exact prior
  | deferred tag run =>
    obtain ⟨_,_,edits,_⟩ := flag_write (Loading.postponed tag run)
    exact prior.flags edits
  | @fresh c y t word record _ _ _ _ _ sel empty fetch =>
    have room := (before.loaded.booked.limits files).2
    refine prior.issued (r := requestAt l c y t) words ?_ (issued_stack room fetch)
    intro s hit
    exact (head (entered_eager call room hit) t word record sel).2.2 empty
  | cached _ _ entry root hit =>
    cases hit with
    | over => exact prior
    | paid _ _ _ edit _ =>
      obtain ⟨edges,safe⟩ := source_splice_access prior.edges prior.safe
        (file_root files entry root) edit
      exact ⟨edges,safe⟩
  | closed frame _ edit _ =>
    obtain ⟨edges,safe⟩ := source_splice_access prior.edges prior.safe
      (file_root files frame.entry frame.root) edit
    exact ⟨edges,safe⟩

end GraphAccess

theorem Journey.access (path : Journey price o l g n units tasks) : GraphAccess g := by
  induction path with
  | beginAt first => exact GraphAccess.initial first
  | advance _ before _ _ _ head call change _ _ ih =>
    exact ih.after (before.work _) head call change

end RustM4.SourceAdmission.SourceBranches
