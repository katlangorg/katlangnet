import Proofs.M4.ResourceStart
import Proofs.M4.InitialImage

/-! Address space for the loader includes the caller's full resource
table, even if acquisition has no syntax root to visit. The same
caller bound pays for operation signatures and resource keys. -/

namespace RustM4.SourceImage.Resources

open Aeneas.Std katlang_kernel Lowering

def Room (d : raw.Document) (ops : Slice prelude.Operation)
    (inputs : Option modules.source.Inputs) :=
  allocationCount d + ((358 + Allocation.cost ops.val : Nat) +
    (count (CallerTables.resources inputs) + 1 : Nat) : Nat) + 1 ≤ Usize.max

theorem sufficient {d : raw.Document} {ops : Slice prelude.Operation} {inputs}
    (small : 4 * (allocationCount d + 360) ≤ 3 * Usize.max)
    (fit : CallerTables.Fits ops inputs) : Room d ops inputs := by
  simp only [CallerTables.Fits] at fit
  simp only [Room,Allocation.cost,count,Resource]
  omega

structure Idle (g : graph.Graph) (s : modules.source.Modules) (n : graph.Names) : Prop where
  names : Words.Embeds g.names n
  valid : Words.Indexed n
  missing : s.missing = false
  cancelled : s.cancelled = false
  sources : s.sources.val = []
  splices : s.splices.val = []
  requests : s.requests.val = []
  pending : s.deferred.val = []

theorem idle {g : graph.Graph} {p : prelude.Prelude} {ops : Slice prelude.Operation}
    (cat : Catalogue g p ops) (settings : modules.acquire.Settings)
    (inputs : Option modules.source.Inputs) (reports : reports.Reports)
    (valid : Words.Indexed g.names)
    (room : g.names.words.val.length + count (CallerTables.resources inputs) ≤ Usize.max) :
    ∃ s n, modules.acquire.load g none p settings inputs reports =
      .ok (s,{g with names := n},reports) ∧ Idle g s n := by
  cases inputs with
  | none =>
    simp only [modules.acquire.load,modules.source.Modules.new,Configured.absent cat reports,
      bind_ok,uncurry_apply_pair]
    exact ⟨_,g.names,rfl,Words.Embeds.refl _,valid,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | some table =>
    obtain ⟨l,n,call,init⟩ := start settings table valid room
    exact ⟨l.state,n,by simp [modules.acquire.load,call],init.names,init.targets.names,
      init.missing,init.cancelled,init.sources,init.splices,init.requests,init.waiting⟩

end RustM4.SourceImage.Resources
