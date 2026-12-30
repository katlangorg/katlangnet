import Proofs.M4.ReopenSelection
import Proofs.M4.WrittenPlaces
import Proofs.M4.Choice

/-! A terminal meter after settlement still passes through retention,
overlay initialization, signature initialization and the rewrite
entry. These calls must return successfully even without a root. -/

namespace RustM4.Configured

open Aeneas.Std katlang_kernel

variable {a : Analysis} {s : scope.Scopes} {f : «structure».Facts}
  {layers : «structure».solve.Layers} {m : budget.Meter}

theorem fresh_map (g : graph.Graph) {start : overlay.Map} (empty : overlay.Map.empty = .ok start) :
    ∃ t, overlay.Map.extend start g = .ok t ∧ Lifting.Positions start t g := by
  apply Lifting.positions
  simp only [overlay.Map.empty,scope.Index.new,catalog.Catalog.new,bind_ok] at empty
  cases Result.ok_injective empty
  exact Nat.zero_le _

theorem retain_eager (d : materialization.Deferred) (g : graph.Graph)
    (p : prelude.Prelude) (quiet : s.regions.val = []) :
    ∃ k, materialization.Deferred.retain d g s p = .ok k ∧
      «structure».solve.Layers.new p = .ok k.layers ∧ k.policy = d.policy := by
  have isEmpty : alloc.vec.Vec.is_empty s.regions = .ok true := by
    simp [alloc.vec.Vec.is_empty,alloc.vec.Vec.length,quiet]
  obtain ⟨l,ok⟩ : ∃ l, «structure».solve.Layers.new p = .ok l := by
    simp only [«structure».solve.Layers.new,«structure».Facts.empty,«structure».opens.Offers.new,
      scope.Index.new,catalog.Catalog.new,bind_ok]
    exact ⟨_,rfl⟩
  simp only [materialization.Deferred.retain,isEmpty,bind_ok,ok]
  exact ⟨_,rfl,rfl,rfl⟩

structure Unfinished (a b : Analysis) (s : scope.Scopes) (m : budget.Meter) : Prop where
  table : b.program = a.program
  scopes : b.scopes = s
  meter : b.meter = m
  check : b.structural = a.structural
  selection : b.selection.finished = false
  applied : b.rewrites.complete = false
  skipped : b.rewrites.stopped = none
  source : b.document = a.document
  provisional : b.provisional = a.provisional
  withheld : b.withheld = a.withheld
  preserved : b.reports = a.reports
  admitted : b.admission = a.admission

theorem resolve_stopped (root : Option graph.Instance)
    (initial : signature.Selection.empty = .ok a.selection) (blank : overlay.Map.empty = .ok a.map)
    (run : «structure».settle a.program a.scopes a.facts a.deferred.layers a.meter =
      .ok (s,f,layers,m)) (quiet : s.regions.val = []) (stop : m.failure ≠ none) :
    ∃ b, resolve a root = .ok b ∧ Unfinished a b s m ∧ Lifting.Positions a.map b.map a.program := by
  obtain ⟨k,saved,_⟩ := retain_eager {a.deferred with layers} a.program a.prelude quiet
  obtain ⟨map,positions,written⟩ := fresh_map a.program blank
  obtain ⟨t,setup,ok⟩ := Lifting.reopen (Lifting.CanReopen.initial a.program initial)
  have reset := Lifting.withheld (s := s) (facts := f) (map := map) setup (.inr stop)
  have idle : a.selection.finished = false ∧ a.selection.interrupted = none := by
    simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,
      catalog.Catalog.new,bind_ok] at initial
    exact (by rw [←Result.ok_injective initial];exact ⟨rfl,rfl⟩)
  obtain ⟨_,failed⟩ := Option.ne_none_iff_exists'.mp stop
  cases why : a.structural <;>
    simp [resolve,run,saved,positions,failed,core.option.Option.is_none,
      why,reset,ok.finished,ok.interrupted,idle.1,idle.2,
      rewrite.apply,rewrite.Rewrites.empty,scope.Index.new,catalog.Table.new,catalog.Catalog.new,
      core.option.Option.is_some] <;>
    exact ⟨⟨rfl,rfl,rfl,why.symm,by first | exact ok.finished | exact idle.1,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,written⟩

end RustM4.Configured
