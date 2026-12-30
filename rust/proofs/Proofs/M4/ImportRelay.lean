import Proofs.M4.InactiveBegin
import Proofs.M4.Queue

/-! Loader.parsed forwards the retained diagnostics in order and
relays a possible truncation marker at the next index. It pushes the
original request together with the error count after those writes. -/

namespace RustM4.SourceImage.Imported

open Aeneas.Std katlang_kernel RustM2 Lowering modules.acquire

variable {r : Request} {u : graph.Unit} {n : reports.Reports}

private theorem relay {it : Cursor diagnostics.Diagnostic} {xs} (rest : Rest it.iter xs)
    (bound : it.count.val + xs.length ≤ Usize.max) (r : Request) (u : graph.Unit) :
    ∃ out, Loader.parsed_loop it n r u = .ok (out,r) := by
  induction xs generalizing it n with
  | nil =>
    rw [Loader.parsed_loop,last rest,bind_ok]
    exact ⟨_,rfl⟩
  | cons d xs ih =>
    obtain ⟨j,get,more,inc⟩ := RustM4.advance (it := it) rest bound
    rw [Loader.parsed_loop,get,bind_ok]
    obtain ⟨a,step⟩ := Configured.report n .Loading r.site (.Loading (.Warning u it.count)) d.severity
    simp only [step,bind_ok,uncurry_apply_pair]
    rw [List.length_cons] at bound
    exact ih more (by omega)

def Dropped (r : Request) (u : graph.Unit) (d : diagnostics.Notices)
    (before after : reports.Reports) : Prop :=
  match d.dropped with
  | none => after = before
  | some level => reports.Reports.record before .Loading r.site
      (.Loading (.Warning u (alloc.vec.Vec.len d.prefix))) level = .ok after

def Relayed (r : Request) (u : graph.Unit) (d : diagnostics.Notices)
    (before after : reports.Reports) : Prop :=
  ∃ middle, Loader.parsed_loop (enumerated d.prefix) before r u = .ok (middle,r) ∧
    Dropped r u d middle after

theorem warnings (r : Request) (u : graph.Unit) (d : diagnostics.Notices) (n : reports.Reports) :
    ∃ out, Relayed r u d n out := by
  obtain ⟨middle,seen⟩ := relay (it := enumerated d.prefix) (n := n)
    (iterates d.prefix) (by simp [enumerated]) r u
  cases drop : d.dropped with
  | none => exact ⟨middle,middle,seen,by simp [Dropped,drop]⟩
  | some level =>
    obtain ⟨out,run⟩ := Configured.report middle .Loading r.site
      (.Loading (.Warning u (alloc.vec.Vec.len d.prefix))) level
    exact ⟨out,middle,seen,by simpa only [Dropped,drop] using run⟩

end RustM4.SourceImage.Imported
