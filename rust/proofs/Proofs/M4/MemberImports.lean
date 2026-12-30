import Proofs.M4.MemberDeclarations
import Proofs.M4.MemberSplice

/-! The loader may return from a cache hit, finish a fresh import, keep a
pending body or stop on a refusal. Every path retains the owner table. -/

namespace RustM4.SourceImage.PropertyOwners

open Aeneas.Std katlang_kernel Access.Placement.Pass Access.Root

namespace Tracking

variable {base : graph.Graph}

set_option maxHeartbeats 550000 in
private theorem namesLoop : ∀ iter arena targets active cached,
    State base arena → Builds base (modules.acquire.Loader.new_loop0 iter arena targets active cached) := by
  apply modules.acquire.Loader.new_loop0.fixpoint_induct
    (motive := fun loop => ∀ iter arena targets active cached, State base arena → Builds base (loop iter arena
      targets active cached))
  · frame_admissible
  · intro loop ih iter arena targets active cached prior
    dsimp only
    repeat' first | (apply ih; owner_fact) | owner_step

set_option maxHeartbeats 550000 in
private theorem makeLoader : ∀ arena settings inputs,
    State base arena → Builds base (modules.acquire.Loader.new arena settings inputs) := by
  intro arena settings inputs prior
  unfold modules.acquire.Loader.new
  repeat' first | (apply namesLoop; owner_fact) | owner_step

private theorem defer : ∀ self arena clause load c,
    State base arena → Builds base (modules.acquire.Loader.defer self arena clause load c) := by
  intro self arena clause load c prior
  unfold modules.acquire.Loader.defer
  repeat' owner_step

set_option maxHeartbeats 900000 in
private theorem spelling : ∀ self arena notices load c,
    State base arena → Builds base (modules.acquire.Loader.spelling self arena notices load c) := by
  intro self arena notices load c prior
  unfold modules.acquire.Loader.spelling
  repeat' first | (apply defer; owner_fact) | owner_step

set_option maxHeartbeats 2800000 in
private theorem parsed : ∀ self arena notices r unit room,
    State base arena → Builds base (modules.acquire.Loader.parsed self arena notices r unit room) := by
  intro self arena notices r unit room prior
  unfold modules.acquire.Loader.parsed
  repeat' first | (apply append; owner_fact) | owner_step

set_option maxHeartbeats 900000 in
private theorem accepted : ∀ self arena notices r room text,
    State base arena → Builds base (modules.acquire.Loader.accept self arena notices r room text) := by
  intro self arena notices r room text prior
  unfold modules.acquire.Loader.accept
  repeat' first | (apply parsed; owner_fact) | owner_step

set_option maxHeartbeats 900000 in
private theorem fetched : ∀ self arena notices inputs r,
    State base arena → Builds base (modules.acquire.Loader.fetch self arena notices inputs r) := by
  intro self arena notices inputs r prior
  unfold modules.acquire.Loader.fetch
  repeat' first | (apply accepted; owner_fact) | owner_step

private theorem cacheHit : ∀ self arena notices r unit,
    State base arena → Builds base (modules.acquire.cache.Loader.hit self arena notices r unit) := by
  intro self arena notices r unit prior
  unfold modules.acquire.cache.Loader.hit
  repeat' first | (apply splice; owner_fact) | owner_step

set_option maxHeartbeats 1600000 in
private theorem visit : ∀ self arena notices inputs c load,
    State base arena → Builds base (modules.acquire.Loader.visit self arena notices inputs c load) := by
  intro self arena notices inputs c load prior
  unfold modules.acquire.Loader.visit
  repeat' first
    | (apply spelling; owner_fact)
    | (apply fetched; owner_fact)
    | (apply cacheHit; owner_fact)
    | owner_step

set_option maxHeartbeats 900000 in
private theorem finalize : ∀ self arena notices r unit prior,
    State base arena → Builds base (modules.acquire.cache.Loader.finish self arena notices r unit prior) := by
  intro self arena notices r unit prior prior
  unfold modules.acquire.cache.Loader.finish
  repeat' first | (apply splice; owner_fact) | owner_step

private theorem step : ∀ self arena notices inputs task,
    State base arena → Builds base (modules.acquire.Loader.step self arena notices inputs task) := by
  intro self arena notices inputs task prior
  unfold modules.acquire.Loader.step
  repeat' first | (apply visit; owner_fact) | (apply finalize; owner_fact) | owner_step

set_option maxHeartbeats 550000 in
private theorem executeLoop (inputs) : ∀ self arena notices,
    State base arena → Builds base (modules.acquire.Loader.execute_loop self arena notices inputs) := by
  apply modules.acquire.Loader.execute_loop.fixpoint_induct inputs
    (motive := fun loop => ∀ self arena notices, State base arena → Builds base (loop self arena notices))
  · frame_admissible
  · intro loop ih self arena notices prior
    dsimp only
    repeat' first | (apply ih; owner_fact) | (apply step; owner_fact) | owner_step

private theorem execute : ∀ self arena notices inputs,
    State base arena → Builds base (modules.acquire.Loader.execute self arena notices inputs) := by
  intro self arena notices inputs prior
  unfold modules.acquire.Loader.execute
  repeat' first | (apply executeLoop; owner_fact) | owner_step

set_option maxHeartbeats 550000 in
theorem load : ∀ arena root prelude settings inputs notices,
    State base arena → Builds base (modules.acquire.load arena root prelude settings inputs notices) := by
  intro arena root prelude settings inputs notices prior
  unfold modules.acquire.load
  repeat' first | (apply makeLoader; owner_fact) | (apply execute; owner_fact) | owner_step

end Tracking

theorem load : ∀ arena root prelude settings inputs notices,
    Listed arena → Built (modules.acquire.load arena root prelude settings inputs notices) :=
  fun arena root prelude settings inputs notices prior => Tracking.projected
    (Tracking.load (base := arena) arena root prelude settings inputs notices ⟨prior,id⟩)

end RustM4.SourceImage.PropertyOwners
