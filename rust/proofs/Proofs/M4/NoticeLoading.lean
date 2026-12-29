import Proofs.M4.NoticeCalls

/-! The visible loading sink can cross pending visits, failed fetches,
cached views and warning relays. Follow both the request stack and
the module-disabled path. -/

namespace RustM4.Reporting.Pass

open Aeneas.Std katlang_kernel Access.Root

theorem absentLoop (g key) : ∀ self cur found,
    Preserves self (modules.unavailable_loop g self key cur found) := by
  apply modules.unavailable_loop.fixpoint_induct g key
    (motive := fun loop => ∀ self cur found, Preserves self (loop self cur found))
  · frame_admissible
  intro loop ih self cur found
  dsimp only
  repeat' first | apply ih | notice_step

theorem unavailable : ∀ g root p self,
    Preserves self (modules.unavailable g root p self) := by
  intro g root p self
  unfold modules.unavailable
  repeat' first | apply absentLoop | notice_step

theorem refuse : ∀ loader self site issue,
    Preserves self (modules.acquire.Loader.refuse loader self site issue) := by
  intro loader self site issue
  unfold modules.acquire.Loader.refuse
  repeat' notice_step

theorem warnings (r unit) : ∀ it self,
    Preserves self (modules.acquire.Loader.parsed_loop it self r unit) := by
  apply modules.acquire.Loader.parsed_loop.fixpoint_induct r unit
    (motive := fun loop => ∀ it self, Preserves self (loop it self))
  · frame_admissible
  intro loop ih it self
  dsimp only
  repeat' first | apply ih | notice_step

set_option maxHeartbeats 700000 in
theorem parsed : ∀ loader g self r unit room,
    Preserves self (modules.acquire.Loader.parsed loader g self r unit room) := by
  intro loader g self r unit room
  unfold modules.acquire.Loader.parsed
  repeat' first | apply warnings | apply refuse | notice_step

theorem charge : ∀ loader self r n cache,
    Preserves self (modules.acquire.cache.Loader.charge loader self r n cache) := by
  intro loader self r n cache
  unfold modules.acquire.cache.Loader.charge
  repeat' first | apply refuse | notice_step

set_option maxHeartbeats 750000 in
theorem accept : ∀ loader g self r room text,
    Preserves self (modules.acquire.Loader.accept loader g self r room text) := by
  intro loader g self r room text
  unfold modules.acquire.Loader.accept
  repeat' first | apply refuse | apply charge | apply parsed | notice_step

theorem fetch : ∀ loader g self table r,
    Preserves self (modules.acquire.Loader.fetch loader g self table r) := by
  intro loader g self table r
  unfold modules.acquire.Loader.fetch
  repeat' first | apply refuse | apply accept | notice_step

theorem spelling : ∀ loader g self load c,
    Preserves self (modules.acquire.Loader.spelling loader g self load c) := by
  intro loader g self load c
  unfold modules.acquire.Loader.spelling
  repeat' notice_step

theorem hit : ∀ loader g self r unit,
    Preserves self (modules.acquire.cache.Loader.hit loader g self r unit) := by
  intro loader g self r unit
  unfold modules.acquire.cache.Loader.hit
  repeat' first | apply charge | notice_step

set_option maxHeartbeats 800000 in
theorem visit : ∀ loader g self table c load,
    Preserves self (modules.acquire.Loader.visit loader g self table c load) := by
  intro loader g self table c load
  unfold modules.acquire.Loader.visit
  repeat' first | apply spelling | apply refuse | apply fetch | apply hit | notice_step

theorem loaderStep : ∀ loader g self table task,
    Preserves self (modules.acquire.Loader.step loader g self table task) := by
  intro loader g self table task
  unfold modules.acquire.Loader.step
  repeat' first | apply visit | notice_step

set_option maxHeartbeats 600000 in
theorem loaderLoop (table) : ∀ loader g self,
    Preserves self (modules.acquire.Loader.execute_loop loader g self table) := by
  apply modules.acquire.Loader.execute_loop.fixpoint_induct table
    (motive := fun loop => ∀ loader g self, Preserves self (loop loader g self))
  · frame_admissible
  intro loop ih loader g self
  dsimp only
  repeat' first | apply ih | apply loaderStep | notice_step

set_option maxHeartbeats 600000 in
theorem execute : ∀ loader g self table,
    Preserves self (modules.acquire.Loader.execute loader g self table) := by
  intro loader g self table
  unfold modules.acquire.Loader.execute
  repeat' first | apply loaderLoop | notice_step

theorem load : ∀ g root p settings table self,
    Preserves self (modules.acquire.load g root p settings table self) := by
  intro g root p settings table self
  unfold modules.acquire.load
  repeat' first | apply unavailable | apply execute | notice_step

end RustM4.Reporting.Pass
