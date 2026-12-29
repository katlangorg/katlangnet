import Proofs.M4.IdleLoader
import Proofs.M4.EmptyAcquisition

/-! No parser root means no source requests. Reconstruct the acquired
graph from the real loader, including the names it interns eagerly.
The recovery slot is distinct from every body in the prelude. -/

namespace RustM4.SourceImage

open Aeneas.Std katlang_kernel Lowering

variable {t : Slice U16} {d : raw.Document} {ops : Slice prelude.Operation}
  {inputs : Option modules.source.Inputs} {g h v : graph.Graph} {p : prelude.Prelude}
  {profile : reader.Profile} {l : Loaded}

theorem Resources.Idle.image {n : graph.Names} {u : graph.Graph}
    (initial : Initial t d ops g h p v) (rest : Resources.Idle v l.modules n)
    (same : u = {v with names := n}) (region : l.region = baseOf 0#usize g)
    (doc : l.document = d) (root : l.root = d.root) (pre : l.prelude = p)
    (slot : graph.Graph.slot u .Inferred = .ok (l.deferred.recovery,l.program))
    (pos : l.deferred.recovery.val = u.bodies.val.length) (kept : Preserved u l.program)
    (words : l.program.names = n) : Acquired t d profile ops inputs l := by
  subst u
  have stable : Preserved v {v with names := n} :=
    ⟨Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,rest.names,rfl⟩
  refine ⟨g,h,v,{v with names := n},[],initial.first,by rw [region,initial.appended],doc,root,
    by rw [region];exact initial.linked.members,by rw [pre,initial.install],
    initial.ready.holds,by rw [pre];exact initial.catalogue,?_,?_,?_,?_,?_,?_,slot,pos,kept,?_,?_⟩
  · rw [rest.splices]
    exact .words .base rest.names
  · simp [rest.sources,rest.requests]
  · simp [rest.sources]
  · refine ⟨fun _ => 0,?_,?_⟩
    · simp [rest.splices]
    · simp [Recorded,rest.sources]
  · simp [Recorded,rest.sources]
  · simp [Recorded,rest.sources]
  · rw [pre]
    exact (initial.catalogue.later stable).later kept
  · rw [words]
    exact rest.valid.identifies

theorem Initial.no_root (stage : Initial t d ops g h p v) (nil : d.root = none)
    (room : v.names.words.val.length + Resources.count (CallerTables.resources inputs) ≤ Usize.max)
    (mode : reader.Profile) (policy : budget.Policy) :
    ∃ l, acquire t d mode ops policy inputs = .ok l ∧
      Acquired t d mode ops inputs l ∧ l.root = none ∧
      l.modules.missing = false ∧ l.modules.cancelled = false ∧
      l.modules.requests.val = [] ∧ l.modules.deferred.val = [] ∧
      Reserved l.program := by
  obtain ⟨prior,before,_⟩ := HostRules.Cost.measure h
  obtain ⟨size,after,_⟩ := HostRules.Cost.measure v
  obtain ⟨base,around⟩ : ∃ b, budget.Size.without size prior = .ok b := by
    simp only [budget.Size.without,lift,bind_ok]
    exact ⟨_,rfl⟩
  obtain ⟨notices,created⟩ : ∃ n, reports.Reports.new d.diagnostics = .ok n := by
    simp only [reports.Reports.new,lift,scope.Index.new,catalog.Catalog.new,bind_ok]
    exact ⟨_,rfl⟩
  obtain ⟨prop,found⟩ := Configured.directive stage.catalogue
  let cfg : modules.acquire.Settings :=
    ⟨Slice.len t,prop.name,d.diagnostics.errors != 0#usize,d.diagnostics.capacity,mode⟩
  obtain ⟨s,n,load,cold⟩ := Resources.idle stage.catalogue cfg inputs notices
    stage.ready.room.indexed room
  let a := {v with names := n}
  have space : a.bodies.val.length < Usize.max := by
    change v.bodies.val.length < _
    have := stage.ready.room.space.bodies
    omega
  obtain ⟨i,u,push,pos,kept⟩ := Configured.recovery space
  have names : u.names = n := by
    obtain ⟨_,run,_⟩ := Lowering.slot a .Inferred space
    cases Result.ok_injective (run.symm.trans push)
    rfl
  obtain ⟨defer,make,addr⟩ := Configured.deferred_address cfg policy i p base
  dsimp only [cfg] at load make
  dsimp only [a] at push
  simp only [acquire,stage.first,stage.appended,stage.root,nil,before,stage.install,
    after,around,created,found,diagnostics.Notices.blocked,load,push,make,bind_ok,uncurry_apply_pair]
  refine ⟨_,rfl,?_,rfl,cold.missing,cold.cancelled,cold.requests,cold.pending,?_⟩
  · exact Resources.Idle.image (u := a) stage cold rfl rfl rfl nil.symm rfl
      (by change graph.Graph.slot a _ = .ok (defer.recovery,u);rw [addr];exact push)
      (by change defer.recovery.val = _;rw [addr];exact pos) kept names
  · exact kept.reserved (stage.reserved.kept ⟨Keeps.refl _,Keeps.refl _⟩)

theorem rootless (paid : Budget 0#usize g t d) (first : graph.Graph.empty = .ok g)
    (nil : d.root = none) (room : Resources.Room d ops inputs) (mode : reader.Profile)
    (policy : budget.Policy) :
    ∃ l, acquire t d mode ops policy inputs = .ok l ∧
      Acquired t d mode ops inputs l ∧ l.root = none ∧
      l.modules.missing = false ∧ l.modules.cancelled = false ∧
      l.modules.requests.val = [] ∧ l.modules.deferred.val = [] ∧
      Reserved l.program := by
  obtain ⟨_,_,_,stage,extra⟩ :=
    initial_more (left := Resources.count (CallerTables.resources inputs))
      (ops := ops) first paid room
  exact stage.no_root nil (extra.room.space.restrict (Nat.le_succ _)).words mode policy

end RustM4.SourceImage
