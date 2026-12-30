import Proofs.M4.ScopeBuilt
import Proofs.M4.UnloadedArms
import Proofs.M4.OriginRank

/-! Termination of the scope builder up to inspection. Marked
clauses may need inspection even when no module was imported.
When inspection succeeds, the original directory and ranked
lookup conclusions hold for the resulting table. -/

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

theorem TraversalSpace.before_inspection {g p base math i a cost}
    (space : TraversalSpace g cost)
    (data : Outer g p base math) (read : g.bodies.val[i.val]? = some a) :
    ∃ t, scope.build g p (some i) = inspected t g p ∧ Tables t ∧ Directory g t ∧
      Completion.ScopeOrigins g p (some i) t ∧
      ∀ s, inspected t g p = .ok s → Tables s ∧ Directory g s ∧
        Completion.ScopeOrigins g p (some i) s ∧ Queries g s := by
  obtain ⟨first,w,init,_,pending,run⟩ := start data read
  obtain ⟨t,done,events,tabs,dir⟩ :=
    run_once space init.initial data read .refl init.initial.credit init.tables init.directory pending
  have preserve (s) (same : Deferred.Preserved t s) :
      Completion.ScopeOrigins g p (some i) s :=
    ⟨base,math,first,t,data,init.initial,init.names,init.inferred,init.directory,
      ⟨a,read,events⟩,same.properties,same.captures,same.indexed,same.inferred,
      same.sites,same.order,same.regions,same.flags⟩
  refine ⟨t,by rw [run,done,bind_ok]; rfl,tabs,dir,preserve t (.refl _),?_⟩
  intro s call
  have same := inspection_keeps_sites (s := t) (p := p) (g := g) call
  have tables : Tables s := ⟨same.properties.symm ▸ tabs.properties,
    same.captures.symm ▸ tabs.binders,same.inferred.symm ▸ tabs.promotions⟩
  have source := preserve s same
  obtain ⟨size,_,rank⟩ := ordered_origins source
  exact ⟨tables,same.directory dir,source,fun _ inj mode j bound n =>
    resolved tables.binders tables.promotions tables.properties inj rank mode j
      (by rwa [size]) n⟩

end RustM4.Ownership

namespace RustM4.Configured.Unloaded

open Aeneas.Std katlang_kernel Ownership SourceImage Absent

variable {t : RustM3.Units} {d : raw.Document} {ops : Slice prelude.Operation}
  {l : Loaded} {cap : Usize} {profile : reader.Profile} {policy : budget.Policy}
  {inputs : Option modules.source.Inputs}

def Shape (g : graph.Graph) : Prop :=
  HeadLists.Separate g ∧ (Usize.max = U32.max → RowStorage.Separate g)

theorem space (read : parser.parse t cap profile = .ok d)
    (fit : CallerTables.Fits ops inputs)
    (run : katlang_kernel.acquire t d profile ops policy inputs = .ok l)
    (image : Acquired t d profile ops inputs l)
    (localOnly : Local l inputs)
    (clear : initialFailure l.program policy = none)
    (shape : Shape l.program) : ∃ cost, TraversalSpace l.program cost := by
  obtain ⟨edges,data,sound,nested,counted⟩ := physical read fit run image localOnly
  obtain ⟨_,forest⟩ := shape.1.frontier sound nested
  obtain ⟨cost,heads⟩ := forest.budget clear
  exact ⟨cost,edges,counted,stack read fit run image localOnly clear shape.2,data.terms,heads⟩

end RustM4.Configured.Unloaded
