import Relations.M4.Obligations
import Proofs.M4.SubmittedVerdict
import Proofs.M4.DomainSelection
import Proofs.M4.FormedKeys
import Proofs.M4.G6Search
import Proofs.M4.BindSeed
import Proofs.M4.RoleSequence
import Proofs.M4.Breaks
import Proofs.M4.ScopeExample
import Proofs.M4.Intrinsic
import Proofs.M4.DotRoutes
import Proofs.M4.FullLookup
import Proofs.M4.CollectProviders
import Proofs.M4.LiftIndex
import Proofs.M4.NoticeOrder
import Proofs.M4.EmptyNetwork
import Proofs.M4.Withholding
import Proofs.M4.CompleteBody
import Proofs.M4.Register
import Proofs.M4.Parents
import Proofs.M4.Settle
import Proofs.M4.ExposureSolution
import Proofs.M4.PublishMembers
import Proofs.M4.Necessary
import Proofs.M4.Emit
import Proofs.M4.Transport
import Proofs.M4.Verdict
import Proofs.M4.Frontier
import Proofs.M4.Refutation
import Proofs.M4.Coherent
import Proofs.M4.Occurrences
import Proofs.M4.Choice
import Proofs.M4.AdmissionPrefix
import Proofs.M4.HostPassage
import Proofs.M4.BudgetRoutes
import Proofs.M4.AllChildren
import Proofs.M4.Cycle
import Proofs.M4.HostWitness
import Proofs.M4.SubmittedLiteral
import Proofs.M4.HostExample
import Proofs.M4.HostSpace
import Proofs.M4.Conflict
import Proofs.M4.CoreFields
import Proofs.M4.Identity
import Proofs.M4.Record
import Proofs.M4.Acquired
import Proofs.M4.CoreUnique
import Proofs.M4.ExposureOccurrences
import Proofs.M4.Shared
import Proofs.M4.Provenance
import Proofs.M4.Handoff
import Proofs.M4.Written
import Proofs.M4.RowInputs
import Proofs.M4.RootRows
import Proofs.M4.Configured
import Proofs.M4.Request
import Proofs.M4.Builder
import Proofs.M4.Reports
import Proofs.M4.Levels

namespace RustM4

theorem intrinsic_miss : IntrinsicMiss := Lookup.permitted

theorem admission_errors : AdmissionErrors := by
  intro g v valid
  obtain ⟨e,run,holds⟩ := Admit.recorded valid
  exact ⟨e,run,holds,Admit.toError run⟩

theorem sourced : SourcedGroups := sourced_groups
theorem unique_clause_view : UniqueClauseView := fun _ _ _ _ => CoreView.view_one
theorem source_guards : SourceGuards := Loading.guarded RustM3.source_parser
theorem incoming_tokens : IncomingTokens := fun _ => Host.incoming
theorem zero_supply : ZeroSupply := Cardinality.requires
theorem host_literal : HostLiteral := Host.Input.decode

theorem literal_records : LiteralRecords := literal_record
theorem admitted_execution : AdmittedExecution :=
  fun t _ _ run result => RustM3.result_from_graph t run result

theorem stored_representations : StoredRepresentations := by
  intro g a i j x y ne one two
  obtain ⟨s,create,ok,len,available⟩ := Written.fresh
  have size : 1 + (1 + (Aeneas.Std.Usize.max - 2)) = Aeneas.Std.Usize.max := by
    have := RustM2.room
    omega
  obtain ⟨t,u,p,q,first,second,_,_,get,read,iff⟩ :=
    Written.numbers (n := Aeneas.Std.Usize.max - 2) ok (by rwa [size])
      (available _ _) (available _ _) ne one two a
  exact ⟨s,t,u,p,q,create,first,second,get,read,iff⟩

theorem selection_rule : SelectionRule := fun _ _ _ _ => Votes.reference
theorem lifting_plans : LiftingPlans := fun _ _ _ _ => Lifting.selected

theorem outer_lookup : OuterLookup :=
  fun _ _ _ _ _ mode i n h inj bound => Ownership.prelude_scope h inj mode i bound n

theorem eager_lookup : EagerLookup := fun _ _ _ _ _ _ _ h read room quiet inj =>
  Ownership.eager_lookup h read room quiet inj

theorem signature_reads : SignatureReads := by
  intro raw p root a base math outer stored bounds eager
  obtain ⟨_,env,_,run,_,_,_,_,tables,_⟩ :=
    Ownership.construct_scopes outer stored bounds eager
  refine ⟨env,run,?_⟩
  intro g f map s spell m i k e xs clock inj queries reading funds
  exact Roles.fill (Roles.answers tables inj queries) reading funds

theorem provider_order : ProviderOrder := by
  intro g p root a base math f c i b v ns sizes data read bounds eager valid lookup active body
    written paths room prior slots
  obtain ⟨_,s,_,run,_,names,trace,_,tables,_⟩ :=
    Ownership.construct_scopes data read bounds eager
  exact ⟨s,run,fun empty first init start same =>
    Lookup.providers valid tables.properties (Lookup.fromScopes names trace).indexed
      ((Lookup.published init start).keep same) lookup active body written paths room prior.aligned slots⟩

theorem grounded_selection : GroundedSelection := by
  intro d g s env sys h o read m room start valid
  obtain ⟨distinct,agree,slots,eval⟩ := valid
  exact Support.solve ⟨⟨room,distinct,fun {_ _} => slots _ _,fun {_ _ _ _ _} => eval _ _ _ _ _⟩,
    agree⟩ start

theorem link_domain : LinkDomain := by
  intro sys xs domain distinct capacity
  obtain ⟨d,call,_,right⟩ := Support.domain_of domain distinct capacity
  exact ⟨d,call,right⟩

theorem complete_guards : CompleteGuards := by
  intro g sys s base d h decode a home i prior keys
  exact Support.clear_guards (g := g) (i := i)

theorem registered_levels : RegisteredLevels := fun _ => Host.Registration.register

theorem parent_order : ParentOrder := fun _ _ _ => ParentGraph.parent_check

theorem host_preflight : HostPreflight := fun _ => Host.Storage.passage

theorem host_bounds : HostBounds := Host.Bounds.valid

theorem structural_budget : StructuralBudget := fun _ _ _ _ _ => Structural.budget

theorem structural_children : StructuralChildren := fun _ _ _ _ => Structural.child

theorem row_ownership : RowOwnership := fun _ _ _ _ _ _ => Ownership.written_rows

theorem exposure_setup : ExposureSetup := by
  intro g s height m layout rank space
  obtain ⟨f,xs,run,clock,links,size,tree,plan,init⟩ := Access.setup layout rank m space
  exact ⟨f,xs,run,clock,links,size,tree,plan,init.rows,init.codes,init.tests,init.initialized,init.unjoined⟩

open Aeneas.Std katlang_kernel in
theorem access_reports : AccessReports := by
  intro g ds prior early late cap addressed history space
  have rest : RustM2.Rest ⟨alloc.vec.Vec.deref ds,0⟩ ds.val := by simp [RustM2.Rest]
  simpa [reports.Reports.denials,core.slice.Slice.iter] using
    Access.ordered_notices rest addressed history space

theorem physical_owners : PhysicalOwners := fun _ _ _ => Access.from_graph
theorem exposure_rounds : ExposureRounds := fun _ _ _ _ => Access.Judgment.derive

end RustM4
