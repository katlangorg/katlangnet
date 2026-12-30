import Proofs.Witnesses
import Proofs.Examples
import Proofs.EarlyExit
import Proofs.Bytes
import Proofs.ExecutionCases
import Proofs.MetaDuplicate
import Proofs.ProductionWitness
import Proofs.ClauseWitness
import Proofs.ProjectionWitness
import Proofs.FromSource
import Proofs.TraceReports
import Proofs.RunCoverage
import Proofs.Host
import Proofs.LiteralOrigin
import Proofs.M4.Entry
import Proofs.M4.FixedMiss
import Proofs.M4.FixedGain
import Proofs.M4.GainAnswer
import Proofs.M4.GraceReason
import Proofs.M4.FirstNotices
import Proofs.M4.GuardProjection
import Proofs.M4.ParserRoom
import Proofs.M4.DeliveredLimit
import Proofs.M4.ConfiguredProgress
import Proofs.M4.HolderPublication
import Proofs.M4.IdentityPlacement
import Proofs.M4.AccessSource
import Proofs.M4.FragmentDelivery
import Proofs.M4.AdmissionCoverage
import Proofs.M4.DottedSubmission
import Proofs.M4.ParserTrace
import Proofs.M4.NoticeSource
import Proofs.M4.NoticeRows
import Proofs.M4.NoticeWitness
import Proofs.M4.NativeCoordinates
import Proofs.M4.NativePreserved
import Proofs.M4.NativeSlot
import Proofs.M4.NativeInstall
import Proofs.M4.InitialCharge
import Proofs.M4.NativeInstalled
import Proofs.M4.NativeMath
import Proofs.M4.AggregateProgress
import Proofs.M4.StandaloneImage
import Proofs.M4.Tokenless
import Proofs.M4.InactiveAnalysis
import Proofs.M4.ParserRecords
import Proofs.M4.AssignmentTargets
import Proofs.M4.ShellBudget
import Proofs.M4.FamilyBudget
import Proofs.M4.BlockGroups
import Proofs.M4.BlockMembers
import Proofs.M4.BlockCount
import Proofs.M4.BlockCalls
import Proofs.M4.BlockBudget
import Proofs.M4.JournalTrace
import Proofs.M4.UseFree
import Proofs.M4.UseCopy
import Proofs.M4.UseLink
import Proofs.M4.UseGroup
import Proofs.M4.UseScope
import Proofs.M4.UseBudget
import Proofs.M4.MeterConsumers
import Proofs.M4.AbsentFinal
import Proofs.M4.ExtentComplete
import Proofs.M4.AbsentCoverage
import Proofs.M4.SourceWalk
import Proofs.M4.OperandReached
import Proofs.M4.AbsentPreflight
import Proofs.M4.WiringConnected
import Proofs.M4.WiringWalk
import Proofs.M4.AbsentEmpty
import Proofs.M4.AbsentRoom
import Proofs.M4.AbsentStatic
import Proofs.M4.ActiveProgress
import Proofs.M4.StructuralSource
import Proofs.M4.RootlessProgress
import Proofs.M4.RootlessResolve
import Proofs.M4.IdleValidation
import Proofs.M4.RootProgress
import Proofs.M4.RootlessRun
import Proofs.M4.RunPlan
import Proofs.M4.ProductionEntry
import Proofs.M4.RootedLookup
import Proofs.M4.RootedSignatures
import Proofs.M4.SettledTables
import Proofs.M4.AccessByLookup
import Proofs.M4.ActiveIndexes
import Proofs.M4.ActiveKeys
import Proofs.M4.PostedLookup
import Proofs.M4.LookupStart
import Proofs.M4.EntryProof
import Proofs.M4.ScopeLimits
import Proofs.M4.GainExample
import Proofs.M4.Origins
import Proofs.M4.ClosedRows
import Proofs.M4.FixedLists
import Proofs.M4.SpliceSite
import Proofs.M4.ActualRows
import Proofs.M4.CallerTables
import Proofs.M4.ClauseRequest
import Proofs.M4.DotExposure
import Proofs.M4.ReachedRows
import Proofs.M4.PublicationDecision
import Proofs.M4.DataSubmission
import Proofs.M4.SubmittedMeter
import Proofs.M4.UnusedConflict
import Proofs.M4.EarlierHead
import Proofs.M4.AliasChecked
import Proofs.M4.RegionPair
import Proofs.M4.SharedBill
import Proofs.M4.MovedRow
import Proofs.M4.SourceGate
import Proofs.M4.SourceWorksheet
import Proofs.M4.PendingOffer
import Proofs.M4.SourceCutoff
import Proofs.M4.Threshold
import Proofs.M4.ClauseWrapper
import Proofs.M4.ContextPair
import Lean

/-! Inspect transitive dependencies of each public claim, including the loop. -/

#print axioms RustBinder.total
#print axioms RustBinder.none_fixed
#print axioms RustBinder.some_collects
#print axioms RustBinder.validate
#print axioms RustBinder.every_slice
#print axioms RustBinder.signature_bridge
#print axioms RustBinder.parameter_level
#print axioms RustBinder.fixed_gate
#print axioms RustBinder.collecting_gate
#print axioms RustBinder.accepts_eq
#print axioms RustBinder.level_count
#print axioms RustBinder.signature_gate
#print axioms RustBinder.signature_count
#print axioms RustBinder.parameter_count
#print axioms RustBinder.allocate_eq
#print axioms RustBinder.plan_checked
#print axioms RustBinder.plan_total
#print axioms RustBinder.plan_valid
#print axioms RustBinder.gate_eq
#print axioms RustBinder.production_gate
#print axioms RustBinder.rejected
#print axioms RustBinder.outside
#print axioms RustBinder.source_at
#print axioms RustBinder.source_agrees
#print axioms RustBinder.level_sources
#print axioms RustBinder.accepted_plan
#print axioms RustBinder.allocation
#print axioms RustBinder.gate_and_sources
#print axioms RustBinder.bind_level
#print axioms RustBinder.structural_heads
#print axioms RustBinder.collecting_minimum_arity
#print axioms RustBinder.zero_rejections
#print axioms RustBinder.invalid_layout
#print axioms RustBinder.lone_collector

/-! The historical outside-domain dichotomy is false once syntax is mandatory before the execution limit. Its counterexample and the positive M2 guarantee are both kernel-checked at this root. -/

example : RustM3.Total RustM3.Grammar.language := RustM3.source_parser
example : RustM3.Complete RustM3.Grammar.language := RustM3.source_complete
example : RustM3.Acceptance RustM3.Grammar.language := RustM3.source_acceptance
example : RustM3.Rejection RustM3.Grammar.language := RustM3.source_rejection
example : RustM3.Location.ReportPositions := RustM3.Provenance.report_positions
example : RustM3.RunCoverage := RustM3.run_coverage
example : RustM3.Host.HostReports := RustM3.Host.reports
example : RustM3.Origin.LiteralSources := RustM3.Origin.origins
example : RustM2.SupplyBinding := RustM2.supply_binding
example : RustM2.InvalidLayout := RustM2.invalid_layout
example : RustM2.Coordinates := RustM2.coordinates
example : RustM2.SourceObservation := RustM2.source_observation
example : RustM3.Fragment.Preservation := RustM3.Fragment.preservation
example : RustM3.Projection.Exact := RustM3.Projection.exact_view
example : RustM3.Projection.Classified := RustM3.Projection.classification
example : ¬ RustM2.ExactDomain := RustM3.Fragment.retired_dichotomy

example : RustM3.Projection.Comparison := RustM3.Projection.projected_classification
example : RustM4.AdmissionErrors := RustM4.admission_errors
example : RustM4.SourcedGroups := RustM4.sourced
example : RustM4.UniqueClauseView := RustM4.unique_clause_view
example : RustM4.SourceGuards := RustM4.source_guards
example : RustM4.IncomingTokens := RustM4.incoming_tokens
example : RustM4.ZeroSupply := RustM4.zero_supply
example : RustM4.StoredRepresentations := RustM4.stored_representations
example : RustM4.SelectionRule := RustM4.selection_rule
example : RustM4.LiftingPlans := RustM4.lifting_plans
example : RustM4.PhysicalOwners := RustM4.physical_owners
example : RustM4.ExposureRounds := RustM4.exposure_rounds
example : RustM4.AccessReports := RustM4.access_reports
example : RustM4.ExposureSetup := RustM4.exposure_setup
example : RustM4.OuterLookup := RustM4.outer_lookup
example : RustM4.RowOwnership := RustM4.row_ownership
example : RustM4.EagerLookup := RustM4.eager_lookup
example : RustM4.ProviderOrder := RustM4.provider_order
example : RustM4.SignatureReads := RustM4.signature_reads
example : RustM4.GroundedSelection := RustM4.grounded_selection
example : RustM4.LinkDomain := RustM4.link_domain
example : RustM4.CompleteGuards := RustM4.complete_guards
example : RustM4.StructuralChildren := RustM4.structural_children
example : RustM4.StructuralBudget := RustM4.structural_budget
example : RustM4.RegisteredLevels := RustM4.registered_levels
example : RustM4.ParentOrder := RustM4.parent_order
example : RustM4.HostBounds := RustM4.host_bounds
example : RustM4.HostPreflight := RustM4.host_preflight
example : RustM4.HostTree.StructuralAgreement := RustM4.HostTree.structural_agreement
example : RustM4.HostVerdict := RustM4.host_verdict
example : RustM4.SubmissionVerdict := RustM4.submission_verdict
example : RustM4.IntrinsicMiss := RustM4.intrinsic_miss
example : RustM4.HostLiteral := RustM4.host_literal
example : RustM4.LiteralRecords := RustM4.literal_records
example : RustM4.AdmittedExecution := RustM4.admitted_execution

#print axioms RustM4.stored_representations
#print axioms RustM4.Written.public_blocks
#print axioms RustM4.Written.fromStored
#print axioms RustM4.Written.agrees
#print axioms RustM4.Duplicate.within
#print axioms RustM4.Host.before_identification
#print axioms RustM4.Structural.loop
#print axioms RustM4.Structural.literal
#print axioms RustM4.Structural.limit
#print axioms RustM4.Structural.height
#print axioms RustM4.Structural.reused
#print axioms RustM4.Structural.discovered
#print axioms RustM4.selection_rule
#print axioms RustM4.lifting_plans
#print axioms RustM4.Lifting.selected_plans
#print axioms RustM4.Lifting.refused
#print axioms RustM4.Lifting.trace
#print axioms RustM4.Lifting.plan
#print axioms RustM4.Votes.record
#print axioms RustM4.Votes.solved
#print axioms RustM4.Votes.cutoff
#print axioms RustM4.Resources.move
#print axioms RustM4.Applied.join
#print axioms RustM4.Applied.all
#print axioms RustM4.Applied.input_clean
#print axioms RustM4.Equations.formed
#print axioms RustM4.Equations.emit
#print axioms RustM4.Equations.collect
#print axioms RustM4.Equations.references
#print axioms RustM4.Support.one
#print axioms RustM4.Support.initial
#print axioms RustM4.Support.reduced
#print axioms RustM4.Support.split_at
#print axioms RustM4.Support.prune
#print axioms RustM4.Support.frontier
#print axioms RustM4.Rounds.batch
#print axioms RustM4.Rounds.stopped
#print axioms RustM4.Rounds.install
#print axioms RustM4.Rounds.snapshot
#print axioms RustM4.Rounds.gate_test
#print axioms RustM4.Rounds.settle
#print axioms RustM4.Rounds.Law.linked
#print axioms RustM4.Rounds.Law.reference
#print axioms RustM4.Rounds.progress
#print axioms RustM4.Rounds.termination
#print axioms RustM4.Rounds.Law.simultaneous
#print axioms RustM4.Rounds.Law.terminates
#print axioms RustM4.Rounds.Law.cause
#print axioms RustM4.Transport.publish
#print axioms RustM4.Transport.transports
#print axioms RustM4.Transport.carries
#print axioms RustM4.Spread.call
#print axioms RustM4.Spread.spread
#print axioms RustM4.Spread.occurrence
#print axioms RustM4.Spread.insert
#print axioms RustM4.Forwarding.generated
#print axioms RustM4.Forwarding.emit
#print axioms RustM4.Lifting.selected_use
#print axioms RustM4.Applied.performed_use
#print axioms RustM4.Forwarding.register
#print axioms RustM4.Forwarding.installed_source
#print axioms RustM4.Access.depth
#print axioms RustM4.Access.accepts
#print axioms RustM4.Access.from_graph
#print axioms RustM4.Access.solve
#print axioms RustM4.Access.dispatch
#print axioms RustM4.Access.include_one
#print axioms RustM4.Access.Frontier.fixed
#print axioms RustM4.Access.sort
#print axioms RustM4.Access.before
#print axioms RustM4.Access.merge
#print axioms RustM4.Access.solve_members
#print axioms RustM4.Access.classified
#print axioms RustM4.Access.root_inputs
#print axioms RustM4.Access.needed
#print axioms RustM4.Access.mapped
#print axioms RustM4.Access.refusal
#print axioms RustM4.Access.Mapped.checked
#print axioms RustM4.Access.Judgment.derive
#print axioms RustM4.Access.Judgment.both
#print axioms RustM4.Access.Judgment.Witness.attained
#print axioms RustM4.exposure_rounds
#print axioms RustM4.physical_owners
#print axioms RustM4.Access.Judgment.Witness.served
#print axioms RustM4.Access.Judgment.Witness.unserved
#print axioms RustM4.access_reports
#print axioms RustM4.Access.visible
#print axioms RustM4.Access.derived
#print axioms RustM4.Access.disclosed
#print axioms RustM4.Access.ordered_notices
#print axioms RustM4.Access.permits
#print axioms RustM4.Access.checked_notices
#print axioms RustM4.Access.flag_loop
#print axioms RustM4.Access.requirements
#print axioms RustM4.exposure_setup
#print axioms RustM4.Access.Unused.initialize
#print axioms RustM4.Access.originate
#print axioms RustM4.Access.parameter
#print axioms RustM4.Access.captured
#print axioms RustM4.Access.parameter_path
#print axioms RustM4.Access.Collecting.initial
#print axioms RustM4.Access.allocate_key
#print axioms RustM4.outer_lookup
#print axioms RustM4.row_ownership
#print axioms RustM4.Ownership.start
#print axioms RustM4.Ownership.register
#print axioms RustM4.Ownership.register_signature
#print axioms RustM4.Ownership.property_list
#print axioms RustM4.Ownership.unique_names
#print axioms RustM4.Ownership.no_input
#print axioms RustM4.eager_lookup
#print axioms RustM4.Ownership.queue_branches
#print axioms RustM4.Ownership.queue_children
#print axioms RustM4.Ownership.child_order
#print axioms RustM4.Ownership.child_step
#print axioms RustM4.Ownership.visit
#print axioms RustM4.Ownership.revisited
#print axioms RustM4.Ownership.enroll_level
#print axioms RustM4.Ownership.one_event
#print axioms RustM4.Ownership.consumes
#print axioms RustM4.Ownership.traverse
#print axioms RustM4.Ownership.construct_scopes
#print axioms RustM4.Ownership.construct_before_inspection
#print axioms RustM4.Ownership.Deferred.reserve
#print axioms RustM4.Ownership.Deferred.module_bit
#print axioms RustM4.Ownership.inspection_keeps_sites
#print axioms RustM4.Ownership.returned_origins
#print axioms RustM4.Ownership.empty_origins
#print axioms RustM4.Ownership.eager_lookup
#print axioms RustM4.Ownership.Leaf.bounded
#print axioms RustM4.Ownership.Sample.constructed
#print axioms RustM4.Ownership.update
#print axioms RustM4.Ownership.completed
#print axioms RustM4.Ownership.ready_heads
#print axioms RustM4.Lookup.fromScopes
#print axioms RustM4.Lookup.search
#print axioms RustM4.Lookup.dot
#print axioms RustM4.Lookup.opened
#print axioms RustM4.Lookup.gain
#print axioms RustM4.Lookup.resolve
#print axioms RustM4.Lookup.full_lookup
#print axioms RustM4.provider_order
#print axioms RustM4.Lookup.unwind
#print axioms RustM4.Lookup.head_step
#print axioms RustM4.Lookup.member_step
#print axioms RustM4.Lookup.navigate
#print axioms RustM4.Lookup.target
#print axioms RustM4.Lookup.add_key
#print axioms RustM4.Lookup.gather
#print axioms RustM4.Lookup.frozen
#print axioms RustM4.Lookup.providers
#print axioms RustM4.signature_reads
#print axioms RustM4.Roles.row_role
#print axioms RustM4.Roles.decide_guard
#print axioms RustM4.Roles.missing
#print axioms RustM4.Roles.mark
#print axioms RustM4.Roles.visit
#print axioms RustM4.Roles.walk
#print axioms RustM4.Roles.fill
#print axioms RustM4.Roles.closed_reader
#print axioms RustM4.Roles.close_run
#print axioms RustM4.Roles.answers
#print axioms RustM4.Support.scan
#print axioms RustM4.Support.assign
#print axioms RustM4.Support.certified
#print axioms RustM4.Support.grounded_reference
#print axioms RustM4.Support.enumerate_loop
#print axioms RustM4.Support.solve
#print axioms RustM4.grounded_selection
#print axioms RustM4.Support.domain_of
#print axioms RustM4.Support.key_order
#print axioms RustM4.Support.wait_for_guards
#print axioms RustM4.Support.has_internal
#print axioms RustM4.Support.informed
#print axioms RustM4.Support.classify_loop
#print axioms RustM4.Support.select_domain
#print axioms RustM4.link_domain
#print axioms RustM4.complete_guards
#print axioms RustM4.Structural.child
#print axioms RustM4.Structural.member_edges
#print axioms RustM4.Structural.clause_edges
#print axioms RustM4.structural_children
#print axioms RustM4.structural_budget
#print axioms RustM4.Structural.check_iff
#print axioms RustM4.Structural.source
#print axioms RustM4.Structural.host_refusal
#print axioms RustM4.Structural.FirstRefusal.unique
#print axioms RustM4.registered_levels
#print axioms RustM4.parent_order
#print axioms RustM4.ParentGraph.incoming_prefix
#print axioms RustM4.ParentGraph.public_prefix
#print axioms RustM4.ParentGraph.Tour.exact
#print axioms RustM4.ParentGraph.Tour.unique
#print axioms RustM4.Host.Registration.access
#print axioms RustM4.host_bounds
#print axioms RustM4.Host.packed_submission
#print axioms RustM4.host_preflight
#print axioms RustM4.host_verdict
#print axioms RustM4.submission_verdict
#print axioms RustM4.Host.progress
#print axioms RustM4.HostRules.measured_stage
#print axioms RustM4.Host.Input.Record.key_space
#print axioms RustM4.Host.BooleanPair.refused
#print axioms RustM4.Host.BooleanPair.unused_conflict
#print axioms RustM4.Roles.Example.across_operations
#print axioms RustM4.HostRules.ContextPair.contexts
#print axioms RustM4.HostRules.ContextPair.accepts
#print axioms RustM4.HostRules.ContextPair.refuses
#print axioms RustM4.Host.Input.boolean_input
#print axioms RustM4.Host.Example.shared
#print axioms RustM4.HostTree.image_grows
#print axioms RustM4.HostTree.program_one
#print axioms RustM4.HostTree.validated_follows
#print axioms RustM4.HostTree.structural_agreement
#print axioms RustM4.HostTree.declared_follows
#print axioms RustM4.HostTree.repeats_follow
#print axioms RustM4.HostTree.submitted_tokens
#print axioms RustM4.HostRules.stage
#print axioms RustM4.HostRules.validated_same
#print axioms RustM4.HostRules.plain_space
#print axioms RustM4.HostRules.Counted.exists_size
#print axioms RustM4.HostRules.Counted.travel
#print axioms RustM4.Admit.Walk.survey
#print axioms RustM4.HostRules.first
#print axioms RustM4.HostRules.Regions.alias_names
#print axioms RustM4.HostRules.lexical_terminal
#print axioms RustM4.HostRules.Regions.external_heads
#print axioms RustM4.HostRules.Regions.screen_flags
#print axioms RustM4.HostRules.Regions.Cut.only
#print axioms RustM4.HostRules.first_from_graph
#print axioms RustM4.HostRules.Lookup.hit_iff
#print axioms RustM4.HostRules.Lookup.diamond
#print axioms RustM4.HostRules.Calm.diamond
#print axioms RustM4.HostRules.Lookup.separate
#print axioms RustM4.HostRules.ContextPair.separate_owners
#print axioms RustM4.HostRules.AfterStructure.source
#print axioms RustM4.HostRules.AfterStructure.admitted
#print axioms RustM4.HostRules.Exhausted.limits
#print axioms RustM4.HostRules.Judges.no_limit
#print axioms RustM4.HostRules.Plain.initial
#print axioms RustM4.HostRules.plain_charges
#print axioms RustM4.HostRules.plain_iff
#print axioms RustM4.Host.Example.shared_bill
#print axioms RustM4.Host.Example.payment_order
#print axioms RustM4.Host.checked_levels
#print axioms RustM4.Host.Storage.stored
#print axioms RustM4.Host.Storage.from_builder
#print axioms RustM4.intrinsic_miss
#print axioms RustM4.Lookup.canonical_miss
#print axioms RustM4.Lookup.failed_path
#print axioms RustM4.Lookup.exposure_step
#print axioms RustM4.Lookup.pending_step
#print axioms RustM4.Lookup.permitted
#print axioms RustM4.Lookup.use_name
#print axioms RustM4.Roles.callback
#print axioms RustM4.Host.public_provenance
#print axioms RustM4.Host.submit_iff
#print axioms RustM4.Admit.together
#print axioms RustM4.Host.verify_consistent
#print axioms RustM4.admission_errors
#print axioms RustM4.sourced
#print axioms RustM4.unique_clause_view
#print axioms RustM4.source_guards
#print axioms RustM4.incoming_tokens
#print axioms RustM4.zero_supply
#print axioms RustM4.host_literal
#print axioms RustM4.literal_records
#print axioms RustM4.admitted_execution
#print axioms RustM4.Host.public_mapping
#print axioms RustM4.Ownership.resolved
#print axioms RustM4.Rows.Decodes.changed
#print axioms RustM4.Rows.RowTable.distinct
#print axioms RustM4.CoreView.view_one
#print axioms RustM4.CoreView.Wrapper.detached
#print axioms RustM4.CoreView.Wrapper.parenthesized
#print axioms RustM4.CoreView.Wrapper.reused
#print axioms RustM4.Access.Judgment.Witness.sibling_positions
#print axioms RustM4.Access.Judgment.Witness.branch_positions
#print axioms RustM4.Rows.computed
#print axioms RustM4.Access.Root.row_positions
#print axioms RustM4.Access.network_rows
#print axioms RustM4.Access.reached_rows
#print axioms RustM4.Patterns.read_next
#print axioms RustM4.Rows.signature_read
#print axioms RustM4.Rows.minimum_row
#print axioms RustM4.Rows.saved
#print axioms RustM4.CallerTables.room
#print axioms RustM4.CallerTables.impossible
#print axioms RustM4.Clauses.requests
#print axioms RustM4.Clauses.plain
#print axioms RustM4.Clauses.refused_host
#print axioms RustM4.Clauses.paired
#print axioms RustM4.Clauses.invalid
#print axioms RustM4.Clauses.unchanged
#print axioms RustM4.Route.resolution_frame
#print axioms RustM4.Rows.gate
#print axioms RustM4.Rows.Example.original
#print axioms RustM4.Rows.Example.wrong_rows
#print axioms RustM4.Rows.Example.moved_gate
#print axioms RustM4.Ownership.root_enlisted
#print axioms RustM4.Access.Root.traverse
#print axioms RustM4.Host.AliasPair.constructed
#print axioms RustM4.Host.AliasPair.contexts
#print axioms RustM4.Host.AliasPair.submitted_verdict
#print axioms RustM4.Access.Root.tour
#print axioms RustM4.Access.Root.collected
#print axioms RustM4.Access.published_gate
#print axioms RustM4.Ownership.root_build
#print axioms RustM4.Access.root_entry
#print axioms RustM4.Access.gate_from_passes
#print axioms RustM4.Lowering.PreludeSlots.addresses
#print axioms RustM4.Patterns.Column.fits
#print axioms RustM4.Rows.fits
#print axioms RustM4.Rows.saved_head
#print axioms RustM4.Access.source_entry
#print axioms RustM4.Access.source_gate
#print axioms RustM4.Rows.saved_gate
#print axioms RustM4.Access.source_before
#print axioms RustM4.Access.run_before
#print axioms RustM4.Access.source_ready
#print axioms RustM4.Access.capture_index
#print axioms RustM4.Access.run_large
#print axioms RustM4.Access.run_required
#print axioms RustM4.Access.native_head
#print axioms RustM4.Access.run_cutoff
#print axioms RustM4.Access.beyond
#print axioms RustM4.Sheet.Word.equal
#print axioms RustM4.Sheet.published
#print axioms RustM4.Sheet.binding
#print axioms RustM4.Sheet.run_fragment
#print axioms RustM4.Sheet.run_diagnosed
#print axioms RustM4.Sheet.Frame.present
#print axioms RustM4.Sheet.source_worksheet
#print axioms RustM4.Access.source_rows
#print axioms RustM4.Access.published_rows
#print axioms RustM4.Access.admission_gate
#print axioms RustM4.Rows.supply
#print axioms RustM4.Rows.Decodes.demand
#print axioms RustM4.Access.GateReport.observation
#print axioms RustM4.Lowering.SlotCount.appended
#print axioms RustM4.HostRules.paid_iff
#print axioms RustM4.HostRules.covered
#print axioms RustM4.Host.Input.data_submission
#print axioms RustM4.HostRules.DataRoot.distinct
#print axioms RustM4.HostAnswer.data
#print axioms RustM4.Host.Input.reachable_submission
#print axioms RustM4.Access.layout_created
#print axioms RustM4.Access.Forest.ranked
#print axioms RustM4.Rows.previous
#print axioms RustM4.Route.refused_root
#print axioms RustM4.SourceAdmission.check_root
#print axioms RustM4.SourceAdmission.published
#print axioms RustM4.Loading.unselected
#print axioms RustM4.Loading.enabled_queue
#print axioms RustM4.Loading.acquired_queue
#print axioms RustM4.Loading.deferred_sites
#print axioms RustM4.Loading.Families.only
#print axioms RustM4.Loading.eager_output
#print axioms RustM4.FixedMiss.question
#print axioms RustM4.FixedMiss.own_input
#print axioms RustM4.FixedMiss.own_calculation
#print axioms RustM4.FixedMiss.calculation_receiver
#print axioms RustM4.FixedMiss.other_head
#print axioms RustM4.FixedMiss.Opens.run
#print axioms RustM4.FixedMiss.candidates
#print axioms RustM4.FixedMiss.lookup
#print axioms RustM4.FixedMiss.fixed_lists
#print axioms RustM4.FixedMiss.Receiver.miss
#print axioms RustM4.FixedMiss.Receiver.retains
#print axioms RustM4.FixedMiss.can_promote
#print axioms RustM4.FixedMiss.Candidates.raw
#print axioms RustM4.FixedMiss.Asked.raw
#print axioms RustM4.FixedMiss.keeps_member
#print axioms RustM4.FixedMiss.Candidates.run
#print axioms RustM4.FixedMiss.immediate
#print axioms RustM4.FixedMiss.residual
#print axioms RustM4.FixedMiss.all_roots
#print axioms RustM4.FixedMiss.ambiguity
#print axioms RustM4.Propagation.closure
#print axioms RustM4.Propagation.settle
#print axioms RustM4.Propagation.ambiguity
#print axioms RustM4.Propagation.Example.both
#print axioms RustM4.GraceReason.opened
#print axioms RustM4.GraceReason.enclosing
#print axioms RustM4.GraceReason.fixed
#print axioms RustM4.GraceReason.supply
#print axioms RustM4.GraceReason.decision
#print axioms RustM4.ParserRoom.empty
#print axioms RustM4.ParserRoom.oversized
#print axioms RustM4.ParserRoom.reduction
#print axioms RustM4.Support.Project.restore
#print axioms RustM4.Support.Project.shrink
#print axioms RustM4.Support.Project.include_witness
#print axioms RustM4.Support.Project.project
#print axioms RustM4.Support.Project.verdict
#print axioms RustM4.Support.Project.groundedness
#print axioms RustM4.FirstUse.bare
#print axioms RustM4.FirstUse.pending
#print axioms RustM4.FirstUse.certain
#print axioms RustM4.FirstUse.unique
#print axioms RustM4.FirstUse.loop
#print axioms RustM4.FirstUse.closed_order
#print axioms RustM4.FirstUse.history
#print axioms RustM4.FirstUse.count
#print axioms RustM4.FirstUse.recorded
#print axioms RustM4.FirstUse.reported
#print axioms RustM4.Items.constant_limit
#print axioms RustM4.Items.parameter_limit
#print axioms RustM4.Items.expression_limit
#print axioms RustM4.Items.slot_limit
#print axioms RustM4.Items.parameters_limit
#print axioms RustM4.Items.supply_limit
#print axioms RustM4.Items.published_limit
#print axioms RustM4.Route.resolution_clause
#print axioms RustM4.Route.checks_context
#print axioms RustM4.Route.limits_context
#print axioms RustM4.DeliveryProof.execution
#print axioms RustM4.DeliveryProof.no_invariant
#print axioms RustM4.DeliveryProof.coverage
#print axioms RustM4.Clauses.started
#print axioms RustM4.Clauses.copied
#print axioms RustM4.Clauses.loaded
#print axioms RustM4.Clauses.compiled
#print axioms RustM4.Clauses.joined
#print axioms RustM4.Clauses.Origin.stopped
#print axioms RustM4.Clauses.judged
#print axioms RustM4.Clauses.withdrawn
#print axioms RustM4.Clauses.pending
#print axioms RustM4.Clauses.selected
#print axioms RustM4.Clauses.unrequested
#print axioms RustM4.Clauses.required
#print axioms RustM4.Clauses.sufficient
#print axioms RustM4.Clauses.Cache.edited
#print axioms RustM4.Clauses.Cache.refused
#print axioms RustM4.Clauses.Cache.charged
#print axioms RustM4.Clauses.Cache.imported
#print axioms RustM4.Clauses.Cache.spliced
#print axioms RustM4.Clauses.Cache.hit
#print axioms RustM4.Clauses.Cache.finished
#print axioms RustM4.Clauses.Cache.discovered
#print axioms RustM4.Clauses.Cache.parsed
#print axioms RustM4.Clauses.Cache.accepted
#print axioms RustM4.Clauses.Cache.fetched
#print axioms RustM4.Clauses.visited
#print axioms RustM4.Clauses.executed
#print axioms RustM4.Clauses.initial
#print axioms RustM4.Clauses.fresh
#print axioms RustM4.Clauses.selection
#print axioms RustM4.Clauses.over
#print axioms RustM4.Configured.standard
#print axioms RustM4.Configured.native
#print axioms RustM4.Configured.provisional
#print axioms RustM4.Configured.progress
#print axioms RustM4.Access.Lineage.length
#print axioms RustM4.Access.Lineage.order
#print axioms RustM4.Access.lineage
#print axioms RustM4.Access.construction
#print axioms RustM4.Access.records
#print axioms RustM4.Lowering.initial_keep
#print axioms RustM4.Applied.initial_selection
#print axioms RustM4.Lowering.tables_keep
#print axioms RustM4.Access.Placement.origins
#print axioms RustM4.Access.Placement.hoisting
#print axioms RustM4.Access.Placement.located
#print axioms RustM4.Access.Placement.transfer
#print axioms RustM4.Access.Placement.published
#print axioms RustM4.Access.Placement.initial
#print axioms RustM4.Access.Placement.event
#print axioms RustM4.Access.Placement.path
#print axioms RustM4.Access.Placement.written
#print axioms RustM4.Access.Placement.scheduled
#print axioms RustM4.Access.Placement.continued
#print axioms RustM4.Access.Placement.identified
#print axioms RustM4.SourceImage.Acquired.position
#print axioms RustM4.SourceImage.Acquired.traversable
#print axioms RustM4.SourceImage.owner_answers
#print axioms RustM4.Lowering.append_keep
#print axioms RustM4.Ownership.Deferred.Preserved.rank
#print axioms RustM4.Ownership.built_table
#print axioms RustM4.Ownership.queries
#print axioms RustM4.Ownership.source_queries
#print axioms RustM4.Access.Forest.of_decreasing
#print axioms RustM4.Access.Placement.forest
#print axioms RustM4.Access.Placement.lexical
#print axioms RustM4.Access.Placement.Fixed.refl
#print axioms RustM4.Access.Placement.Fixed.trans
#print axioms RustM4.Access.Placement.Fixed.length
#print axioms RustM4.Access.Placement.Fixed.edit
#print axioms RustM4.SourceImage.Reserved.empty
#print axioms RustM4.SourceImage.Reserved.kept
#print axioms RustM4.SourceImage.Preserved.reserved
#print axioms RustM4.SourceImage.History.reserved
#print axioms RustM4.SourceImage.Acquired.reserved
#print axioms RustM4.SourceImage.Catalogue.outer
#print axioms RustM4.SourceImage.Acquired.outer
#print axioms RustM4.Applied.Resolution.settled
#print axioms RustM4.Applied.starting
#print axioms RustM4.Ownership.completed_levels
#print axioms RustM4.Ownership.completed_sites
#print axioms RustM4.Ownership.Settlement.Trace.names
#print axioms RustM4.Ownership.Settlement.Trace.more_names
#print axioms RustM4.Ownership.Settlement.Trace.heads
#print axioms RustM4.Ownership.Settlement.Trace.finished
#print axioms RustM4.Ownership.Settlement.Trace.solved
#print axioms RustM4.Ownership.Settlement.Trace.thread
#print axioms RustM4.Ownership.Settlement.Trace.excluded
#print axioms RustM4.Ownership.Settlement.Trace.promoted
#print axioms RustM4.Ownership.Settlement.Trace.each_input
#print axioms RustM4.Ownership.Settlement.Trace.published
#print axioms RustM4.Ownership.Settlement.Trace.votes
#print axioms RustM4.Ownership.Settlement.Trace.detected
#print axioms RustM4.Ownership.Settlement.Trace.layer
#print axioms RustM4.Ownership.Settlement.Trace.pending
#print axioms RustM4.Ownership.Settlement.Trace.process
#print axioms RustM4.Ownership.Settlement.Trace.rounds
#print axioms RustM4.Ownership.Settlement.Trace.ordered
#print axioms RustM4.Ownership.Settlement.Trace.order_inputs
#print axioms RustM4.Ownership.Settlement.Trace.uncertainty
#print axioms RustM4.Ownership.Settlement.Trace.opened
#print axioms RustM4.Ownership.Settlement.tracks
#print axioms RustM4.Access.root_stored
#print axioms RustM4.Applied.receipt
#print axioms RustM4.Applied.settled
#print axioms RustM4.Ownership.Settlement.Tracks.refl
#print axioms RustM4.Ownership.Settlement.Tracks.same
#print axioms RustM4.Ownership.Settlement.Tracks.flag
#print axioms RustM4.Ownership.Settlement.Tracks.length
#print axioms RustM4.Ownership.Settlement.Tracks.atRoot
#print axioms RustM4.Ownership.Settlement.Tracks.ranked
#print axioms RustM4.Access.inspected
#print axioms RustM4.Configured.Absent.metered_entry
#print axioms RustM4.Configured.Absent.rejected_at_entry
#print axioms RustM4.Configured.Absent.stopped_at_entry
#print axioms RustM4.Configured.Absent.withheld
#print axioms RustM4.Configured.Idle.initial_at_entry
#print axioms RustM4.Configured.Idle.settlement_at_entry
#print axioms RustM4.Configured.ModuleStart.addresses
#print axioms RustM4.Configured.ModuleStart.fetched
#print axioms RustM4.Configured.Unloaded.Flags.distributed
#print axioms RustM4.Configured.Unloaded.Flags.edges
#print axioms RustM4.Configured.Unloaded.Flags.history
#print axioms RustM4.Configured.Unloaded.Flags.narrow
#print axioms RustM4.Configured.Unloaded.Flags.readable
#print axioms RustM4.Configured.Unloaded.Flags.recover
#print axioms RustM4.Configured.Unloaded.Flags.sound
#print axioms RustM4.Configured.Unloaded.compare_inputs
#print axioms RustM4.Configured.Unloaded.extended
#print axioms RustM4.Configured.Unloaded.indexed
#print axioms RustM4.Configured.Unloaded.initial
#print axioms RustM4.Configured.Unloaded.layout
#print axioms RustM4.Configured.Unloaded.no_import_edges
#print axioms RustM4.Configured.Unloaded.no_unit
#print axioms RustM4.Configured.Unloaded.operations
#print axioms RustM4.Configured.Unloaded.paired
#print axioms RustM4.Configured.Unloaded.physical
#print axioms RustM4.Configured.Unloaded.readable
#print axioms RustM4.Configured.Unloaded.same_graph
#print axioms RustM4.Configured.Unloaded.space
#print axioms RustM4.Configured.Unloaded.stack
#print axioms RustM4.Configured.Unloaded.unchanged_local
#print axioms RustM4.Configured.Unloaded.walk
#print axioms RustM4.Configured.Unloaded.without_resources
#print axioms RustM4.Configured.after_load
#print axioms RustM4.Configured.first_walk
#print axioms RustM4.Configured.initial_from_load
#print axioms RustM4.Configured.load_clear
#print axioms RustM4.Configured.lookup_from_load
#print axioms RustM4.Configured.lookup_on_entry
#print axioms RustM4.Configured.passed_entry
#print axioms RustM4.Configured.progress_from_load
#print axioms RustM4.Configured.starts
#print axioms RustM4.Configured.total_from_load
#print axioms RustM4.Ownership.TraversalSpace.before_inspection
#print axioms RustM4.Ownership.stack_of_arms
#print axioms RustM4.Configured.Absent.scope_space
#print axioms RustM4.Configured.Absent.spaced_scopes
#print axioms RustM4.Configured.active_declarations
#print axioms RustM4.Configured.declared_start
#print axioms RustM4.Configured.indexed_start
#print axioms RustM4.Configured.keys_start
#print axioms RustM4.Configured.lookup_after_declarations
#print axioms RustM4.Configured.lookup_from_layout
#print axioms RustM4.Configured.lookup_start
#print axioms RustM4.Configured.scope_room
#print axioms RustM4.Lookup.Census.Additions.keep
#print axioms RustM4.Lookup.Census.Additions.published
#print axioms RustM4.Lookup.Census.Additions.step
#print axioms RustM4.Lookup.Census.Additions.still
#print axioms RustM4.Lookup.Census.Issued.mem
#print axioms RustM4.Lookup.Census.Issued.once
#print axioms RustM4.Lookup.Census.Retained.declarations
#print axioms RustM4.Lookup.Census.Schedule.distinct
#print axioms RustM4.Lookup.Census.Schedule.entries
#print axioms RustM4.Lookup.Census.Schedule.includes
#print axioms RustM4.Lookup.Census.Schedule.sublist
#print axioms RustM4.Lookup.Census.Selected.offers
#print axioms RustM4.Lookup.Census.Selected.unique
#print axioms RustM4.Lookup.Census.Unpublished.census
#print axioms RustM4.Lookup.Census.Unpublished.duplicates
#print axioms RustM4.Lookup.Census.additions
#print axioms RustM4.Lookup.Census.declaration_order
#print axioms RustM4.Lookup.Census.declared_names
#print axioms RustM4.Lookup.Census.declared_slot
#print axioms RustM4.Lookup.Census.fixed_offers
#print axioms RustM4.Lookup.Census.issued
#print axioms RustM4.Lookup.Census.owners_once
#print axioms RustM4.Lookup.Census.scheduled
#print axioms RustM4.Lookup.Census.unopened_graph
#print axioms RustM4.Lookup.Published.keep
#print axioms RustM4.Lookup.entry_frame
#print axioms RustM4.Lookup.grown
#print axioms RustM4.Lookup.indexed_slots
#print axioms RustM4.Lookup.insert_capacity
#print axioms RustM4.Lookup.published
#print axioms RustM4.Ownership.HeadLists.Available.account
#print axioms RustM4.Ownership.HeadLists.Available.expand
#print axioms RustM4.Ownership.HeadLists.Available.next
#print axioms RustM4.Ownership.HeadLists.Roots.budget
#print axioms RustM4.Ownership.HeadLists.Separate.frontier
#print axioms RustM4.Ownership.HeadLists.all_widths
#print axioms RustM4.Ownership.RowStorage.Separate.bound
#print axioms RustM4.Ownership.RowStorage.bill
#print axioms RustM4.Ownership.RowStorage.held_width
#print axioms RustM4.Ownership.RowStorage.paid
#print axioms RustM4.Ownership.RowStorage.used_width
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.addExpression
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.addPatterns
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.addRows
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.allPatterns
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.append
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.bodySlots
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.carry
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.declare
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.failed
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.finish
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.initial
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.install
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.linkLoop
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.load
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.modify
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.projected
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.rowLoop
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.single
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.skip
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.slot
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.splice
#print axioms RustM4.SourceImage.PropertyOwners.Tracking.unpack
#print axioms RustM4.SourceImage.PropertyOwners.acquisition_positions
#print axioms RustM4.SourceImage.PropertyOwners.distinct_slots
#print axioms RustM4.SourceImage.PropertyOwners.slotOf
#print axioms RustM4.SourceImage.PropertyOwners.updated
#print axioms RustM4.Configured.ProviderEvidence.index
#print axioms RustM4.Configured.active_scan
#print axioms RustM4.Configured.lookup_after_scans
#print axioms RustM4.Lookup.Census.Added.fresh
#print axioms RustM4.Lookup.Census.Added.insert
#print axioms RustM4.Lookup.Census.Added.record
#print axioms RustM4.Lookup.Census.Blank.census
#print axioms RustM4.Lookup.Census.Blank.duplicates
#print axioms RustM4.Lookup.Census.Blank.listed
#print axioms RustM4.Lookup.Census.Blank.offers
#print axioms RustM4.Lookup.Census.Blank.publish
#print axioms RustM4.Lookup.Census.Kept.apply_cover
#print axioms RustM4.Lookup.Census.Kept.detect
#print axioms RustM4.Lookup.Census.Kept.direct
#print axioms RustM4.Lookup.Census.Kept.edge
#print axioms RustM4.Lookup.Census.Kept.endpoint
#print axioms RustM4.Lookup.Census.Kept.expression
#print axioms RustM4.Lookup.Census.Kept.finish
#print axioms RustM4.Lookup.Census.Kept.flag
#print axioms RustM4.Lookup.Census.Kept.keep
#print axioms RustM4.Lookup.Census.Kept.order
#print axioms RustM4.Lookup.Census.Kept.order_inputs
#print axioms RustM4.Lookup.Census.Kept.project
#print axioms RustM4.Lookup.Census.Kept.project_final
#print axioms RustM4.Lookup.Census.Kept.providers
#print axioms RustM4.Lookup.Census.Kept.put
#print axioms RustM4.Lookup.Census.Kept.reads
#print axioms RustM4.Lookup.Census.Kept.recover
#print axioms RustM4.Lookup.Census.Kept.reference
#print axioms RustM4.Lookup.Census.Kept.reorder
#print axioms RustM4.Lookup.Census.Kept.rule_out
#print axioms RustM4.Lookup.Census.Kept.solve
#print axioms RustM4.Lookup.Census.Kept.target
#print axioms RustM4.Lookup.Census.Kept.transport
#print axioms RustM4.Lookup.Census.Kept.visit
#print axioms RustM4.Lookup.Census.Keys.start
#print axioms RustM4.Lookup.Census.References.write
#print axioms RustM4.Lookup.Census.Refreshed.retained
#print axioms RustM4.Lookup.Census.Retained.edit
#print axioms RustM4.Lookup.Census.Retained.refl
#print axioms RustM4.Lookup.Census.Retained.trans
#print axioms RustM4.Lookup.Census.declared_offers
#print axioms RustM4.Lookup.Census.edited
#print axioms RustM4.Lookup.Census.first_scan
#print axioms RustM4.Lookup.Census.initial_offers
#print axioms RustM4.Lookup.Census.kept_cycled
#print axioms RustM4.Lookup.Census.kept_layer
#print axioms RustM4.Lookup.Census.kept_observed
#print axioms RustM4.Lookup.Census.kept_processed
#print axioms RustM4.Lookup.Census.kept_retained
#print axioms RustM4.Lookup.Census.kept_rounds
#print axioms RustM4.Lookup.Census.path_record
#print axioms RustM4.Lookup.Census.refreshed
#print axioms RustM4.Lookup.Census.scan_result
#print axioms RustM4.Lookup.Census.tracked
#print axioms RustM4.Lookup.Census.unopened
#print axioms RustM4.Lookup.Keys.appended
#print axioms RustM4.Lookup.posted_unit
#print axioms RustM4.Configured.active_indices
#print axioms RustM4.Configured.active_keys
#print axioms RustM4.Configured.lookup_from_providers
#print axioms RustM4.Configured.starting_facts
#print axioms RustM4.Lookup.Census.Keys.apply_cover
#print axioms RustM4.Lookup.Census.Keys.census
#print axioms RustM4.Lookup.Census.Keys.detect
#print axioms RustM4.Lookup.Census.Keys.direct
#print axioms RustM4.Lookup.Census.Keys.duplicates
#print axioms RustM4.Lookup.Census.Keys.edge
#print axioms RustM4.Lookup.Census.Keys.edit
#print axioms RustM4.Lookup.Census.Keys.endpoint
#print axioms RustM4.Lookup.Census.Keys.expression
#print axioms RustM4.Lookup.Census.Keys.finish
#print axioms RustM4.Lookup.Census.Keys.flag
#print axioms RustM4.Lookup.Census.Keys.fresh
#print axioms RustM4.Lookup.Census.Keys.keep
#print axioms RustM4.Lookup.Census.Keys.order
#print axioms RustM4.Lookup.Census.Keys.order_inputs
#print axioms RustM4.Lookup.Census.Keys.project
#print axioms RustM4.Lookup.Census.Keys.project_final
#print axioms RustM4.Lookup.Census.Keys.providers
#print axioms RustM4.Lookup.Census.Keys.publish
#print axioms RustM4.Lookup.Census.Keys.reads
#print axioms RustM4.Lookup.Census.Keys.recover
#print axioms RustM4.Lookup.Census.Keys.reference
#print axioms RustM4.Lookup.Census.Keys.reorder
#print axioms RustM4.Lookup.Census.Keys.rule_out
#print axioms RustM4.Lookup.Census.Keys.solve
#print axioms RustM4.Lookup.Census.Keys.target
#print axioms RustM4.Lookup.Census.Keys.transport
#print axioms RustM4.Lookup.Census.Keys.visit
#print axioms RustM4.Lookup.Census.cycled
#print axioms RustM4.Lookup.Census.extended
#print axioms RustM4.Lookup.Census.extended_offers
#print axioms RustM4.Lookup.Census.layer
#print axioms RustM4.Lookup.Census.observed
#print axioms RustM4.Lookup.Census.processed
#print axioms RustM4.Lookup.Census.retained
#print axioms RustM4.Lookup.Census.rounds
#print axioms RustM4.Lookup.Census.settled
#print axioms RustM4.Access.Placement.access_by_lookup
#print axioms RustM4.Access.Placement.after_resolution
#print axioms RustM4.Access.Placement.no_holders
#print axioms RustM4.Access.Placement.physical_from_origins
#print axioms RustM4.Access.Placement.published_index
#print axioms RustM4.Configured.Absent.indexed_from_graph
#print axioms RustM4.Configured.active_lookup
#print axioms RustM4.Configured.entry_failure
#print axioms RustM4.Configured.first_lookup
#print axioms RustM4.Configured.lookup_from_indices
#print axioms RustM4.Configured.preserved_parents
#print axioms RustM4.Configured.ranked_submission
#print axioms RustM4.Configured.starting_room
#print axioms RustM4.Lookup.indexed_origins
#print axioms RustM4.Ownership.Aligned.replaced
#print axioms RustM4.Ownership.Enrollment.at_owner
#print axioms RustM4.Ownership.Enrollment.excluded_enter
#print axioms RustM4.Ownership.Enrollment.excluded_visit
#print axioms RustM4.Ownership.Enrollment.first_exclusions
#print axioms RustM4.Ownership.Enrollment.other_level
#print axioms RustM4.Ownership.Enrollment.registration
#print axioms RustM4.Ownership.Enrollment.registration_fields
#print axioms RustM4.Ownership.Enrollment.untouched
#print axioms RustM4.Ownership.Initial.ordered
#print axioms RustM4.Ownership.Prefix.traversal
#print axioms RustM4.Ownership.RootIndex.completed
#print axioms RustM4.Ownership.RootIndex.extended
#print axioms RustM4.Ownership.RootIndex.settled
#print axioms RustM4.Ownership.SameLevels.chain
#print axioms RustM4.Ownership.Settlement.UpdateTrace.detected
#print axioms RustM4.Ownership.Settlement.UpdateTrace.each_input
#print axioms RustM4.Ownership.Settlement.UpdateTrace.excluded
#print axioms RustM4.Ownership.Settlement.UpdateTrace.finished
#print axioms RustM4.Ownership.Settlement.UpdateTrace.heads
#print axioms RustM4.Ownership.Settlement.UpdateTrace.layer
#print axioms RustM4.Ownership.Settlement.UpdateTrace.more_names
#print axioms RustM4.Ownership.Settlement.UpdateTrace.names
#print axioms RustM4.Ownership.Settlement.UpdateTrace.opened
#print axioms RustM4.Ownership.Settlement.UpdateTrace.order_inputs
#print axioms RustM4.Ownership.Settlement.UpdateTrace.ordered
#print axioms RustM4.Ownership.Settlement.UpdateTrace.pending
#print axioms RustM4.Ownership.Settlement.UpdateTrace.process
#print axioms RustM4.Ownership.Settlement.UpdateTrace.promoted
#print axioms RustM4.Ownership.Settlement.UpdateTrace.published
#print axioms RustM4.Ownership.Settlement.UpdateTrace.rounds
#print axioms RustM4.Ownership.Settlement.UpdateTrace.solved
#print axioms RustM4.Ownership.Settlement.UpdateTrace.uncertainty
#print axioms RustM4.Ownership.Settlement.UpdateTrace.votes
#print axioms RustM4.Ownership.Settlement.Updates.indexes
#print axioms RustM4.Ownership.Settlement.Updates.tracks
#print axioms RustM4.Ownership.Settlement.carry
#print axioms RustM4.Ownership.Settlement.detected
#print axioms RustM4.Ownership.Settlement.each_input
#print axioms RustM4.Ownership.Settlement.excluded
#print axioms RustM4.Ownership.Settlement.finished
#print axioms RustM4.Ownership.Settlement.heads
#print axioms RustM4.Ownership.Settlement.layer
#print axioms RustM4.Ownership.Settlement.more_names
#print axioms RustM4.Ownership.Settlement.names
#print axioms RustM4.Ownership.Settlement.opened
#print axioms RustM4.Ownership.Settlement.order_inputs
#print axioms RustM4.Ownership.Settlement.ordered
#print axioms RustM4.Ownership.Settlement.pending
#print axioms RustM4.Ownership.Settlement.process
#print axioms RustM4.Ownership.Settlement.promoted
#print axioms RustM4.Ownership.Settlement.published
#print axioms RustM4.Ownership.Settlement.rounds
#print axioms RustM4.Ownership.Settlement.solved
#print axioms RustM4.Ownership.Settlement.uncertainty
#print axioms RustM4.Ownership.Settlement.updates
#print axioms RustM4.Ownership.Settlement.votes
#print axioms RustM4.Ownership.TraversalSpace.indexed
#print axioms RustM4.Ownership.completed_indices
#print axioms RustM4.Ownership.ordered_origins
#print axioms RustM4.Ownership.signature_excluded
#print axioms RustM4.Ownership.signature_kept
#print axioms RustM4.Configured.Absent.GraceOrder.add
#print axioms RustM4.Configured.Absent.GraceOrder.plain
#print axioms RustM4.Configured.Absent.Tables.order
#print axioms RustM4.Configured.Idle.Resolved.survey
#print axioms RustM4.Configured.Idle.Resolved.written
#print axioms RustM4.Configured.Idle.Vacant.at_node
#print axioms RustM4.Configured.Idle.Vacant.mark
#print axioms RustM4.Configured.Idle.Vacant.queries
#print axioms RustM4.Configured.Idle.Vacant.reached
#print axioms RustM4.Configured.Idle.Vacant.space
#print axioms RustM4.Configured.Idle.grace_order
#print axioms RustM4.Configured.Idle.lookup
#print axioms RustM4.Configured.Idle.order_history
#print axioms RustM4.Configured.Idle.plain_read
#print axioms RustM4.Configured.Idle.plans
#print axioms RustM4.Configured.Idle.serial
#print axioms RustM4.Configured.Idle.settled
#print axioms RustM4.Configured.Idle.signature_at
#print axioms RustM4.Configured.Idle.signatures
#print axioms RustM4.Configured.checks
#print axioms RustM4.Configured.entered
#print axioms RustM4.Configured.from_table
#print axioms RustM4.Configured.signature_construction
#print axioms RustM4.Configured.source_lookup
#print axioms RustM4.Lookup.at_allowance
#print axioms RustM4.Lookup.chain_length
#print axioms RustM4.Lookup.from_tables
#print axioms RustM4.DeliveryProof.Reads.application
#print axioms RustM4.DeliveryProof.Reads.elaborate
#print axioms RustM4.DeliveryProof.Reads.expression
#print axioms RustM4.DeliveryProof.Reads.member
#print axioms RustM4.DeliveryProof.Reads.origin
#print axioms RustM4.DeliveryProof.Reads.project
#print axioms RustM4.DeliveryProof.Reads.published
#print axioms RustM4.DeliveryProof.Reads.slot
#print axioms RustM4.DeliveryProof.Reads.supply
#print axioms RustM4.DeliveryProof.agreement
#print axioms RustM4.DeliveryProof.binding
#print axioms RustM4.DeliveryProof.body
#print axioms RustM4.DeliveryProof.call_links
#print axioms RustM4.DeliveryProof.captures
#print axioms RustM4.DeliveryProof.combined
#print axioms RustM4.DeliveryProof.compare_site
#print axioms RustM4.DeliveryProof.complete_entry
#print axioms RustM4.DeliveryProof.constant
#print axioms RustM4.DeliveryProof.native_analysis
#print axioms RustM4.DeliveryProof.node
#print axioms RustM4.DeliveryProof.one
#print axioms RustM4.DeliveryProof.parameter
#print axioms RustM4.DeliveryProof.parameters
#print axioms RustM4.DeliveryProof.patterns
#print axioms RustM4.DeliveryProof.production
#print axioms RustM4.DeliveryProof.property
#print axioms RustM4.DeliveryProof.returned_reads
#print axioms RustM4.DeliveryProof.rows
#print axioms RustM4.DeliveryProof.spread_link
#print axioms RustM4.IdentityInput.boundary
#print axioms RustM4.IdentityInput.clean
#print axioms RustM4.IdentityInput.delivers
#print axioms RustM4.IdentityInput.execution
#print axioms RustM4.IdentityInput.input
#print axioms RustM4.IdentityInput.padded
#print axioms RustM4.IdentityInput.size
#print axioms RustM4.IdentityInput.upper
#print axioms RustM4.IdentityInput.within
#print axioms RustM4.Sheet.by_frame
#print axioms RustM4.Sheet.initial_graph
#print axioms RustM4.Configured.Idle.applied
#print axioms RustM4.Configured.Idle.classify_members
#print axioms RustM4.Configured.Idle.classify_rootless
#print axioms RustM4.Configured.Idle.collect
#print axioms RustM4.Configured.Idle.counted
#print axioms RustM4.Configured.Idle.diagnosed
#print axioms RustM4.Configured.Idle.exposure
#print axioms RustM4.Configured.Idle.exposure_room
#print axioms RustM4.Configured.Idle.finish_active
#print axioms RustM4.Configured.Idle.layout
#print axioms RustM4.Configured.Idle.limited_length
#print axioms RustM4.Configured.Idle.member
#print axioms RustM4.Configured.Idle.members
#print axioms RustM4.Configured.Idle.no_imports
#print axioms RustM4.Configured.Idle.no_needs
#print axioms RustM4.Configured.Idle.notices
#print axioms RustM4.Configured.Idle.overlong
#print axioms RustM4.Configured.Idle.overlong_history
#print axioms RustM4.Configured.Idle.oversized
#print axioms RustM4.Configured.Idle.publish_empty
#print axioms RustM4.Configured.Idle.report
#print axioms RustM4.Configured.Idle.rootless_completion
#print axioms RustM4.Configured.Idle.rootless_history
#print axioms RustM4.Configured.Idle.solved
#print axioms RustM4.Configured.Idle.submission
#print axioms RustM4.Configured.Idle.wiring
#print axioms RustM4.Configured.roots
#print axioms RustM4.Configured.scheduled
#print axioms RustM4.Configured.without_root
#print axioms RustM4.DeliveryProof.executes
#print axioms RustM4.DeliveryProof.prior
#print axioms RustM4.DeliveryProof.ready
#print axioms RustM4.Clauses.Permission.acquired
#print axioms RustM4.Clauses.Permission.before_publish
#print axioms RustM4.Clauses.Permission.identified
#print axioms RustM4.Clauses.Permission.initial
#print axioms RustM4.Clauses.Permission.permission
#print axioms RustM4.Clauses.Permission.published
#print axioms RustM4.Clauses.Permission.reported
#print axioms RustM4.Clauses.Permission.resolved
#print axioms RustM4.Clauses.Permission.retained
#print axioms RustM4.Clauses.denied
#print axioms RustM4.Clauses.entered_arm
#print axioms RustM4.Clauses.request_ready
#print axioms RustM4.Clauses.requested_iff
#print axioms RustM4.Configured.Absent.structural_source
#print axioms RustM4.Configured.Idle.Clear.allocate
#print axioms RustM4.Configured.Idle.Clear.poll
#print axioms RustM4.Configured.Idle.Clear.record
#print axioms RustM4.Configured.Idle.adjacency
#print axioms RustM4.Configured.Idle.apply_rewrite
#print axioms RustM4.Configured.Idle.choose
#print axioms RustM4.Configured.Idle.clear
#print axioms RustM4.Configured.Idle.close
#print axioms RustM4.Configured.Idle.complete_selection
#print axioms RustM4.Configured.Idle.completed
#print axioms RustM4.Configured.Idle.copy
#print axioms RustM4.Configured.Idle.cursor
#print axioms RustM4.Configured.Idle.cycles
#print axioms RustM4.Configured.Idle.detect
#print axioms RustM4.Configured.Idle.detection
#print axioms RustM4.Configured.Idle.domain
#print axioms RustM4.Configured.Idle.edges
#print axioms RustM4.Configured.Idle.empty_unit
#print axioms RustM4.Configured.Idle.end_index
#print axioms RustM4.Configured.Idle.end_vec
#print axioms RustM4.Configured.Idle.entered
#print axioms RustM4.Configured.Idle.equations
#print axioms RustM4.Configured.Idle.extended_plain
#print axioms RustM4.Configured.Idle.finish
#print axioms RustM4.Configured.Idle.finish_structural
#print axioms RustM4.Configured.Idle.first_range
#print axioms RustM4.Configured.Idle.formation
#print axioms RustM4.Configured.Idle.held_rewrite
#print axioms RustM4.Configured.Idle.identify
#print axioms RustM4.Configured.Idle.init_reading
#print axioms RustM4.Configured.Idle.initialized
#print axioms RustM4.Configured.Idle.inputs
#print axioms RustM4.Configured.Idle.load
#print axioms RustM4.Configured.Idle.markers
#print axioms RustM4.Configured.Idle.no_requests
#print axioms RustM4.Configured.Idle.observe
#print axioms RustM4.Configured.Idle.one
#print axioms RustM4.Configured.Idle.order
#print axioms RustM4.Configured.Idle.order_end
#print axioms RustM4.Configured.Idle.ordering
#print axioms RustM4.Configured.Idle.partition
#print axioms RustM4.Configured.Idle.plain
#print axioms RustM4.Configured.Idle.plus_zero
#print axioms RustM4.Configured.Idle.prepare
#print axioms RustM4.Configured.Idle.prepare_rewrite
#print axioms RustM4.Configured.Idle.prepared
#print axioms RustM4.Configured.Idle.prepared_rewrite
#print axioms RustM4.Configured.Idle.process
#print axioms RustM4.Configured.Idle.project
#print axioms RustM4.Configured.Idle.queue
#print axioms RustM4.Configured.Idle.readable
#print axioms RustM4.Configured.Idle.ready_to_resolve
#print axioms RustM4.Configured.Idle.record_turn
#print axioms RustM4.Configured.Idle.refusal
#print axioms RustM4.Configured.Idle.regions
#print axioms RustM4.Configured.Idle.replay
#print axioms RustM4.Configured.Idle.reserved
#print axioms RustM4.Configured.Idle.resolve_empty
#print axioms RustM4.Configured.Idle.resolve_rootless
#print axioms RustM4.Configured.Idle.rewrites
#print axioms RustM4.Configured.Idle.scaled_zero
#print axioms RustM4.Configured.Idle.scopes_complete
#print axioms RustM4.Configured.Idle.seal_uses
#print axioms RustM4.Configured.Idle.sealed_pass
#print axioms RustM4.Configured.Idle.seed
#print axioms RustM4.Configured.Idle.select
#print axioms RustM4.Configured.Idle.selection
#print axioms RustM4.Configured.Idle.settings
#print axioms RustM4.Configured.Idle.settle
#print axioms RustM4.Configured.Idle.solve
#print axioms RustM4.Configured.Idle.start_dfs
#print axioms RustM4.Configured.Idle.stopped
#print axioms RustM4.Configured.Idle.structural_passes
#print axioms RustM4.Configured.Idle.structural_resolve
#print axioms RustM4.Configured.Idle.survey
#print axioms RustM4.Configured.Idle.sweep
#print axioms RustM4.Configured.Idle.turn
#print axioms RustM4.Configured.Idle.unchanged
#print axioms RustM4.Configured.Idle.unchanged_use
#print axioms RustM4.Configured.Idle.untouched
#print axioms RustM4.Configured.Idle.unused
#print axioms RustM4.Configured.Idle.validated
#print axioms RustM4.Configured.Idle.walk_uses
#print axioms RustM4.Configured.arm_progress
#print axioms RustM4.Configured.root_arms
#print axioms RustM4.Configured.source_progress
#print axioms RustM4.Configured.split_progress
#print axioms RustM4.Configured.table_progress
#print axioms RustM4.Configured.Absent.cancelled_source
#print axioms RustM4.Configured.Absent.clear_iff
#print axioms RustM4.Configured.Absent.scoped_from_graph
#print axioms RustM4.Configured.Absent.source_limit
#print axioms RustM4.Configured.Absent.stopped_completion
#print axioms RustM4.Configured.Absent.stopped_source
#print axioms RustM4.Configured.Absent.submission_scopes
#print axioms RustM4.Configured.Absent.visible_sink
#print axioms RustM4.Configured.Idle.OfferSpace.declare
#print axioms RustM4.Configured.Idle.OfferSpace.weaken
#print axioms RustM4.Configured.Idle.Quiet.no_row
#print axioms RustM4.Configured.Idle.Quiet.summary
#print axioms RustM4.Configured.Idle.accessible
#print axioms RustM4.Configured.Idle.acquired_catalogue
#print axioms RustM4.Configured.Idle.build
#print axioms RustM4.Configured.Idle.extended
#print axioms RustM4.Configured.Idle.first_export
#print axioms RustM4.Configured.Idle.fresh
#print axioms RustM4.Configured.Idle.namespaces_public
#print axioms RustM4.Configured.Idle.offer_loop
#print axioms RustM4.Configured.Idle.offer_table
#print axioms RustM4.Configured.Idle.public_lookup
#print axioms RustM4.Configured.Idle.publish
#print axioms RustM4.Configured.Idle.publish_both
#print axioms RustM4.Configured.Idle.publish_list
#print axioms RustM4.Configured.Idle.quiet
#print axioms RustM4.Configured.Idle.references
#print axioms RustM4.Configured.Idle.summaries
#print axioms RustM4.Configured.concluded
#print axioms RustM4.Configured.finish_stopped
#print axioms RustM4.Configured.fresh_map
#print axioms RustM4.Configured.initial_stop
#print axioms RustM4.Configured.limit_result
#print axioms RustM4.Configured.no_fresh
#print axioms RustM4.Configured.outstanding
#print axioms RustM4.Configured.record_zero
#print axioms RustM4.Configured.remaining
#print axioms RustM4.Configured.resolve_stopped
#print axioms RustM4.Configured.retain_eager
#print axioms RustM4.Configured.settle_stopped
#print axioms RustM4.Configured.stopped_passes
#print axioms RustM4.Configured.structural_result
#print axioms RustM4.Configured.unpublished
#print axioms RustM4.Configured.unselected
#print axioms RustM4.Lifting.CanReopen.initial
#print axioms RustM4.Lifting.Reopened.sizes
#print axioms RustM4.Lifting.position_loop
#print axioms RustM4.Lifting.positions
#print axioms RustM4.Lifting.reopen
#print axioms RustM4.Lifting.reopen_heads
#print axioms RustM4.Lifting.reopen_uses
#print axioms RustM4.Ownership.BinderCredit.after
#print axioms RustM4.Ownership.BinderCredit.room
#print axioms RustM4.Ownership.HeadKeys.after
#print axioms RustM4.Ownership.Initial.credit
#print axioms RustM4.Ownership.Prefix.keys
#print axioms RustM4.Ownership.TraversalSpace.build
#print axioms RustM4.Ownership.TraversalSpace.next
#print axioms RustM4.Ownership.adopted.keys
#print axioms RustM4.Ownership.enroll_once
#print axioms RustM4.Ownership.event_once
#print axioms RustM4.Ownership.first_keys
#print axioms RustM4.Ownership.limits_at
#print axioms RustM4.Ownership.register_once
#print axioms RustM4.Ownership.run_once
#print axioms RustM4.Ownership.subcost
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.assignment
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.builtins
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.declared
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.expression
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.family
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.functions
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.install
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.member
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.names
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.native
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.operation
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.operations
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.owners
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.paired
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.refl
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.register
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.revise
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.signature
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.single
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.slot
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.trans
#print axioms RustM4.Configured.Absent.Wiring.EagerStep.unpack
#print axioms RustM4.Configured.Absent.Wiring.blank_count
#print axioms RustM4.Configured.Absent.Wiring.declared_count
#print axioms RustM4.Configured.Absent.Wiring.distribution
#print axioms RustM4.Configured.Absent.Wiring.eager
#print axioms RustM4.Configured.Absent.Wiring.eager_graph
#print axioms RustM4.Configured.Absent.Wiring.revised_count
#print axioms RustM4.Configured.Absent.Wiring.source_bodies
#print axioms RustM4.Configured.Absent.allocation
#print axioms RustM4.Configured.Absent.required_space
#print axioms RustM4.Configured.Absent.scope_bound
#print axioms RustM4.Configured.Absent.scopes
#print axioms RustM4.Configured.Absent.submission_entry
#print axioms RustM4.Ownership.Consecutive.count
#print axioms RustM4.Ownership.Distributed.capacity
#print axioms RustM4.Ownership.Funded.after
#print axioms RustM4.Ownership.Funded.enroll
#print axioms RustM4.Ownership.Funded.prepare
#print axioms RustM4.Ownership.Funded.room
#print axioms RustM4.Ownership.Initial.funded
#print axioms RustM4.Ownership.Initial.paid
#print axioms RustM4.Ownership.Paid.enter
#print axioms RustM4.Ownership.Paid.fresh
#print axioms RustM4.Ownership.Paid.next_cost
#print axioms RustM4.Ownership.Paid.total_cost
#print axioms RustM4.Ownership.Prefix.funded
#print axioms RustM4.Ownership.Prefix.paid
#print axioms RustM4.Ownership.Woven.count
#print axioms RustM4.Ownership.Written.count
#print axioms RustM4.Ownership.adopted.bound
#print axioms RustM4.Ownership.allocation_bound
#print axioms RustM4.Ownership.containsRows.length
#print axioms RustM4.Ownership.holder_sizes
#print axioms RustM4.Ownership.pending_size
#print axioms RustM4.Configured.Absent.Prepared.enter
#print axioms RustM4.Configured.Absent.Prepared.withheld
#print axioms RustM4.Configured.Absent.active_entry
#print axioms RustM4.Configured.Absent.cancelled_start
#print axioms RustM4.Configured.Absent.configuration
#print axioms RustM4.Configured.Absent.prepare
#print axioms RustM4.Configured.Absent.withheld_entry
#print axioms RustM4.Ownership.Anchored.container_alive
#print axioms RustM4.Ownership.Attached.retains
#print axioms RustM4.Ownership.Census.attach
#print axioms RustM4.Ownership.Census.enroll
#print axioms RustM4.Ownership.Census.enter
#print axioms RustM4.Ownership.Census.level_room
#print axioms RustM4.Ownership.Census.site_room
#print axioms RustM4.Ownership.Census.visit
#print axioms RustM4.Ownership.Enrolled.retains
#print axioms RustM4.Ownership.Initial.census
#print axioms RustM4.Ownership.Initial.located
#print axioms RustM4.Ownership.LocatedWork.after
#print axioms RustM4.Ownership.Permitted.limits
#print axioms RustM4.Ownership.Prefix.census
#print axioms RustM4.Ownership.Prefix.located
#print axioms RustM4.Ownership.Retains.move
#print axioms RustM4.Ownership.all_set
#print axioms RustM4.Ownership.assigned_tasks
#print axioms RustM4.Ownership.at_most_total
#print axioms RustM4.Ownership.child_address
#print axioms RustM4.Ownership.next_visit
#print axioms RustM4.Ownership.node_links
#print axioms RustM4.Ownership.permitted_of_limits
#print axioms RustM4.Ownership.safe_iff
#print axioms RustM4.Ownership.written_nodes
#print axioms RustM4.Configured.Absent.Available.walk
#print axioms RustM4.Configured.Absent.Wiring.Full.assignment
#print axioms RustM4.Configured.Absent.Wiring.Full.builtins
#print axioms RustM4.Configured.Absent.Wiring.Full.declared
#print axioms RustM4.Configured.Absent.Wiring.Full.expression
#print axioms RustM4.Configured.Absent.Wiring.Full.family
#print axioms RustM4.Configured.Absent.Wiring.Full.functions
#print axioms RustM4.Configured.Absent.Wiring.Full.install
#print axioms RustM4.Configured.Absent.Wiring.Full.member
#print axioms RustM4.Configured.Absent.Wiring.Full.names
#print axioms RustM4.Configured.Absent.Wiring.Full.native
#print axioms RustM4.Configured.Absent.Wiring.Full.operation
#print axioms RustM4.Configured.Absent.Wiring.Full.operations
#print axioms RustM4.Configured.Absent.Wiring.Full.owners
#print axioms RustM4.Configured.Absent.Wiring.Full.paired
#print axioms RustM4.Configured.Absent.Wiring.Full.refl
#print axioms RustM4.Configured.Absent.Wiring.Full.register
#print axioms RustM4.Configured.Absent.Wiring.Full.revise
#print axioms RustM4.Configured.Absent.Wiring.Full.signature
#print axioms RustM4.Configured.Absent.Wiring.Full.single
#print axioms RustM4.Configured.Absent.Wiring.Full.slot
#print axioms RustM4.Configured.Absent.Wiring.Full.stable
#print axioms RustM4.Configured.Absent.Wiring.Full.trans
#print axioms RustM4.Configured.Absent.Wiring.Full.unpack
#print axioms RustM4.Configured.Absent.Wiring.Vector.add
#print axioms RustM4.Configured.Absent.Wiring.Vector.empty
#print axioms RustM4.Configured.Absent.Wiring.Vector.later
#print axioms RustM4.Configured.Absent.Wiring.Vector.parameter
#print axioms RustM4.Configured.Absent.Wiring.formed
#print axioms RustM4.Configured.Absent.Wiring.initial_lists
#print axioms RustM4.Configured.Absent.Wiring.lists
#print axioms RustM4.Configured.Absent.Wiring.registered
#print axioms RustM4.Configured.Absent.Wiring.route
#print axioms RustM4.Configured.Absent.source_walk
#print axioms RustM4.Configured.Absent.submission_walk
#print axioms RustM4.Host.Storage.Addressed.traversable
#print axioms RustM4.Host.Storage.Traversable.algorithm
#print axioms RustM4.Host.Storage.Traversable.arm_inside
#print axioms RustM4.Host.Storage.Traversable.atom_edges
#print axioms RustM4.Host.Storage.Traversable.declarations
#print axioms RustM4.Host.Storage.Traversable.edges
#print axioms RustM4.Host.Storage.Traversable.parent_inside
#print axioms RustM4.Host.Storage.Traversable.patterns
#print axioms RustM4.Host.Storage.Traversable.payload_inside
#print axioms RustM4.Host.Storage.Traversable.profile
#print axioms RustM4.Host.Storage.Traversable.row
#print axioms RustM4.Host.Storage.Traversable.source
#print axioms RustM4.Host.Storage.Traversable.source_edges
#print axioms RustM4.Host.Storage.Traversable.terms
#print axioms RustM4.Host.Storage.algorithm
#print axioms RustM4.Host.Storage.arm_inside
#print axioms RustM4.Host.Storage.arm_length
#print axioms RustM4.Host.Storage.atom_edges
#print axioms RustM4.Host.Storage.declarations
#print axioms RustM4.Host.Storage.edges
#print axioms RustM4.Host.Storage.level_subset
#print axioms RustM4.Host.Storage.parent_inside
#print axioms RustM4.Host.Storage.patterns
#print axioms RustM4.Host.Storage.payload_inside
#print axioms RustM4.Host.Storage.row
#print axioms RustM4.Host.Storage.small_payload
#print axioms RustM4.Host.Storage.subgroup_ok
#print axioms RustM4.Host.Storage.tables
#print axioms RustM4.Host.Storage.terms
#print axioms RustM4.Configured.Absent.Wiring.Body.later
#print axioms RustM4.Configured.Absent.Wiring.Clause.later
#print axioms RustM4.Configured.Absent.Wiring.Placed.body
#print axioms RustM4.Configured.Absent.Wiring.Placed.clause
#print axioms RustM4.Configured.Absent.Wiring.Placed.later
#print axioms RustM4.Configured.Absent.Wiring.Sound.declarations
#print axioms RustM4.Configured.Absent.Wiring.Step.names
#print axioms RustM4.Configured.Absent.Wiring.Step.refl
#print axioms RustM4.Configured.Absent.Wiring.Step.same
#print axioms RustM4.Configured.Absent.Wiring.Step.trans
#print axioms RustM4.Configured.Absent.Wiring.acquired
#print axioms RustM4.Configured.Absent.Wiring.arm
#print axioms RustM4.Configured.Absent.Wiring.assignment
#print axioms RustM4.Configured.Absent.Wiring.body
#print axioms RustM4.Configured.Absent.Wiring.builtins
#print axioms RustM4.Configured.Absent.Wiring.checked
#print axioms RustM4.Configured.Absent.Wiring.connected
#print axioms RustM4.Configured.Absent.Wiring.declared
#print axioms RustM4.Configured.Absent.Wiring.expression
#print axioms RustM4.Configured.Absent.Wiring.family
#print axioms RustM4.Configured.Absent.Wiring.functions
#print axioms RustM4.Configured.Absent.Wiring.install
#print axioms RustM4.Configured.Absent.Wiring.lowered
#print axioms RustM4.Configured.Absent.Wiring.member
#print axioms RustM4.Configured.Absent.Wiring.native
#print axioms RustM4.Configured.Absent.Wiring.operation
#print axioms RustM4.Configured.Absent.Wiring.operations
#print axioms RustM4.Configured.Absent.Wiring.owners
#print axioms RustM4.Configured.Absent.Wiring.paired
#print axioms RustM4.Configured.Absent.Wiring.register
#print axioms RustM4.Configured.Absent.Wiring.revise
#print axioms RustM4.Configured.Absent.Wiring.signature
#print axioms RustM4.Configured.Absent.Wiring.single
#print axioms RustM4.Configured.Absent.Wiring.slot
#print axioms RustM4.Configured.Absent.Wiring.unpack
#print axioms RustM4.ParserRoom.PatternSlots.Flow.refl
#print axioms RustM4.ParserRoom.PatternSlots.Flow.trans
#print axioms RustM4.ParserRoom.PatternSlots.Keeps.flow
#print axioms RustM4.ParserRoom.PatternSlots.Keeps.refl
#print axioms RustM4.ParserRoom.PatternSlots.Keeps.same
#print axioms RustM4.ParserRoom.PatternSlots.Keeps.trans
#print axioms RustM4.ParserRoom.PatternSlots.Nested.later
#print axioms RustM4.ParserRoom.PatternSlots.Pass.add_targets
#print axioms RustM4.ParserRoom.PatternSlots.Pass.after_token
#print axioms RustM4.ParserRoom.PatternSlots.Pass.arguments
#print axioms RustM4.ParserRoom.PatternSlots.Pass.assignment
#print axioms RustM4.ParserRoom.PatternSlots.Pass.assignment_target
#print axioms RustM4.ParserRoom.PatternSlots.Pass.atom
#print axioms RustM4.ParserRoom.PatternSlots.Pass.begin_block
#print axioms RustM4.ParserRoom.PatternSlots.Pass.begin_expression
#print axioms RustM4.ParserRoom.PatternSlots.Pass.begin_group
#print axioms RustM4.ParserRoom.PatternSlots.Pass.begin_head
#print axioms RustM4.ParserRoom.PatternSlots.Pass.begin_open
#print axioms RustM4.ParserRoom.PatternSlots.Pass.binary
#print axioms RustM4.ParserRoom.PatternSlots.Pass.bind_name
#print axioms RustM4.ParserRoom.PatternSlots.Pass.brackets
#print axioms RustM4.ParserRoom.PatternSlots.Pass.chained
#print axioms RustM4.ParserRoom.PatternSlots.Pass.check_arities
#print axioms RustM4.ParserRoom.PatternSlots.Pass.check_target
#print axioms RustM4.ParserRoom.PatternSlots.Pass.checked_targets
#print axioms RustM4.ParserRoom.PatternSlots.Pass.close_body
#print axioms RustM4.ParserRoom.PatternSlots.Pass.close_brackets
#print axioms RustM4.ParserRoom.PatternSlots.Pass.close_pattern
#print axioms RustM4.ParserRoom.PatternSlots.Pass.collecting
#print axioms RustM4.ParserRoom.PatternSlots.Pass.comparison
#print axioms RustM4.ParserRoom.PatternSlots.Pass.complete_call
#print axioms RustM4.ParserRoom.PatternSlots.Pass.complete_group
#print axioms RustM4.ParserRoom.PatternSlots.Pass.complete_groups
#print axioms RustM4.ParserRoom.PatternSlots.Pass.consume
#print axioms RustM4.ParserRoom.PatternSlots.Pass.copied_targets
#print axioms RustM4.ParserRoom.PatternSlots.Pass.declare
#print axioms RustM4.ParserRoom.PatternSlots.Pass.delimited
#print axioms RustM4.ParserRoom.PatternSlots.Pass.discard
#print axioms RustM4.ParserRoom.PatternSlots.Pass.dispatch
#print axioms RustM4.ParserRoom.PatternSlots.Pass.dot
#print axioms RustM4.ParserRoom.PatternSlots.Pass.dot_name
#print axioms RustM4.ParserRoom.PatternSlots.Pass.expr
#print axioms RustM4.ParserRoom.PatternSlots.Pass.expressions
#print axioms RustM4.ParserRoom.PatternSlots.Pass.find_family
#print axioms RustM4.ParserRoom.PatternSlots.Pass.finish
#print axioms RustM4.ParserRoom.PatternSlots.Pass.finish_assignment
#print axioms RustM4.ParserRoom.PatternSlots.Pass.finish_clause
#print axioms RustM4.ParserRoom.PatternSlots.Pass.finish_head
#print axioms RustM4.ParserRoom.PatternSlots.Pass.graced
#print axioms RustM4.ParserRoom.PatternSlots.Pass.hole
#print axioms RustM4.ParserRoom.PatternSlots.Pass.identifier
#print axioms RustM4.ParserRoom.PatternSlots.Pass.identifier_binder
#print axioms RustM4.ParserRoom.PatternSlots.Pass.impossible
#print axioms RustM4.ParserRoom.PatternSlots.Pass.initial_star
#print axioms RustM4.ParserRoom.PatternSlots.Pass.junk
#print axioms RustM4.ParserRoom.PatternSlots.Pass.level
#print axioms RustM4.ParserRoom.PatternSlots.Pass.missing
#print axioms RustM4.ParserRoom.PatternSlots.Pass.more
#print axioms RustM4.ParserRoom.PatternSlots.Pass.more_targets
#print axioms RustM4.ParserRoom.PatternSlots.Pass.named
#print axioms RustM4.ParserRoom.PatternSlots.Pass.negate
#print axioms RustM4.ParserRoom.PatternSlots.Pass.negative
#print axioms RustM4.ParserRoom.PatternSlots.Pass.newSlot
#print axioms RustM4.ParserRoom.PatternSlots.Pass.normalize_open
#print axioms RustM4.ParserRoom.PatternSlots.Pass.number
#print axioms RustM4.ParserRoom.PatternSlots.Pass.numeral
#print axioms RustM4.ParserRoom.PatternSlots.Pass.onTree
#print axioms RustM4.ParserRoom.PatternSlots.Pass.open_error
#print axioms RustM4.ParserRoom.PatternSlots.Pass.open_target
#print axioms RustM4.ParserRoom.PatternSlots.Pass.operand
#print axioms RustM4.ParserRoom.PatternSlots.Pass.operators
#print axioms RustM4.ParserRoom.PatternSlots.Pass.output_body
#print axioms RustM4.ParserRoom.PatternSlots.Pass.output_marker
#print axioms RustM4.ParserRoom.PatternSlots.Pass.pattern
#print axioms RustM4.ParserRoom.PatternSlots.Pass.pattern_item
#print axioms RustM4.ParserRoom.PatternSlots.Pass.pattern_vector
#print axioms RustM4.ParserRoom.PatternSlots.Pass.placeholder
#print axioms RustM4.ParserRoom.PatternSlots.Pass.plan
#print axioms RustM4.ParserRoom.PatternSlots.Pass.postfix_spread
#print axioms RustM4.ParserRoom.PatternSlots.Pass.postfix_step
#print axioms RustM4.ParserRoom.PatternSlots.Pass.power
#print axioms RustM4.ParserRoom.PatternSlots.Pass.prefix_not
#print axioms RustM4.ParserRoom.PatternSlots.Pass.primary
#print axioms RustM4.ParserRoom.PatternSlots.Pass.property
#print axioms RustM4.ParserRoom.PatternSlots.Pass.push_pattern
#print axioms RustM4.ParserRoom.PatternSlots.Pass.rebind_pattern
#print axioms RustM4.ParserRoom.PatternSlots.Pass.recover_operand
#print axioms RustM4.ParserRoom.PatternSlots.Pass.recover_targets
#print axioms RustM4.ParserRoom.PatternSlots.Pass.reference
#print axioms RustM4.ParserRoom.PatternSlots.Pass.reject_grace
#print axioms RustM4.ParserRoom.PatternSlots.Pass.reserved_literal
#print axioms RustM4.ParserRoom.PatternSlots.Pass.retired
#print axioms RustM4.ParserRoom.PatternSlots.Pass.row
#print axioms RustM4.ParserRoom.PatternSlots.Pass.scope
#print axioms RustM4.ParserRoom.PatternSlots.Pass.sequence
#print axioms RustM4.ParserRoom.PatternSlots.Pass.signature
#print axioms RustM4.ParserRoom.PatternSlots.Pass.tildes
#print axioms RustM4.ParserRoom.PatternSlots.Pass.unary
#print axioms RustM4.ParserRoom.PatternSlots.Pass.unexpected
#print axioms RustM4.ParserRoom.PatternSlots.Pass.ungrace
#print axioms RustM4.ParserRoom.PatternSlots.Pass.yield_node
#print axioms RustM4.ParserRoom.PatternSlots.Saved.later
#print axioms RustM4.ParserRoom.PatternSlots.StackOk.later
#print axioms RustM4.ParserRoom.PatternSlots.StackOk.pop
#print axioms RustM4.ParserRoom.PatternSlots.StackOk.push
#print axioms RustM4.ParserRoom.PatternSlots.append
#print axioms RustM4.ParserRoom.PatternSlots.bodies
#print axioms RustM4.ParserRoom.PatternSlots.body
#print axioms RustM4.ParserRoom.PatternSlots.bundle
#print axioms RustM4.ParserRoom.PatternSlots.chain
#print axioms RustM4.ParserRoom.PatternSlots.emit
#print axioms RustM4.ParserRoom.PatternSlots.extend
#print axioms RustM4.ParserRoom.PatternSlots.group
#print axioms RustM4.ParserRoom.PatternSlots.link
#print axioms RustM4.ParserRoom.PatternSlots.parameters
#print axioms RustM4.ParserRoom.PatternSlots.parsed
#print axioms RustM4.ParserRoom.PatternSlots.push_expr
#print axioms RustM4.ParserRoom.PatternSlots.put
#print axioms RustM4.ParserRoom.PatternSlots.reached
#print axioms RustM4.ParserRoom.PatternSlots.rebind
#print axioms RustM4.Configured.Absent.Additions.same
#print axioms RustM4.Configured.Absent.Additions.trans
#print axioms RustM4.Configured.Absent.Available.checked
#print axioms RustM4.Configured.Absent.Projection.later
#print axioms RustM4.Configured.Absent.Routed.inserted
#print axioms RustM4.Configured.Absent.Routed.names
#print axioms RustM4.Configured.Absent.Routed.raise
#print axioms RustM4.Configured.Absent.Routed.refl
#print axioms RustM4.Configured.Absent.Routed.single
#print axioms RustM4.Configured.Absent.Routed.trans
#print axioms RustM4.Configured.Absent.assembled
#print axioms RustM4.Configured.Absent.available
#print axioms RustM4.Configured.Absent.data
#print axioms RustM4.Configured.Absent.installed_data
#print axioms RustM4.Configured.Absent.source_check
#print axioms RustM4.SourceImage.Preserved.retains
#print axioms RustM4.SourceImage.Sections.body
#print axioms RustM4.SourceImage.Sections.edges
#print axioms RustM4.SourceImage.Sections.operand
#print axioms RustM4.SourceImage.Sections.pattern
#print axioms RustM4.SourceImage.Sections.preserved
#print axioms RustM4.SourceImage.Sections.row
#print axioms RustM4.SourceImage.Sections.term
#print axioms RustM4.SourceImage.across
#print axioms RustM4.SourceImage.on_section
#print axioms RustM4.SourceImage.original_sections
#print axioms RustM4.SourceImage.spelling
#print axioms RustM4.SourceImage.translated
#print axioms RustM4.ParserRoom.Operands.Change.delimited
#print axioms RustM4.ParserRoom.Operands.Change.refl
#print axioms RustM4.ParserRoom.Operands.Change.same
#print axioms RustM4.ParserRoom.Operands.Change.saved
#print axioms RustM4.ParserRoom.Operands.Change.supply
#print axioms RustM4.ParserRoom.Operands.Change.trans
#print axioms RustM4.ParserRoom.Operands.Children.later
#print axioms RustM4.ParserRoom.Operands.Inside.later
#print axioms RustM4.ParserRoom.Operands.Pass.Moves.refl
#print axioms RustM4.ParserRoom.Operands.Pass.Moves.trans
#print axioms RustM4.ParserRoom.Operands.Pass.add_targets
#print axioms RustM4.ParserRoom.Operands.Pass.assignment
#print axioms RustM4.ParserRoom.Operands.Pass.assignment_target
#print axioms RustM4.ParserRoom.Operands.Pass.atom
#print axioms RustM4.ParserRoom.Operands.Pass.begin_block
#print axioms RustM4.ParserRoom.Operands.Pass.begin_group
#print axioms RustM4.ParserRoom.Operands.Pass.begin_head
#print axioms RustM4.ParserRoom.Operands.Pass.begin_open
#print axioms RustM4.ParserRoom.Operands.Pass.bind_name
#print axioms RustM4.ParserRoom.Operands.Pass.check_arities
#print axioms RustM4.ParserRoom.Operands.Pass.check_target
#print axioms RustM4.ParserRoom.Operands.Pass.checked_targets
#print axioms RustM4.ParserRoom.Operands.Pass.close_pattern
#print axioms RustM4.ParserRoom.Operands.Pass.collecting
#print axioms RustM4.ParserRoom.Operands.Pass.complete_group
#print axioms RustM4.ParserRoom.Operands.Pass.complete_groups
#print axioms RustM4.ParserRoom.Operands.Pass.consume
#print axioms RustM4.ParserRoom.Operands.Pass.copied_targets
#print axioms RustM4.ParserRoom.Operands.Pass.declare
#print axioms RustM4.ParserRoom.Operands.Pass.discard
#print axioms RustM4.ParserRoom.Operands.Pass.family_ref
#print axioms RustM4.ParserRoom.Operands.Pass.find_family
#print axioms RustM4.ParserRoom.Operands.Pass.finish
#print axioms RustM4.ParserRoom.Operands.Pass.finish_assignment
#print axioms RustM4.ParserRoom.Operands.Pass.finish_clause
#print axioms RustM4.ParserRoom.Operands.Pass.finish_head
#print axioms RustM4.ParserRoom.Operands.Pass.graced
#print axioms RustM4.ParserRoom.Operands.Pass.hole
#print axioms RustM4.ParserRoom.Operands.Pass.identifier_binder
#print axioms RustM4.ParserRoom.Operands.Pass.impossible
#print axioms RustM4.ParserRoom.Operands.Pass.keep
#print axioms RustM4.ParserRoom.Operands.Pass.list
#print axioms RustM4.ParserRoom.Operands.Pass.missing
#print axioms RustM4.ParserRoom.Operands.Pass.more_targets
#print axioms RustM4.ParserRoom.Operands.Pass.named
#print axioms RustM4.ParserRoom.Operands.Pass.negative
#print axioms RustM4.ParserRoom.Operands.Pass.newSlot
#print axioms RustM4.ParserRoom.Operands.Pass.normalize_open
#print axioms RustM4.ParserRoom.Operands.Pass.onTree
#print axioms RustM4.ParserRoom.Operands.Pass.open_error
#print axioms RustM4.ParserRoom.Operands.Pass.open_target
#print axioms RustM4.ParserRoom.Operands.Pass.output_body
#print axioms RustM4.ParserRoom.Operands.Pass.output_marker
#print axioms RustM4.ParserRoom.Operands.Pass.pattern
#print axioms RustM4.ParserRoom.Operands.Pass.pattern_item
#print axioms RustM4.ParserRoom.Operands.Pass.pattern_vector
#print axioms RustM4.ParserRoom.Operands.Pass.patterns
#print axioms RustM4.ParserRoom.Operands.Pass.plan
#print axioms RustM4.ParserRoom.Operands.Pass.property
#print axioms RustM4.ParserRoom.Operands.Pass.push_pattern
#print axioms RustM4.ParserRoom.Operands.Pass.rebind
#print axioms RustM4.ParserRoom.Operands.Pass.rebind_pattern
#print axioms RustM4.ParserRoom.Operands.Pass.recover_targets
#print axioms RustM4.ParserRoom.Operands.Pass.reserved_literal
#print axioms RustM4.ParserRoom.Operands.Pass.row
#print axioms RustM4.ParserRoom.Operands.Pass.scope
#print axioms RustM4.ParserRoom.Operands.Pass.sequence
#print axioms RustM4.ParserRoom.Operands.Pass.signature
#print axioms RustM4.ParserRoom.Operands.Pass.ungrace
#print axioms RustM4.ParserRoom.Operands.Pass.update_group
#print axioms RustM4.ParserRoom.Operands.State.move
#print axioms RustM4.ParserRoom.Operands.State.pop
#print axioms RustM4.ParserRoom.Operands.State.push
#print axioms RustM4.ParserRoom.Operands.State.store
#print axioms RustM4.ParserRoom.Operands.allocate
#print axioms RustM4.ParserRoom.Operands.arguments
#print axioms RustM4.ParserRoom.Operands.begin_expression
#print axioms RustM4.ParserRoom.Operands.binary
#print axioms RustM4.ParserRoom.Operands.bodies
#print axioms RustM4.ParserRoom.Operands.body
#print axioms RustM4.ParserRoom.Operands.brackets
#print axioms RustM4.ParserRoom.Operands.bundle
#print axioms RustM4.ParserRoom.Operands.call_result
#print axioms RustM4.ParserRoom.Operands.chain
#print axioms RustM4.ParserRoom.Operands.chained
#print axioms RustM4.ParserRoom.Operands.close_body
#print axioms RustM4.ParserRoom.Operands.close_brackets
#print axioms RustM4.ParserRoom.Operands.compare
#print axioms RustM4.ParserRoom.Operands.delimited
#print axioms RustM4.ParserRoom.Operands.discard
#print axioms RustM4.ParserRoom.Operands.done
#print axioms RustM4.ParserRoom.Operands.dot
#print axioms RustM4.ParserRoom.Operands.dot_name
#print axioms RustM4.ParserRoom.Operands.emitted
#print axioms RustM4.ParserRoom.Operands.expr
#print axioms RustM4.ParserRoom.Operands.expressions
#print axioms RustM4.ParserRoom.Operands.extend
#print axioms RustM4.ParserRoom.Operands.group
#print axioms RustM4.ParserRoom.Operands.identifier
#print axioms RustM4.ParserRoom.Operands.impossible
#print axioms RustM4.ParserRoom.Operands.initial_star
#print axioms RustM4.ParserRoom.Operands.item
#print axioms RustM4.ParserRoom.Operands.junk
#print axioms RustM4.ParserRoom.Operands.last
#print axioms RustM4.ParserRoom.Operands.level
#print axioms RustM4.ParserRoom.Operands.link
#print axioms RustM4.ParserRoom.Operands.more
#print axioms RustM4.ParserRoom.Operands.negate
#print axioms RustM4.ParserRoom.Operands.operand
#print axioms RustM4.ParserRoom.Operands.operators
#print axioms RustM4.ParserRoom.Operands.parsed
#print axioms RustM4.ParserRoom.Operands.placeholder
#print axioms RustM4.ParserRoom.Operands.postfix_step
#print axioms RustM4.ParserRoom.Operands.power
#print axioms RustM4.ParserRoom.Operands.prefix_not
#print axioms RustM4.ParserRoom.Operands.primary
#print axioms RustM4.ParserRoom.Operands.pushed
#print axioms RustM4.ParserRoom.Operands.put
#print axioms RustM4.ParserRoom.Operands.reached
#print axioms RustM4.ParserRoom.Operands.read
#print axioms RustM4.ParserRoom.Operands.recover_operand
#print axioms RustM4.ParserRoom.Operands.reference
#print axioms RustM4.ParserRoom.Operands.reject_grace
#print axioms RustM4.ParserRoom.Operands.retired
#print axioms RustM4.ParserRoom.Operands.schedule
#print axioms RustM4.ParserRoom.Operands.scope
#print axioms RustM4.ParserRoom.Operands.sequence
#print axioms RustM4.ParserRoom.Operands.spread
#print axioms RustM4.ParserRoom.Operands.strip
#print axioms RustM4.ParserRoom.Operands.text
#print axioms RustM4.ParserRoom.Operands.tildes
#print axioms RustM4.ParserRoom.Operands.unary
#print axioms RustM4.ParserRoom.Operands.unexpected
#print axioms RustM4.ParserRoom.Operands.yield_node
#print axioms RustM4.Configured.Absent.Growth.assignment
#print axioms RustM4.Configured.Absent.Growth.builtins
#print axioms RustM4.Configured.Absent.Growth.declared
#print axioms RustM4.Configured.Absent.Growth.family
#print axioms RustM4.Configured.Absent.Growth.fields
#print axioms RustM4.Configured.Absent.Growth.fresh
#print axioms RustM4.Configured.Absent.Growth.functions
#print axioms RustM4.Configured.Absent.Growth.inserted
#print axioms RustM4.Configured.Absent.Growth.install
#print axioms RustM4.Configured.Absent.Growth.member
#print axioms RustM4.Configured.Absent.Growth.names
#print axioms RustM4.Configured.Absent.Growth.native
#print axioms RustM4.Configured.Absent.Growth.operation
#print axioms RustM4.Configured.Absent.Growth.operations
#print axioms RustM4.Configured.Absent.Growth.owners
#print axioms RustM4.Configured.Absent.Growth.paired
#print axioms RustM4.Configured.Absent.Growth.raise
#print axioms RustM4.Configured.Absent.Growth.refl
#print axioms RustM4.Configured.Absent.Growth.register
#print axioms RustM4.Configured.Absent.Growth.revise
#print axioms RustM4.Configured.Absent.Growth.signature
#print axioms RustM4.Configured.Absent.Growth.single
#print axioms RustM4.Configured.Absent.Growth.trans
#print axioms RustM4.Configured.Absent.Growth.unpack
#print axioms RustM4.Configured.Absent.appended_links
#print axioms RustM4.Configured.Absent.arm_count
#print axioms RustM4.Configured.Absent.constructed
#print axioms RustM4.Configured.Absent.loaded
#print axioms RustM4.Configured.Absent.loaded_space
#print axioms RustM4.Configured.Absent.lowered_cells
#print axioms RustM4.Configured.Absent.lowered_chains
#print axioms RustM4.Configured.Absent.next_slots
#print axioms RustM4.Configured.Absent.recovered_space
#print axioms RustM4.Configured.Absent.slot_charge
#print axioms RustM4.Configured.Absent.submission_space
#print axioms RustM4.Host.Storage.Addressed.profile
#print axioms RustM4.Host.Storage.Addressed.source
#print axioms RustM4.Host.Storage.covered
#print axioms RustM4.Host.Storage.describe
#print axioms RustM4.Host.Storage.profile_weight
#print axioms RustM4.Host.Storage.size
#print axioms RustM4.Host.Storage.weight
#print axioms RustM4.Host.Storage.within
#print axioms RustM4.ParserRoom.Meter.document_cells
#print axioms RustM4.ParserRoom.Meter.length_bound
#print axioms RustM4.ParserRoom.Meter.missed_skipped
#print axioms RustM4.ParserRoom.Meter.offset_bound
#print axioms RustM4.ParserRoom.Meter.partition
#print axioms RustM4.ParserRoom.Meter.physical
#print axioms RustM4.ParserRoom.Meter.reached_length
#print axioms RustM4.ParserRoom.Meter.recovered_le
#print axioms RustM4.ParserRoom.Meter.recovery_mono
#print axioms RustM4.ParserRoom.Meter.source_cells
#print axioms RustM4.ParserRoom.Meter.tally_le
#print axioms RustM4.ParserRoom.Meter.tally_lt
#print axioms RustM4.ParserRoom.Meter.tokenless_cost
#print axioms RustM4.ParserRoom.Extent.Pass.finish_assignment
#print axioms RustM4.ParserRoom.Extent.Expr.call_result
#print axioms RustM4.ParserRoom.Extent.Expr.close_brackets
#print axioms RustM4.ParserRoom.Extent.Expr.retired
#print axioms RustM4.ParserRoom.Extent.Expr.output
#print axioms RustM4.ParserRoom.Extent.Expr.stored
#print axioms RustM4.ParserRoom.Extent.Expr.group
#print axioms RustM4.ParserRoom.Extent.Expr.close_body
#print axioms RustM4.ParserRoom.Extent.Expr.compare
#print axioms RustM4.ParserRoom.Extent.dispatch
#print axioms RustM4.ParserRoom.Extent.reached
#print axioms RustM4.ParserRoom.Extent.indices
#print axioms RustM4.ParserRoom.Extent.no_table
#print axioms RustM4.ParserRoom.Extent.parse_acquire
#print axioms RustM4.ParserRoom.Extent.size
#print axioms RustM4.ParserRoom.Extent.copy
#print axioms RustM4.ParserRoom.Extent.stock_bound
#print axioms RustM4.ParserRoom.Extent.Valid.indices
#print axioms RustM4.ParserRoom.Extent.Growth.refl
#print axioms RustM4.ParserRoom.Extent.Growth.trans
#print axioms RustM4.ParserRoom.Extent.Growth.indexed
#print axioms RustM4.ParserRoom.Extent.Change.refl
#print axioms RustM4.ParserRoom.Extent.Change.less
#print axioms RustM4.ParserRoom.Extent.Change.trans
#print axioms RustM4.ParserRoom.Extent.Pays.less
#print axioms RustM4.ParserRoom.Extent.Pays.stable
#print axioms RustM4.ParserRoom.Extent.Pays.trans
#print axioms RustM4.ParserRoom.Extent.Pays.refl
#print axioms RustM4.ParserRoom.Extent.advance
#print axioms RustM4.ParserRoom.Extent.Room.copy
#print axioms RustM4.ParserRoom.Extent.bodies
#print axioms RustM4.ParserRoom.Extent.initial
#print axioms RustM4.ParserRoom.Extent.Expr.dot
#print axioms RustM4.ParserRoom.Extent.Expr.postfix_spread
#print axioms RustM4.ParserRoom.Extent.next_bundle
#print axioms RustM4.ParserRoom.Extent.new_width
#print axioms RustM4.ParserRoom.Extent.bundle
#print axioms RustM4.ParserRoom.Extent.scratch
#print axioms RustM4.ParserRoom.Extent.Expr.expressions
#print axioms RustM4.ParserRoom.Extent.single
#print axioms RustM4.ParserRoom.Extent.single_low
#print axioms RustM4.ParserRoom.Extent.extra
#print axioms RustM4.ParserRoom.Extent.fixed
#print axioms RustM4.ParserRoom.Extent.pushed
#print axioms RustM4.ParserRoom.Extent.emit
#print axioms RustM4.ParserRoom.Extent.read
#print axioms RustM4.ParserRoom.Extent.add_node
#print axioms RustM4.ParserRoom.Extent.keep
#print axioms RustM4.ParserRoom.Extent.plan
#print axioms RustM4.ParserRoom.Extent.queue
#print axioms RustM4.ParserRoom.Extent.Pass.sequence
#print axioms RustM4.ParserRoom.Extent.Pass.discard
#print axioms RustM4.ParserRoom.Extent.Pass.expr
#print axioms RustM4.ParserRoom.Extent.Pass.body
#print axioms RustM4.ParserRoom.Extent.Pass.done
#print axioms RustM4.ParserRoom.Extent.Pass.failed
#print axioms RustM4.ParserRoom.Extent.Growth.supply
#print axioms RustM4.ParserRoom.Extent.Growth.slot
#print axioms RustM4.ParserRoom.Extent.Stored.less
#print axioms RustM4.ParserRoom.Extent.Stored.change
#print axioms RustM4.ParserRoom.Extent.Stored.slot
#print axioms RustM4.ParserRoom.Extent.Stored.pop
#print axioms RustM4.ParserRoom.Extent.Stored.push
#print axioms RustM4.ParserRoom.Extent.Pass.complete_group
#print axioms RustM4.ParserRoom.Extent.Pass.complete_groups
#print axioms RustM4.ParserRoom.Extent.Pass.rows
#print axioms RustM4.ParserRoom.Extent.Pass.find_family
#print axioms RustM4.ParserRoom.Extent.Pass.output_marker
#print axioms RustM4.ParserRoom.Extent.Pass.signature
#print axioms RustM4.ParserRoom.Extent.Pass.finish_head
#print axioms RustM4.ParserRoom.Extent.Pass.begin_head
#print axioms RustM4.ParserRoom.Extent.Pass.named
#print axioms RustM4.ParserRoom.Extent.Pass.reserved_literal
#print axioms RustM4.ParserRoom.Extent.Expr.identifier
#print axioms RustM4.ParserRoom.Extent.Expr.dot_name
#print axioms RustM4.ParserRoom.Extent.Expr.skip
#print axioms RustM4.ParserRoom.Extent.Expr.step
#print axioms RustM4.ParserRoom.Extent.Expr.impossible
#print axioms RustM4.ParserRoom.Extent.Expr.schedule
#print axioms RustM4.ParserRoom.Extent.Expr.suspend
#print axioms RustM4.ParserRoom.Extent.Expr.yielded
#print axioms RustM4.ParserRoom.Extent.Expr.build
#print axioms RustM4.ParserRoom.Extent.Expr.combine
#print axioms RustM4.ParserRoom.Extent.Expr.placeholder
#print axioms RustM4.ParserRoom.Extent.Expr.after_token
#print axioms RustM4.ParserRoom.Extent.Expr.in_scope
#print axioms RustM4.ParserRoom.Extent.Expr.level
#print axioms RustM4.ParserRoom.Extent.Expr.delimited
#print axioms RustM4.ParserRoom.Extent.Expr.brackets
#print axioms RustM4.ParserRoom.Extent.Expr.arguments
#print axioms RustM4.ParserRoom.Extent.chain
#print axioms RustM4.ParserRoom.Extent.link
#print axioms RustM4.ParserRoom.Extent.Path.open_error
#print axioms RustM4.ParserRoom.Extent.Path.ungrace
#print axioms RustM4.ParserRoom.Extent.Path.normalize_open
#print axioms RustM4.ParserRoom.Extent.Path.check_target
#print axioms RustM4.ParserRoom.Extent.Pass.string_form
#print axioms RustM4.ParserRoom.Extent.Pass.open_target
#print axioms RustM4.ParserRoom.Extent.Pass.more_targets
#print axioms RustM4.ParserRoom.Extent.Path.copied_targets
#print axioms RustM4.ParserRoom.Extent.Path.checked_targets
#print axioms RustM4.ParserRoom.Extent.Expr.junk
#print axioms RustM4.ParserRoom.Extent.Expr.unexpected
#print axioms RustM4.ParserRoom.Extent.Expr.initial_star
#print axioms RustM4.ParserRoom.Extent.Expr.recover_operand
#print axioms RustM4.ParserRoom.Extent.Expr.operand
#print axioms RustM4.ParserRoom.Extent.Expr.negate
#print axioms RustM4.ParserRoom.Extent.Expr.binary
#print axioms RustM4.ParserRoom.Extent.Expr.power
#print axioms RustM4.ParserRoom.Extent.Expr.operators
#print axioms RustM4.ParserRoom.Extent.Path.Fixed.refl
#print axioms RustM4.ParserRoom.Extent.Path.Fixed.trans
#print axioms RustM4.ParserRoom.Extent.Path.Fixed.moves
#print axioms RustM4.ParserRoom.Extent.Path.sequence
#print axioms RustM4.ParserRoom.Extent.Path.discard
#print axioms RustM4.ParserRoom.Extent.Path.finish
#print axioms RustM4.ParserRoom.Extent.Path.impossible
#print axioms RustM4.ParserRoom.Extent.Path.placed
#print axioms RustM4.ParserRoom.Extent.Pass.suffix
#print axioms RustM4.ParserRoom.Extent.Pass.bind_name
#print axioms RustM4.ParserRoom.Extent.Pass.hole
#print axioms RustM4.ParserRoom.Extent.Pass.item
#print axioms RustM4.ParserRoom.Extent.Pass.missing
#print axioms RustM4.ParserRoom.Extent.Pass.negative
#print axioms RustM4.ParserRoom.Extent.Pass.binder
#print axioms RustM4.ParserRoom.Extent.Pass.graced
#print axioms RustM4.ParserRoom.Extent.Pass.collector
#print axioms RustM4.ParserRoom.Extent.Pass.close
#print axioms RustM4.ParserRoom.Extent.Pass.atom
#print axioms RustM4.ParserRoom.Extent.Pass.patterns
#print axioms RustM4.ParserRoom.Extent.Pass.parameters
#print axioms RustM4.ParserRoom.Extent.Pass.pattern
#print axioms RustM4.ParserRoom.Extent.Pass.stable_rebind
#print axioms RustM4.ParserRoom.Extent.Pass.rebind
#print axioms RustM4.ParserRoom.Extent.Pass.schedule
#print axioms RustM4.ParserRoom.Extent.Pass.Waiting.next
#print axioms RustM4.ParserRoom.Extent.Pass.Waiting.release
#print axioms RustM4.ParserRoom.Extent.Pass.Waiting.write
#print axioms RustM4.ParserRoom.Extent.Pass.target
#print axioms RustM4.ParserRoom.Extent.Pass.new_list
#print axioms RustM4.ParserRoom.Extent.Pass.allocate
#print axioms RustM4.ParserRoom.Extent.Pass.begin_open
#print axioms RustM4.ParserRoom.Extent.Expr.postfix_step
#print axioms RustM4.ParserRoom.Extent.Expr.primary
#print axioms RustM4.ParserRoom.Extent.Pass.finish
#print axioms RustM4.ParserRoom.Extent.Pass.output_body
#print axioms RustM4.ParserRoom.Extent.Pass.property
#print axioms RustM4.ParserRoom.Extent.Pass.group_update
#print axioms RustM4.ParserRoom.Extent.Pass.remainder
#print axioms RustM4.ParserRoom.Extent.Pass.finish_clause
#print axioms RustM4.ParserRoom.Extent.put_tables
#print axioms RustM4.ParserRoom.Extent.written
#print axioms RustM4.ParserRoom.Extent.put
#print axioms RustM4.ParserRoom.Extent.Pass.recover_targets
#print axioms RustM4.ParserRoom.Extent.Pass.add_targets
#print axioms RustM4.ParserRoom.Extent.Valid.raise
#print axioms RustM4.ParserRoom.Extent.Room.done
#print axioms RustM4.ParserRoom.Extent.Room.move
#print axioms RustM4.ParserRoom.Extent.release
#print axioms RustM4.ParserRoom.Extent.Pass.combine
#print axioms RustM4.ParserRoom.Extent.Pass.close_scope
#print axioms RustM4.ParserRoom.Extent.Pass.row
#print axioms RustM4.ParserRoom.Extent.scope
#print axioms RustM4.ParserRoom.Extent.declare
#print axioms RustM4.ParserRoom.Extent.Expr.Retains.carry
#print axioms RustM4.ParserRoom.Extent.Expr.Retains.wait
#print axioms RustM4.ParserRoom.Extent.Expr.tildes
#print axioms RustM4.ParserRoom.Extent.Expr.reject_grace
#print axioms RustM4.ParserRoom.Extent.Expr.Named.active
#print axioms RustM4.ParserRoom.Extent.Expr.reference
#print axioms RustM4.ParserRoom.Extent.Tail.less
#print axioms RustM4.ParserRoom.Extent.Tail.pay
#print axioms RustM4.ParserRoom.Extent.Tail.move
#print axioms RustM4.ParserRoom.Extent.Tail.push
#print axioms RustM4.ParserRoom.Extent.Tail.exit
#print axioms RustM4.ParserRoom.Extent.Tail.active
#print axioms RustM4.ParserRoom.Extent.Tail.stopped
#print axioms RustM4.ParserRoom.Extent.Start.slot
#print axioms RustM4.ParserRoom.Extent.Start.tail
#print axioms RustM4.ParserRoom.Extent.Start.pop
#print axioms RustM4.ParserRoom.Extent.Pass.assignment_target
#print axioms RustM4.ParserRoom.Extent.Pass.assignment
#print axioms RustM4.ParserRoom.Extent.Expr.nested
#print axioms RustM4.ParserRoom.Extent.Expr.prefix_not
#print axioms RustM4.ParserRoom.Extent.Expr.begin_expression
#print axioms RustM4.ParserRoom.Extent.Expr.inserted
#print axioms RustM4.ParserRoom.Extent.Expr.unary
#print axioms RustM4.ParserRoom.Extent.Expr.more
#print axioms RustM4.Configured.Absent.load
#print axioms RustM4.Configured.Absent.submission
#print axioms RustM4.Configured.Absent.Term.grow
#print axioms RustM4.Configured.Absent.inserted
#print axioms RustM4.Configured.Absent.single
#print axioms RustM4.Configured.Absent.body_step
#print axioms RustM4.Configured.Absent.Next.body
#print axioms RustM4.Configured.Absent.step
#print axioms RustM4.Configured.Absent.one_more
#print axioms RustM4.Configured.Absent.targets
#print axioms RustM4.Configured.Absent.charge
#print axioms RustM4.Configured.Absent.small
#print axioms RustM4.Configured.Absent.element
#print axioms RustM4.Configured.Absent.Next.children
#print axioms RustM4.Configured.Absent.Next.bundle
#print axioms RustM4.Configured.Absent.Next.properties
#print axioms RustM4.Configured.Absent.Next.arms
#print axioms RustM4.Configured.Absent.fresh
#print axioms RustM4.Configured.Absent.revise
#print axioms RustM4.Configured.Absent.modify_body
#print axioms RustM4.Configured.Absent.declared
#print axioms RustM4.Configured.Absent.signature
#print axioms RustM4.Configured.Absent.noted
#print axioms RustM4.Configured.Absent.decide_load
#print axioms RustM4.Configured.Absent.descend
#print axioms RustM4.Configured.Absent.loop
#print axioms RustM4.Configured.Absent.family
#print axioms RustM4.Configured.Absent.visitor_room
#print axioms RustM4.Configured.Absent.tokenless
#print axioms RustM4.Configured.Absent.returned_indices
#print axioms RustM4.Configured.Absent.closed
#print axioms RustM4.Configured.Absent.no_tokens
#print axioms RustM4.Configured.Absent.Tables.safe
#print axioms RustM4.Configured.Absent.indexed
#print axioms RustM4.Configured.Absent.install
#print axioms RustM4.Configured.Absent.installed
#print axioms RustM4.Configured.Absent.before_members
#print axioms RustM4.Configured.Absent.lowered_size
#print axioms RustM4.Configured.Absent.marked
#print axioms RustM4.Configured.Absent.Mark.exact
#print axioms RustM4.Configured.Absent.Mark.same
#print axioms RustM4.Configured.Absent.owners
#print axioms RustM4.Configured.Absent.node_step
#print axioms RustM4.Configured.Absent.Next.expression
#print axioms RustM4.Configured.Absent.assignment
#print axioms RustM4.Configured.Absent.builtins
#print axioms RustM4.Configured.Absent.functions
#print axioms RustM4.Configured.Absent.operation
#print axioms RustM4.Configured.Absent.operations
#print axioms RustM4.Configured.Absent.native
#print axioms RustM4.Configured.Absent.member
#print axioms RustM4.Configured.Absent.register
#print axioms RustM4.Configured.Absent.paired
#print axioms RustM4.Configured.Absent.flags
#print axioms RustM4.Configured.Absent.start
#print axioms RustM4.Configured.Absent.unavailable
#print axioms RustM4.Configured.Absent.Next.again
#print axioms RustM4.Configured.Absent.moves
#print axioms RustM4.Configured.Absent.lower
#print axioms RustM4.Configured.Absent.Ready.take
#print axioms RustM4.Configured.Absent.unpack
#print axioms RustM4.Configured.Absent.leaf
#print axioms RustM4.Configured.Absent.block
#print axioms RustM4.Configured.Absent.invocation
#print axioms RustM4.Configured.Absent.spare_small
#print axioms RustM4.Configured.Absent.work_pos
#print axioms RustM4.Configured.Absent.Next.rest
#print axioms RustM4.Configured.Absent.Safe.readable
#print axioms RustM4.Configured.Absent.Frame.trans
#print axioms RustM4.Configured.Absent.Frame.raise
#print axioms RustM4.Configured.Absent.Term.tables
#print axioms RustM4.Configured.Absent.Frame.same
#print axioms RustM4.Configured.Absent.Frame.names
#print axioms RustM4.ParserRoom.Journal.assignment_target_loop0
#print axioms RustM4.ParserRoom.Journal.assignment_target_loop1
#print axioms RustM4.ParserRoom.Journal.assignment_loop
#print axioms RustM4.ParserRoom.Journal.travel
#print axioms RustM4.ParserRoom.Journal.history
#print axioms RustM4.ParserRoom.Journal.Tracked.refl
#print axioms RustM4.ParserRoom.Journal.Tracked.trans
#print axioms RustM4.ParserRoom.Journal.postfix_spread_loop
#print axioms RustM4.ParserRoom.Journal.graced_pattern_loop
#print axioms RustM4.ParserRoom.Journal.collecting_loop
#print axioms RustM4.ParserRoom.Journal.initial_star_loop
#print axioms RustM4.ParserRoom.Meter.assignment
#print axioms RustM4.ParserRoom.Meter.recover_targets
#print axioms RustM4.ParserRoom.Meter.add_targets
#print axioms RustM4.ParserRoom.Meter.finish_assignment
#print axioms RustM4.ParserRoom.Meter.atom_cost
#print axioms RustM4.ParserRoom.Meter.unmoved_atom
#print axioms RustM4.ParserRoom.Meter.new_list
#print axioms RustM4.ParserRoom.Meter.begin_open
#print axioms RustM4.ParserRoom.Meter.begin_progress
#print axioms RustM4.ParserRoom.Meter.list
#print axioms RustM4.ParserRoom.Meter.prefix_not
#print axioms RustM4.ParserRoom.Meter.prefix_moves
#print axioms RustM4.ParserRoom.Meter.begin_expression
#print axioms RustM4.ParserRoom.Meter.consume
#print axioms RustM4.ParserRoom.Meter.bind_name
#print axioms RustM4.ParserRoom.Meter.hole
#print axioms RustM4.ParserRoom.Meter.pattern_item
#print axioms RustM4.ParserRoom.Meter.missing
#print axioms RustM4.ParserRoom.Meter.negative
#print axioms RustM4.ParserRoom.Meter.identifier_binder
#print axioms RustM4.ParserRoom.Meter.graced
#print axioms RustM4.ParserRoom.Meter.collecting
#print axioms RustM4.ParserRoom.Meter.close_pattern
#print axioms RustM4.ParserRoom.Meter.assignment_target
#print axioms RustM4.ParserRoom.Meter.target_moves
#print axioms RustM4.ParserRoom.Meter.bindings
#print axioms RustM4.ParserRoom.Meter.after
#print axioms RustM4.ParserRoom.Meter.strict
#print axioms RustM4.ParserRoom.Meter.tick
#print axioms RustM4.ParserRoom.Meter.still
#print axioms RustM4.ParserRoom.Meter.token_is
#print axioms RustM4.ParserRoom.Meter.token_not
#print axioms RustM4.ParserRoom.Meter.brisk_run
#print axioms RustM4.ParserRoom.Meter.keep_run
#print axioms RustM4.ParserRoom.Meter.spelling_progress
#print axioms RustM4.ParserRoom.Meter.delimited_progress
#print axioms RustM4.ParserRoom.Meter.initial_star
#print axioms RustM4.ParserRoom.Meter.finish_call
#print axioms RustM4.ParserRoom.Meter.retired
#print axioms RustM4.ParserRoom.Meter.close_brackets
#print axioms RustM4.ParserRoom.Meter.chained
#print axioms RustM4.ParserRoom.Meter.binary
#print axioms RustM4.ParserRoom.Meter.open_error
#print axioms RustM4.ParserRoom.Meter.check_target
#print axioms RustM4.ParserRoom.Meter.checked_targets
#print axioms RustM4.ParserRoom.Meter.limit
#print axioms RustM4.ParserRoom.Meter.monotone
#print axioms RustM4.ParserRoom.Meter.same_index
#print axioms RustM4.ParserRoom.Meter.aligned
#print axioms RustM4.ParserRoom.Meter.advance
#print axioms RustM4.ParserRoom.Meter.filled
#print axioms RustM4.ParserRoom.Meter.close_body
#print axioms RustM4.ParserRoom.Meter.comparison
#print axioms RustM4.SourceImage.standalone_queries
#print axioms RustM4.Access.Placement.standalone_records
#print axioms RustM4.ParserRoom.Meter.copied_targets
#print axioms RustM4.ParserRoom.Meter.covers
#print axioms RustM4.ParserRoom.Meter.Pays.refl
#print axioms RustM4.ParserRoom.Meter.Pays.trans
#print axioms RustM4.ParserRoom.Meter.Pays.raise
#print axioms RustM4.ParserRoom.Meter.Spent.refl
#print axioms RustM4.ParserRoom.Meter.Spent.trans
#print axioms RustM4.ParserRoom.Meter.Spent.raise
#print axioms RustM4.ParserRoom.Meter.Valid.tail
#print axioms RustM4.ParserRoom.Meter.charge
#print axioms RustM4.ParserRoom.Meter.Credit.high
#print axioms RustM4.ParserRoom.Meter.Credit.zero
#print axioms RustM4.ParserRoom.Meter.Start.mono
#print axioms RustM4.ParserRoom.Meter.Start.closed
#print axioms RustM4.ParserRoom.Meter.paid
#print axioms RustM4.ParserRoom.Meter.dot
#print axioms RustM4.ParserRoom.Meter.postfix_spread
#print axioms RustM4.ParserRoom.Meter.ungrace
#print axioms RustM4.ParserRoom.Meter.down
#print axioms RustM4.ParserRoom.Meter.push
#print axioms RustM4.ParserRoom.Meter.emit
#print axioms RustM4.ParserRoom.Meter.group
#print axioms RustM4.ParserRoom.Meter.parse_expression
#print axioms RustM4.ParserRoom.Meter.cons
#print axioms RustM4.ParserRoom.Meter.billing
#print axioms RustM4.ParserRoom.Meter.pay
#print axioms RustM4.ParserRoom.Meter.Balance.trans
#print axioms RustM4.ParserRoom.Meter.Balance.raise
#print axioms RustM4.ParserRoom.Meter.Balance.same
#print axioms RustM4.ParserRoom.Meter.chain
#print axioms RustM4.ParserRoom.Meter.link
#print axioms RustM4.ParserRoom.Meter.declare
#print axioms RustM4.ParserRoom.Meter.edit_groups
#print axioms RustM4.ParserRoom.Meter.Spent.flow
#print axioms RustM4.ParserRoom.Meter.Flow.refl
#print axioms RustM4.ParserRoom.Meter.Flow.trans
#print axioms RustM4.ParserRoom.Meter.Flow.raise
#print axioms RustM4.ParserRoom.Meter.Flow.plan
#print axioms RustM4.ParserRoom.Meter.expression
#print axioms RustM4.ParserRoom.Meter.plan
#print axioms RustM4.ParserRoom.Meter.schedule
#print axioms RustM4.ParserRoom.Meter.bundle
#print axioms RustM4.ParserRoom.Meter.pending
#print axioms RustM4.ParserRoom.Meter.body
#print axioms RustM4.ParserRoom.Meter.group_update
#print axioms RustM4.ParserRoom.Meter.complete_group
#print axioms RustM4.ParserRoom.Meter.complete_groups
#print axioms RustM4.ParserRoom.Meter.Edge.grow
#print axioms RustM4.ParserRoom.Meter.Ranked.read
#print axioms RustM4.ParserRoom.Meter.Protected.grow
#print axioms RustM4.ParserRoom.Meter.reserve_same
#print axioms RustM4.ParserRoom.Meter.widths
#print axioms RustM4.ParserRoom.Meter.settled
#print axioms RustM4.ParserRoom.Meter.Ranked.same
#print axioms RustM4.ParserRoom.Meter.fixed
#print axioms RustM4.ParserRoom.Meter.extension
#print axioms RustM4.ParserRoom.Meter.find_family
#print axioms RustM4.ParserRoom.Meter.output_marker
#print axioms RustM4.ParserRoom.Meter.signature
#print axioms RustM4.ParserRoom.Meter.finish_head
#print axioms RustM4.ParserRoom.Meter.begin_head
#print axioms RustM4.ParserRoom.Meter.named
#print axioms RustM4.ParserRoom.Meter.reserved_literal
#print axioms RustM4.ParserRoom.Meter.entered
#print axioms RustM4.ParserRoom.Meter.queued
#print axioms RustM4.ParserRoom.Meter.front
#print axioms RustM4.ParserRoom.Meter.Start.pass
#print axioms RustM4.ParserRoom.Meter.current_when
#print axioms RustM4.ParserRoom.Meter.more_targets
#print axioms RustM4.ParserRoom.Meter.starter
#print axioms RustM4.ParserRoom.Meter.Start.again
#print axioms RustM4.ParserRoom.Meter.past
#print axioms RustM4.ParserRoom.Meter.more
#print axioms RustM4.ParserRoom.Meter.named_progress
#print axioms RustM4.ParserRoom.Meter.Start.within
#print axioms RustM4.ParserRoom.Meter.scope
#print axioms RustM4.ParserRoom.Meter.new_body
#print axioms RustM4.ParserRoom.Meter.block
#print axioms RustM4.ParserRoom.Meter.parentheses
#print axioms RustM4.ParserRoom.Meter.delimited
#print axioms RustM4.ParserRoom.Meter.arguments
#print axioms RustM4.ParserRoom.Meter.brackets
#print axioms RustM4.ParserRoom.Meter.brackets_progress
#print axioms RustM4.ParserRoom.Meter.power
#print axioms RustM4.ParserRoom.Meter.operators
#print axioms RustM4.ParserRoom.Meter.parameters
#print axioms RustM4.ParserRoom.Meter.pattern
#print axioms RustM4.ParserRoom.Meter.rebind
#print axioms RustM4.ParserRoom.Meter.parse_pattern
#print axioms RustM4.ParserRoom.Meter.spread_progress
#print axioms RustM4.ParserRoom.Meter.call_progress
#print axioms RustM4.ParserRoom.Meter.postfix_step
#print axioms RustM4.ParserRoom.Meter.primary
#print axioms RustM4.ParserRoom.Meter.extend
#print axioms RustM4.ParserRoom.Meter.unused
#print axioms RustM4.ParserRoom.Meter.single
#print axioms RustM4.ParserRoom.Meter.extra
#print axioms RustM4.ParserRoom.Meter.Stage.finish
#print axioms RustM4.ParserRoom.Meter.Stage.other
#print axioms RustM4.ParserRoom.Meter.Stage.literal
#print axioms RustM4.ParserRoom.Meter.text_edge
#print axioms RustM4.ParserRoom.Meter.leading_star
#print axioms RustM4.ParserRoom.Meter.negation_progress
#print axioms RustM4.ParserRoom.Meter.output_body
#print axioms RustM4.ParserRoom.Meter.put_declaration
#print axioms RustM4.ParserRoom.Meter.property
#print axioms RustM4.ParserRoom.Meter.finish_clause
#print axioms RustM4.ParserRoom.Meter.put_cells
#print axioms RustM4.ParserRoom.Meter.put_valid
#print axioms RustM4.ParserRoom.Meter.put_width
#print axioms RustM4.ParserRoom.Meter.unchanged
#print axioms RustM4.ParserRoom.Meter.limited
#print axioms RustM4.ParserRoom.Meter.put
#print axioms RustM4.ParserRoom.Meter.private_put
#print axioms RustM4.ParserRoom.Meter.Ramp.bound
#print axioms RustM4.ParserRoom.Meter.Ramp.grow
#print axioms RustM4.ParserRoom.Meter.Under.upper
#print axioms RustM4.ParserRoom.Meter.first
#print axioms RustM4.ParserRoom.Meter.Ramp.price
#print axioms RustM4.ParserRoom.Meter.finish
#print axioms RustM4.ParserRoom.Meter.recover_operand
#print axioms RustM4.ParserRoom.Meter.no_fill
#print axioms RustM4.ParserRoom.Meter.recover_moves
#print axioms RustM4.ParserRoom.Meter.initial
#print axioms RustM4.ParserRoom.Meter.start_tape
#print axioms RustM4.ParserRoom.Meter.ledger
#print axioms RustM4.ParserRoom.Meter.reached
#print axioms RustM4.ParserRoom.Meter.allocated
#print axioms RustM4.ParserRoom.Meter.storage
#print axioms RustM4.ParserRoom.Meter.room
#print axioms RustM4.ParserRoom.Meter.row
#print axioms RustM4.SourceImage.allocation_room
#print axioms RustM4.SourceImage.no_table_image
#print axioms RustM4.SourceImage.inactive_image
#print axioms RustM4.ParserRoom.Meter.tildes
#print axioms RustM4.ParserRoom.Meter.reject_grace
#print axioms RustM4.ParserRoom.Meter.reference
#print axioms RustM4.ParserRoom.Meter.identifier
#print axioms RustM4.ParserRoom.Meter.dot_name
#print axioms RustM4.ParserRoom.Meter.parse_body
#print axioms RustM4.ParserRoom.Meter.actions
#print axioms RustM4.ParserRoom.Meter.parser_storage
#print axioms RustM4.ParserRoom.Meter.prelude_room
#print axioms RustM4.ParserRoom.Meter.Start.settle
#print axioms RustM4.ParserRoom.Meter.target
#print axioms RustM4.ParserRoom.Meter.continued
#print axioms RustM4.ParserRoom.Meter.Start.borrow
#print axioms RustM4.ParserRoom.Meter.Start.transfer
#print axioms RustM4.ParserRoom.Meter.Start.stop
#print axioms RustM4.ParserRoom.Meter.Start.ordinary
#print axioms RustM4.ParserRoom.Meter.unary
#print axioms RustM4.ParserRoom.Meter.unexpected
#print axioms RustM4.ParserRoom.Meter.junk
#print axioms RustM4.ParserRoom.Meter.skipped
#print axioms RustM4.ParserRoom.Meter.junk_moves
#print axioms RustM4.ParserRoom.Meter.unexpected_moves
#print axioms RustM4.ParserRoom.Meter.normalize
#print axioms RustM4.ParserRoom.Meter.operand
#print axioms RustM4.ParserRoom.Meter.node
#print axioms RustM4.ParserRoom.Meter.placeholder
#print axioms RustM4.ParserRoom.Meter.after_token
#print axioms RustM4.ParserRoom.Meter.negate
#print axioms RustM4.ParserRoom.Meter.increase
#print axioms RustM4.ParserRoom.Meter.sequence
#print axioms RustM4.ParserRoom.Meter.discard
#print axioms RustM4.ParserRoom.Meter.done
#print axioms RustM4.ParserRoom.Meter.impossible
#print axioms RustM4.ParserRoom.Meter.reserve_patterns
#print axioms RustM4.ParserRoom.Meter.reserve_rows
#print axioms RustM4.ParserRoom.Meter.append_pattern
#print axioms RustM4.ParserRoom.Meter.update_pattern
#print axioms RustM4.ParserRoom.Meter.queue
#print axioms RustM4.ParserRoom.Meter.expr
#print axioms RustM4.ParserRoom.Meter.body_step
#print axioms RustM4.ParserRoom.Uses.protected_body
#print axioms RustM4.ParserRoom.Uses.new_body
#print axioms RustM4.ParserRoom.Uses.output_body
#print axioms RustM4.ParserRoom.Uses.Ready.emit
#print axioms RustM4.ParserRoom.Uses.Done.active
#print axioms RustM4.ParserRoom.Uses.held_some
#print axioms RustM4.ParserRoom.Uses.yielded
#print axioms RustM4.ParserRoom.Uses.chained
#print axioms RustM4.ParserRoom.Uses.text
#print axioms RustM4.ParserRoom.Uses.Expr.unary_value
#print axioms RustM4.ParserRoom.Uses.Expr.negate
#print axioms RustM4.ParserRoom.Uses.Expr.recovered
#print axioms RustM4.ParserRoom.Uses.Expr.binary
#print axioms RustM4.ParserRoom.Uses.actions
#print axioms RustM4.ParserRoom.Uses.separate
#print axioms RustM4.ParserRoom.Uses.storage
#print axioms RustM4.ParserRoom.Uses.complete_call
#print axioms RustM4.ParserRoom.Uses.close_brackets
#print axioms RustM4.ParserRoom.Uses.one_argument
#print axioms RustM4.ParserRoom.Uses.close_body
#print axioms RustM4.ParserRoom.Uses.Expr.comparison
#print axioms RustM4.ParserRoom.Uses.Safe.delimiter
#print axioms RustM4.ParserRoom.Uses.Pass.bodies
#print axioms RustM4.ParserRoom.Uses.Expr.dot
#print axioms RustM4.ParserRoom.Uses.Expr.postfix_spread
#print axioms RustM4.ParserRoom.Uses.Expr.retired
#print axioms RustM4.ParserRoom.Uses.Expr.expressions
#print axioms RustM4.ParserRoom.Uses.Pass.Moves.refl
#print axioms RustM4.ParserRoom.Uses.Pass.Moves.trans
#print axioms RustM4.ParserRoom.Uses.Pass.keep
#print axioms RustM4.ParserRoom.Uses.Pass.sequence
#print axioms RustM4.ParserRoom.Uses.Pass.discard
#print axioms RustM4.ParserRoom.Uses.Pass.finish
#print axioms RustM4.ParserRoom.Uses.Pass.impossible
#print axioms RustM4.ParserRoom.Uses.Pass.onTree
#print axioms RustM4.ParserRoom.Uses.Pass.rows
#print axioms RustM4.ParserRoom.Uses.Pass.allocated
#print axioms RustM4.ParserRoom.Uses.Pass.expr
#print axioms RustM4.ParserRoom.Uses.Pass.plan
#print axioms RustM4.ParserRoom.Uses.Pass.scope
#print axioms RustM4.ParserRoom.Uses.Pass.begin_block
#print axioms RustM4.ParserRoom.Uses.Pass.begin_group
#print axioms RustM4.ParserRoom.Uses.new_limits
#print axioms RustM4.ParserRoom.Uses.bundle_tables
#print axioms RustM4.ParserRoom.Uses.Safe.fresh
#print axioms RustM4.ParserRoom.Uses.Tail.fresh
#print axioms RustM4.ParserRoom.Uses.complete_group
#print axioms RustM4.ParserRoom.Uses.complete_groups
#print axioms RustM4.ParserRoom.Uses.Pass.find_family
#print axioms RustM4.ParserRoom.Uses.Pass.start_rows
#print axioms RustM4.ParserRoom.Uses.Pass.reserve
#print axioms RustM4.ParserRoom.Uses.Pass.output_marker
#print axioms RustM4.ParserRoom.Uses.Pass.signature
#print axioms RustM4.ParserRoom.Uses.Pass.finish_head
#print axioms RustM4.ParserRoom.Uses.Pass.begin_head
#print axioms RustM4.ParserRoom.Uses.Pass.named
#print axioms RustM4.ParserRoom.Uses.Pass.reserved_literal
#print axioms RustM4.ParserRoom.Uses.Expr.identifier
#print axioms RustM4.ParserRoom.Uses.Expr.Term.input
#print axioms RustM4.ParserRoom.Uses.Expr.dot_name
#print axioms RustM4.ParserRoom.Uses.Expr.stopped
#print axioms RustM4.ParserRoom.Uses.Expr.skip
#print axioms RustM4.ParserRoom.Uses.Expr.impossible
#print axioms RustM4.ParserRoom.Uses.Expr.schedule
#print axioms RustM4.ParserRoom.Uses.Expr.suspend
#print axioms RustM4.ParserRoom.Uses.Expr.plain
#print axioms RustM4.ParserRoom.Uses.Expr.placeholder
#print axioms RustM4.ParserRoom.Uses.Expr.after_token
#print axioms RustM4.ParserRoom.Uses.Expr.level
#print axioms RustM4.ParserRoom.Uses.Expr.delimited
#print axioms RustM4.ParserRoom.Uses.Expr.brackets
#print axioms RustM4.ParserRoom.Uses.Expr.arguments
#print axioms RustM4.ParserRoom.Uses.property
#print axioms RustM4.ParserRoom.Uses.finish_clause
#print axioms RustM4.ParserRoom.Uses.Pass.atom
#print axioms RustM4.ParserRoom.Uses.Pass.patterns
#print axioms RustM4.ParserRoom.Uses.Pass.open_error
#print axioms RustM4.ParserRoom.Uses.Pass.check_target
#print axioms RustM4.ParserRoom.Uses.Pass.checked_targets
#print axioms RustM4.ParserRoom.Uses.Open.copied_targets
#print axioms RustM4.ParserRoom.Uses.Pass.target
#print axioms RustM4.ParserRoom.Uses.Pass.begin_open
#print axioms RustM4.ParserRoom.Uses.Pass.open_target
#print axioms RustM4.ParserRoom.Uses.Pass.more_targets
#print axioms RustM4.ParserRoom.Uses.Open.notice
#print axioms RustM4.ParserRoom.Uses.Open.ungrace
#print axioms RustM4.ParserRoom.Uses.Open.to_root
#print axioms RustM4.ParserRoom.Uses.Open.normalize_open
#print axioms RustM4.ParserRoom.Uses.Expr.junk
#print axioms RustM4.ParserRoom.Uses.Expr.unexpected
#print axioms RustM4.ParserRoom.Uses.Expr.initial_star
#print axioms RustM4.ParserRoom.Uses.Expr.recover_operand
#print axioms RustM4.ParserRoom.Uses.Expr.power
#print axioms RustM4.ParserRoom.Uses.Expr.operators
#print axioms RustM4.ParserRoom.Uses.Pass.pattern_vector
#print axioms RustM4.ParserRoom.Uses.Pass.push_pattern
#print axioms RustM4.ParserRoom.Uses.Pass.rebind
#print axioms RustM4.ParserRoom.Uses.Pass.rebind_pattern
#print axioms RustM4.ParserRoom.Uses.Pass.schedule
#print axioms RustM4.ParserRoom.Uses.Pass.consume
#print axioms RustM4.ParserRoom.Uses.Pass.bind_name
#print axioms RustM4.ParserRoom.Uses.Pass.hole
#print axioms RustM4.ParserRoom.Uses.Pass.pattern_item
#print axioms RustM4.ParserRoom.Uses.Pass.missing
#print axioms RustM4.ParserRoom.Uses.Pass.negative
#print axioms RustM4.ParserRoom.Uses.Pass.identifier_binder
#print axioms RustM4.ParserRoom.Uses.Pass.graced
#print axioms RustM4.ParserRoom.Uses.Pass.collecting
#print axioms RustM4.ParserRoom.Uses.Pass.close_pattern
#print axioms RustM4.ParserRoom.Uses.Quiet.refl
#print axioms RustM4.ParserRoom.Uses.Quiet.trans
#print axioms RustM4.ParserRoom.Uses.Quiet.same
#print axioms RustM4.ParserRoom.Uses.Quiet.no_body
#print axioms RustM4.ParserRoom.Uses.unheaded
#print axioms RustM4.ParserRoom.Uses.classified
#print axioms RustM4.ParserRoom.Uses.Expr.Term.postfix
#print axioms RustM4.ParserRoom.Uses.Expr.postfix_step
#print axioms RustM4.ParserRoom.Uses.Expr.primary
#print axioms RustM4.ParserRoom.Uses.Safe.publish
#print axioms RustM4.ParserRoom.Uses.declaration
#print axioms RustM4.ParserRoom.Uses.mutation
#print axioms RustM4.ParserRoom.Uses.Pass.finish_assignment
#print axioms RustM4.ParserRoom.Uses.Pass.recover_targets
#print axioms RustM4.ParserRoom.Uses.Pass.add_targets
#print axioms RustM4.ParserRoom.Uses.Pass.close_scope
#print axioms RustM4.ParserRoom.Uses.Pass.row
#print axioms RustM4.ParserRoom.Uses.Tail.expr
#print axioms RustM4.ParserRoom.Uses.Carry.expr
#print axioms RustM4.ParserRoom.Uses.Tail.plan
#print axioms RustM4.ParserRoom.Uses.Tail.list
#print axioms RustM4.ParserRoom.Uses.Expr.Retains.carry
#print axioms RustM4.ParserRoom.Uses.Expr.Retains.wait
#print axioms RustM4.ParserRoom.Uses.Expr.tildes
#print axioms RustM4.ParserRoom.Uses.Expr.reject_grace
#print axioms RustM4.ParserRoom.Uses.Expr.Retains.term
#print axioms RustM4.ParserRoom.Uses.Expr.Named.active
#print axioms RustM4.ParserRoom.Uses.Expr.Named.term
#print axioms RustM4.ParserRoom.Uses.Expr.reference
#print axioms RustM4.ParserRoom.Uses.Tail.push
#print axioms RustM4.ParserRoom.Uses.Tail.exit
#print axioms RustM4.ParserRoom.Uses.Carry.push
#print axioms RustM4.ParserRoom.Uses.current
#print axioms RustM4.ParserRoom.Uses.Start.last
#print axioms RustM4.ParserRoom.Uses.Start.consume
#print axioms RustM4.ParserRoom.Uses.one_stack
#print axioms RustM4.ParserRoom.Uses.Start.tail
#print axioms RustM4.ParserRoom.Uses.Start.carry
#print axioms RustM4.ParserRoom.Uses.Tail.move
#print axioms RustM4.ParserRoom.Uses.Tail.active
#print axioms RustM4.ParserRoom.Uses.Carry.active
#print axioms RustM4.ParserRoom.Uses.Carry.tail
#print axioms RustM4.ParserRoom.Uses.Pass.assignment_target
#print axioms RustM4.ParserRoom.Uses.Pass.assignment
#print axioms RustM4.ParserRoom.Uses.Expr.take
#print axioms RustM4.ParserRoom.Uses.Expr.strip
#print axioms RustM4.ParserRoom.Uses.Expr.operand
#print axioms RustM4.ParserRoom.Uses.Expr.last_result
#print axioms RustM4.ParserRoom.Uses.Expr.last_of_result
#print axioms RustM4.ParserRoom.Uses.Expr.last_push
#print axioms RustM4.ParserRoom.Uses.initial
#print axioms RustM4.ParserRoom.Uses.Active.stack
#print axioms RustM4.ParserRoom.Uses.dispatch
#print axioms RustM4.ParserRoom.Uses.clean_uses
#print axioms RustM4.ParserRoom.Uses.Expr.nested
#print axioms RustM4.ParserRoom.Uses.Expr.prefix_not
#print axioms RustM4.ParserRoom.Uses.Expr.begin_expression
#print axioms RustM4.ParserRoom.Uses.Expr.inserted
#print axioms RustM4.ParserRoom.Uses.Expr.unary
#print axioms RustM4.ParserRoom.Uses.Expr.more
#print axioms RustM4.ParserRoom.Journal.assignment_target
#print axioms RustM4.ParserRoom.Journal.assignment
#print axioms RustM4.ParserRoom.Journal.read_row
#print axioms RustM4.ParserRoom.Journal.parse_body
#print axioms RustM4.ParserRoom.Journal.chained
#print axioms RustM4.ParserRoom.Journal.complete_call
#print axioms RustM4.ParserRoom.Journal.close_body
#print axioms RustM4.ParserRoom.Journal.close_brackets
#print axioms RustM4.ParserRoom.Journal.retired
#print axioms RustM4.ParserRoom.Journal.reject_grace
#print axioms RustM4.ParserRoom.Journal.dot_name
#print axioms RustM4.ParserRoom.Journal.supply_args
#print axioms RustM4.ParserRoom.Journal.dot
#print axioms RustM4.ParserRoom.Journal.advance
#print axioms RustM4.ParserRoom.Journal.stand_in
#print axioms RustM4.ParserRoom.Journal.here
#print axioms RustM4.ParserRoom.Journal.own
#print axioms RustM4.ParserRoom.Journal.skipped
#print axioms RustM4.ParserRoom.Journal.dispatch
#print axioms RustM4.ParserRoom.Journal.reached
#print axioms RustM4.ParserRoom.Journal.each
#print axioms RustM4.ParserRoom.Journal.flight
#print axioms RustM4.ParserRoom.Journal.finished
#print axioms RustM4.ParserRoom.Journal.Preserved.refl
#print axioms RustM4.ParserRoom.Journal.Preserved.trans
#print axioms RustM4.ParserRoom.Journal.Preserved.clean
#print axioms RustM4.ParserRoom.Journal.bind
#print axioms RustM4.ParserRoom.Journal.skip
#print axioms RustM4.ParserRoom.Journal.done
#print axioms RustM4.ParserRoom.Journal.impossible
#print axioms RustM4.ParserRoom.Journal.begin_open
#print axioms RustM4.ParserRoom.Journal.check_arities
#print axioms RustM4.ParserRoom.Journal.complete_group
#print axioms RustM4.ParserRoom.Journal.complete_groups
#print axioms RustM4.ParserRoom.Journal.finish_clause
#print axioms RustM4.ParserRoom.Journal.signature
#print axioms RustM4.ParserRoom.Journal.find_family
#print axioms RustM4.ParserRoom.Journal.finish_head
#print axioms RustM4.ParserRoom.Journal.add_targets
#print axioms RustM4.ParserRoom.Journal.recover_targets
#print axioms RustM4.ParserRoom.Journal.finish_assignment
#print axioms RustM4.ParserRoom.Journal.more_targets
#print axioms RustM4.ParserRoom.Journal.open_target
#print axioms RustM4.ParserRoom.Journal.output_body
#print axioms RustM4.ParserRoom.Journal.store_property
#print axioms RustM4.ParserRoom.Journal.output_marker
#print axioms RustM4.ParserRoom.Journal.begin_head
#print axioms RustM4.ParserRoom.Journal.named
#print axioms RustM4.ParserRoom.Journal.reserved_literal
#print axioms RustM4.ParserRoom.Journal.open_error
#print axioms RustM4.ParserRoom.Journal.check_target
#print axioms RustM4.ParserRoom.Journal.ungrace
#print axioms RustM4.ParserRoom.Journal.normalize_open
#print axioms RustM4.ParserRoom.Journal.plan
#print axioms RustM4.ParserRoom.Journal.new_scope
#print axioms RustM4.ParserRoom.Journal.start_parentheses
#print axioms RustM4.ParserRoom.Journal.start_block
#print axioms RustM4.ParserRoom.Journal.delimited
#print axioms RustM4.ParserRoom.Journal.brackets
#print axioms RustM4.ParserRoom.Journal.prefix_not
#print axioms RustM4.ParserRoom.Journal.primary
#print axioms RustM4.ParserRoom.Journal.postfix_spread
#print axioms RustM4.ParserRoom.Journal.after_operand
#print axioms RustM4.ParserRoom.Journal.power
#print axioms RustM4.ParserRoom.Journal.operand
#print axioms RustM4.ParserRoom.Journal.negate
#print axioms RustM4.ParserRoom.Journal.level_step
#print axioms RustM4.ParserRoom.Journal.unary
#print axioms RustM4.ParserRoom.Journal.compare_next
#print axioms RustM4.ParserRoom.Journal.combine
#print axioms RustM4.ParserRoom.Journal.next_operator
#print axioms RustM4.ParserRoom.Journal.begin_expression
#print axioms RustM4.ParserRoom.Journal.more_items
#print axioms RustM4.ParserRoom.Journal.parse_expression
#print axioms RustM4.ParserRoom.Journal.hole
#print axioms RustM4.ParserRoom.Journal.missing_pattern
#print axioms RustM4.ParserRoom.Journal.consume_postfix
#print axioms RustM4.ParserRoom.Journal.pattern_binding
#print axioms RustM4.ParserRoom.Journal.schedule_pattern
#print axioms RustM4.ParserRoom.Journal.identifier_pattern
#print axioms RustM4.ParserRoom.Journal.negative_pattern
#print axioms RustM4.ParserRoom.Journal.graced_pattern
#print axioms RustM4.ParserRoom.Journal.collecting
#print axioms RustM4.ParserRoom.Journal.pattern_item
#print axioms RustM4.ParserRoom.Journal.atom
#print axioms RustM4.ParserRoom.Journal.pattern_close
#print axioms RustM4.ParserRoom.Journal.parse_pattern
#print axioms RustM4.ParserRoom.Journal.binding
#print axioms RustM4.ParserRoom.Journal.expect
#print axioms RustM4.ParserRoom.Journal.unseparated
#print axioms RustM4.ParserRoom.Journal.enter
#print axioms RustM4.ParserRoom.Journal.begin_reader
#print axioms RustM4.ParserRoom.Journal.leave
#print axioms RustM4.ParserRoom.Journal.finish
#print axioms RustM4.ParserRoom.Journal.reject_chain
#print axioms RustM4.ParserRoom.Journal.increment
#print axioms RustM4.ParserRoom.Journal.counted
#print axioms RustM4.ParserRoom.Journal.error
#print axioms RustM4.ParserRoom.Journal.refused
#print axioms RustM4.ParserRoom.Journal.warn
#print axioms RustM4.ParserRoom.Journal.expr
#print axioms RustM4.ParserRoom.Journal.reference
#print axioms RustM4.ParserRoom.Journal.tildes
#print axioms RustM4.ParserRoom.Journal.yield_node
#print axioms RustM4.ParserRoom.Journal.placeholder
#print axioms RustM4.ParserRoom.Journal.spelling
#print axioms RustM4.ParserRoom.Journal.junk
#print axioms RustM4.ParserRoom.Journal.initial_star
#print axioms RustM4.ParserRoom.Journal.unexpected
#print axioms RustM4.ParserRoom.Journal.after_token
#print axioms RustM4.ParserRoom.Journal.recover_operand
#print axioms RustM4.ParserRoom.Journal.final_state
#print axioms RustM4.ParserRoom.Journal.clean_parse
#print axioms RustM4.ParserRoom.Uses.Space.item
#print axioms RustM4.ParserRoom.Uses.Safe.copy
#print axioms RustM4.ParserRoom.Uses.pushed_direct
#print axioms RustM4.ParserRoom.Uses.Safe.result
#print axioms RustM4.ParserRoom.Uses.Safe.emit
#print axioms RustM4.ParserRoom.Uses.Safe.ordinary
#print axioms RustM4.ParserRoom.Uses.Space.low
#print axioms RustM4.ParserRoom.Uses.extended
#print axioms RustM4.ParserRoom.Uses.Safe.simple
#print axioms RustM4.ParserRoom.Uses.Safe.bundle
#print axioms RustM4.ParserRoom.Uses.Safe.push_expr
#print axioms RustM4.ParserRoom.Uses.published
#print axioms RustM4.ParserRoom.Uses.Published.node
#print axioms RustM4.ParserRoom.Uses.Published.bundle
#print axioms RustM4.ParserRoom.Uses.Published.body
#print axioms RustM4.ParserRoom.Uses.Published.args
#print axioms RustM4.ParserRoom.Uses.Published.children
#print axioms RustM4.ParserRoom.Uses.Intact.separate
#print axioms RustM4.ParserRoom.Uses.grouped
#print axioms RustM4.ParserRoom.Uses.Safe.chain
#print axioms RustM4.ParserRoom.Uses.Safe.link
#print axioms RustM4.ParserRoom.Uses.Move.refl
#print axioms RustM4.ParserRoom.Uses.Move.trans
#print axioms RustM4.ParserRoom.Uses.Move.args
#print axioms RustM4.ParserRoom.Uses.Move.supply
#print axioms RustM4.ParserRoom.Uses.Move.children
#print axioms RustM4.ParserRoom.Uses.Move.frame
#print axioms RustM4.ParserRoom.Uses.move_node
#print axioms RustM4.ParserRoom.Uses.move_body
#print axioms RustM4.ParserRoom.Uses.moved
#print axioms RustM4.ParserRoom.Uses.Safe.same
#print axioms RustM4.ParserRoom.Uses.Progress.trans
#print axioms RustM4.ParserRoom.Uses.Safe.update
#print axioms RustM4.ParserRoom.Uses.Safe.stack
#print axioms RustM4.ParserRoom.Uses.stationary
#print axioms RustM4.ParserRoom.Uses.Safe.add
#print axioms RustM4.ParserRoom.Uses.Safe.drop
#print axioms RustM4.ParserRoom.Uses.Safe.consume
#print axioms RustM4.ParserRoom.Uses.Safe.scope
#print axioms RustM4.ParserRoom.Uses.scope_output
#print axioms RustM4.ParserRoom.Uses.Intact.read
#print axioms RustM4.ParserRoom.Uses.Space.output
#print axioms RustM4.ParserRoom.Uses.Space.items
#print axioms RustM4.ParserRoom.Uses.Space.bound
#print axioms RustM4.ParserRoom.Uses.Safe.transfer
#print axioms RustM4.ParserRoom.Uses.Safe.pop
#print axioms RustM4.ParserRoom.Uses.Safe.held
#print axioms RustM4.ParserRoom.Uses.Safe.push
#print axioms RustM4.ParserRoom.Uses.Safe.release
#print axioms RustM4.ParserRoom.Uses.released
#print axioms RustM4.ParserRoom.Blocks.distinct
#print axioms RustM4.ParserRoom.Blocks.edits
#print axioms RustM4.ParserRoom.Blocks.declarations
#print axioms RustM4.ParserRoom.Blocks.allocation
#print axioms RustM4.ParserRoom.Blocks.storage
#print axioms RustM4.ParserRoom.Blocks.Pass.bodies
#print axioms RustM4.ParserRoom.Blocks.Expr.call_result
#print axioms RustM4.ParserRoom.Blocks.Expr.dot
#print axioms RustM4.ParserRoom.Blocks.Expr.postfix_spread
#print axioms RustM4.ParserRoom.Blocks.Expr.last_saved
#print axioms RustM4.ParserRoom.Blocks.Expr.strip
#print axioms RustM4.ParserRoom.Blocks.Expr.expressions
#print axioms RustM4.ParserRoom.Blocks.Pass.Moves.refl
#print axioms RustM4.ParserRoom.Blocks.Pass.Moves.trans
#print axioms RustM4.ParserRoom.Blocks.Pass.keep
#print axioms RustM4.ParserRoom.Blocks.Pass.sequence
#print axioms RustM4.ParserRoom.Blocks.Pass.discard
#print axioms RustM4.ParserRoom.Blocks.Pass.finish
#print axioms RustM4.ParserRoom.Blocks.Pass.impossible
#print axioms RustM4.ParserRoom.Blocks.Pass.onTree
#print axioms RustM4.ParserRoom.Blocks.Pass.newSlot
#print axioms RustM4.ParserRoom.Blocks.Pass.expr
#print axioms RustM4.ParserRoom.Blocks.Pass.plan
#print axioms RustM4.ParserRoom.Blocks.Pass.scope
#print axioms RustM4.ParserRoom.Blocks.Pass.begin_block
#print axioms RustM4.ParserRoom.Blocks.Pass.begin_group
#print axioms RustM4.ParserRoom.Blocks.Pass.find_family
#print axioms RustM4.ParserRoom.Blocks.Pass.start_rows
#print axioms RustM4.ParserRoom.Blocks.Pass.reserve
#print axioms RustM4.ParserRoom.Blocks.Pass.output_marker
#print axioms RustM4.ParserRoom.Blocks.Pass.signature
#print axioms RustM4.ParserRoom.Blocks.Pass.finish_head
#print axioms RustM4.ParserRoom.Blocks.Pass.begin_head
#print axioms RustM4.ParserRoom.Blocks.Pass.named
#print axioms RustM4.ParserRoom.Blocks.Pass.reserved_literal
#print axioms RustM4.ParserRoom.Blocks.Expr.identifier
#print axioms RustM4.ParserRoom.Blocks.Expr.dot_name
#print axioms RustM4.ParserRoom.Blocks.Expr.skip
#print axioms RustM4.ParserRoom.Blocks.Expr.step
#print axioms RustM4.ParserRoom.Blocks.Expr.impossible
#print axioms RustM4.ParserRoom.Blocks.Expr.schedule
#print axioms RustM4.ParserRoom.Blocks.Expr.suspend
#print axioms RustM4.ParserRoom.Blocks.Expr.plain
#print axioms RustM4.ParserRoom.Blocks.Expr.build
#print axioms RustM4.ParserRoom.Blocks.Expr.combine
#print axioms RustM4.ParserRoom.Blocks.Expr.placeholder
#print axioms RustM4.ParserRoom.Blocks.Expr.after_token
#print axioms RustM4.ParserRoom.Blocks.Expr.rejected
#print axioms RustM4.ParserRoom.Blocks.Expr.refused
#print axioms RustM4.ParserRoom.Blocks.Expr.level
#print axioms RustM4.ParserRoom.Blocks.Expr.delimited
#print axioms RustM4.ParserRoom.Blocks.Expr.brackets
#print axioms RustM4.ParserRoom.Blocks.Expr.arguments
#print axioms RustM4.ParserRoom.Blocks.Pass.atom
#print axioms RustM4.ParserRoom.Blocks.Pass.patterns
#print axioms RustM4.ParserRoom.Blocks.Path.open_error
#print axioms RustM4.ParserRoom.Blocks.Path.ungrace
#print axioms RustM4.ParserRoom.Blocks.Path.normalize_open
#print axioms RustM4.ParserRoom.Blocks.Path.check_target
#print axioms RustM4.ParserRoom.Blocks.Pass.open_target
#print axioms RustM4.ParserRoom.Blocks.Pass.begin_open
#print axioms RustM4.ParserRoom.Blocks.Pass.more_targets
#print axioms RustM4.ParserRoom.Blocks.Path.copied_targets
#print axioms RustM4.ParserRoom.Blocks.Path.checked_targets
#print axioms RustM4.ParserRoom.Blocks.Expr.junk
#print axioms RustM4.ParserRoom.Blocks.Expr.unexpected
#print axioms RustM4.ParserRoom.Blocks.Expr.initial_star
#print axioms RustM4.ParserRoom.Blocks.Expr.recover_operand
#print axioms RustM4.ParserRoom.Blocks.Expr.chain
#print axioms RustM4.ParserRoom.Blocks.Expr.link
#print axioms RustM4.ParserRoom.Blocks.Expr.operand
#print axioms RustM4.ParserRoom.Blocks.Expr.negate
#print axioms RustM4.ParserRoom.Blocks.Expr.binary
#print axioms RustM4.ParserRoom.Blocks.Expr.comparison
#print axioms RustM4.ParserRoom.Blocks.Expr.power
#print axioms RustM4.ParserRoom.Blocks.Expr.operators
#print axioms RustM4.ParserRoom.Blocks.Path.Fixed.refl
#print axioms RustM4.ParserRoom.Blocks.Path.Fixed.trans
#print axioms RustM4.ParserRoom.Blocks.Path.Fixed.moves
#print axioms RustM4.ParserRoom.Blocks.Path.sequence
#print axioms RustM4.ParserRoom.Blocks.Path.discard
#print axioms RustM4.ParserRoom.Blocks.Path.finish
#print axioms RustM4.ParserRoom.Blocks.Path.impossible
#print axioms RustM4.ParserRoom.Blocks.Path.placed
#print axioms RustM4.ParserRoom.Blocks.Pass.pattern_vector
#print axioms RustM4.ParserRoom.Blocks.Pass.push_pattern
#print axioms RustM4.ParserRoom.Blocks.Pass.rebind
#print axioms RustM4.ParserRoom.Blocks.Pass.rebind_pattern
#print axioms RustM4.ParserRoom.Blocks.Pass.schedule
#print axioms RustM4.ParserRoom.Blocks.Pass.consume
#print axioms RustM4.ParserRoom.Blocks.Pass.bind_name
#print axioms RustM4.ParserRoom.Blocks.Pass.hole
#print axioms RustM4.ParserRoom.Blocks.Pass.pattern_item
#print axioms RustM4.ParserRoom.Blocks.Pass.missing
#print axioms RustM4.ParserRoom.Blocks.Pass.negative
#print axioms RustM4.ParserRoom.Blocks.Pass.identifier_binder
#print axioms RustM4.ParserRoom.Blocks.Pass.graced
#print axioms RustM4.ParserRoom.Blocks.Pass.collecting
#print axioms RustM4.ParserRoom.Blocks.Pass.close_pattern
#print axioms RustM4.ParserRoom.Blocks.Expr.postfix_step
#print axioms RustM4.ParserRoom.Blocks.Expr.literal
#print axioms RustM4.ParserRoom.Blocks.Expr.primary
#print axioms RustM4.ParserRoom.Blocks.Pass.finish_assignment
#print axioms RustM4.ParserRoom.Blocks.Available.drop
#print axioms RustM4.ParserRoom.Blocks.Typed.start
#print axioms RustM4.ParserRoom.Blocks.dispatch
#print axioms RustM4.ParserRoom.Blocks.initial
#print axioms RustM4.ParserRoom.Blocks.reached
#print axioms RustM4.ParserRoom.Blocks.owned
#print axioms RustM4.ParserRoom.Blocks.Pass.recover_targets
#print axioms RustM4.ParserRoom.Blocks.Pass.add_targets
#print axioms RustM4.ParserRoom.Blocks.Pass.close_scope
#print axioms RustM4.ParserRoom.Blocks.Pass.row
#print axioms RustM4.ParserRoom.Blocks.Tail.expr
#print axioms RustM4.ParserRoom.Blocks.Carry.expr
#print axioms RustM4.ParserRoom.Blocks.Tail.plan
#print axioms RustM4.ParserRoom.Blocks.Tail.list
#print axioms RustM4.ParserRoom.Blocks.Tail.fresh
#print axioms RustM4.ParserRoom.Blocks.Start.consume
#print axioms RustM4.ParserRoom.Blocks.Expr.Retains.carry
#print axioms RustM4.ParserRoom.Blocks.Expr.Retains.wait
#print axioms RustM4.ParserRoom.Blocks.Expr.tildes
#print axioms RustM4.ParserRoom.Blocks.Expr.reject_grace
#print axioms RustM4.ParserRoom.Blocks.Expr.Named.active
#print axioms RustM4.ParserRoom.Blocks.Expr.reference
#print axioms RustM4.ParserRoom.Blocks.Tail.active
#print axioms RustM4.ParserRoom.Blocks.Tail.stopped
#print axioms RustM4.ParserRoom.Blocks.Carry.active
#print axioms RustM4.ParserRoom.Blocks.Carry.tail
#print axioms RustM4.ParserRoom.Blocks.Tail.move
#print axioms RustM4.ParserRoom.Blocks.Carry.move
#print axioms RustM4.ParserRoom.Blocks.Done.active
#print axioms RustM4.ParserRoom.Blocks.Typed.prepend
#print axioms RustM4.ParserRoom.Blocks.Tail.push
#print axioms RustM4.ParserRoom.Blocks.Tail.exit
#print axioms RustM4.ParserRoom.Blocks.Available.passive
#print axioms RustM4.ParserRoom.Blocks.Carry.push
#print axioms RustM4.ParserRoom.Blocks.Start.tail
#print axioms RustM4.ParserRoom.Blocks.Start.carry
#print axioms RustM4.ParserRoom.Blocks.Pass.assignment_target
#print axioms RustM4.ParserRoom.Blocks.Pass.assignment
#print axioms RustM4.ParserRoom.Blocks.Expr.nested
#print axioms RustM4.ParserRoom.Blocks.Expr.prefix_not
#print axioms RustM4.ParserRoom.Blocks.Expr.begin_expression
#print axioms RustM4.ParserRoom.Blocks.Expr.inserted
#print axioms RustM4.ParserRoom.Blocks.Expr.unary
#print axioms RustM4.ParserRoom.Blocks.Expr.more
#print axioms RustM4.ParserRoom.Blocks.Addition.stable
#print axioms RustM4.ParserRoom.Blocks.Addition.accept
#print axioms RustM4.ParserRoom.Blocks.replace
#print axioms RustM4.ParserRoom.Blocks.edit
#print axioms RustM4.ParserRoom.Blocks.read_node
#print axioms RustM4.ParserRoom.Blocks.read_body
#print axioms RustM4.ParserRoom.Blocks.sole
#print axioms RustM4.ParserRoom.Blocks.Sound.adopt
#print axioms RustM4.ParserRoom.Blocks.output_body
#print axioms RustM4.ParserRoom.Blocks.Register.last
#print axioms RustM4.ParserRoom.Blocks.yielded
#print axioms RustM4.ParserRoom.Blocks.chained
#print axioms RustM4.ParserRoom.Blocks.close_brackets
#print axioms RustM4.ParserRoom.Blocks.put
#print axioms RustM4.ParserRoom.Blocks.Put.quiet
#print axioms RustM4.ParserRoom.Blocks.Put.saved
#print axioms RustM4.ParserRoom.Blocks.Put.addresses
#print axioms RustM4.ParserRoom.Blocks.complete_call
#print axioms RustM4.ParserRoom.Blocks.close_body
#print axioms RustM4.ParserRoom.Blocks.retired
#print axioms RustM4.ParserRoom.Blocks.swap
#print axioms RustM4.ParserRoom.Blocks.Put.insert
#print axioms RustM4.ParserRoom.Blocks.Put.consume
#print axioms RustM4.ParserRoom.Blocks.count
#print axioms RustM4.ParserRoom.Blocks.bounded
#print axioms RustM4.ParserRoom.Blocks.charge
#print axioms RustM4.ParserRoom.Blocks.members
#print axioms RustM4.ParserRoom.Blocks.budget
#print axioms RustM4.ParserRoom.Blocks.declare
#print axioms RustM4.ParserRoom.Blocks.plain
#print axioms RustM4.ParserRoom.Blocks.Extension.stable
#print axioms RustM4.ParserRoom.Blocks.Extension.old
#print axioms RustM4.ParserRoom.Blocks.Extension.fixed_tables
#print axioms RustM4.ParserRoom.Blocks.Empty.rows_eq
#print axioms RustM4.ParserRoom.Blocks.Empty.bound
#print axioms RustM4.ParserRoom.Blocks.Empty.schedule
#print axioms RustM4.ParserRoom.Blocks.bundle
#print axioms RustM4.ParserRoom.Blocks.new_rows
#print axioms RustM4.ParserRoom.Blocks.group
#print axioms RustM4.ParserRoom.Blocks.complete_group
#print axioms RustM4.ParserRoom.Blocks.complete_groups
#print axioms RustM4.ParserRoom.Blocks.Growth.same
#print axioms RustM4.ParserRoom.Blocks.Growth.reserved_eq
#print axioms RustM4.ParserRoom.Blocks.Growth.slots_eq
#print axioms RustM4.ParserRoom.Blocks.Growth.open_lists
#print axioms RustM4.ParserRoom.Blocks.Growth.finish
#print axioms RustM4.ParserRoom.Blocks.Growth.read
#print axioms RustM4.ParserRoom.Blocks.Growth.frozen
#print axioms RustM4.ParserRoom.Blocks.property
#print axioms RustM4.ParserRoom.Blocks.finish_clause
#print axioms RustM4.ParserRoom.Blocks.Available.register
#print axioms RustM4.ParserRoom.Blocks.push
#print axioms RustM4.ParserRoom.Blocks.pushed
#print axioms RustM4.ParserRoom.Blocks.emit
#print axioms RustM4.ParserRoom.Blocks.created
#print axioms RustM4.ParserRoom.Blocks.Available.inner
#print axioms RustM4.ParserRoom.Blocks.stripped
#print axioms RustM4.ParserRoom.Blocks.body
#print axioms RustM4.ParserRoom.Blocks.fresh
#print axioms RustM4.ParserRoom.Blocks.Sound.reserve
#print axioms RustM4.ParserRoom.Blocks.enter
#print axioms RustM4.ParserRoom.Blocks.Writes.refl
#print axioms RustM4.ParserRoom.Blocks.Writes.trans
#print axioms RustM4.ParserRoom.Blocks.Put.writes
#print axioms RustM4.ParserRoom.Blocks.Writes.opened
#print axioms RustM4.ParserRoom.Blocks.temporary
#print axioms RustM4.ParserRoom.Blocks.extend
#print axioms RustM4.ParserRoom.Blocks.pool_cons
#print axioms RustM4.ParserRoom.Blocks.slots_cons
#print axioms RustM4.ParserRoom.Blocks.Sound.tail
#print axioms RustM4.ParserRoom.Blocks.Sound.release
#print axioms RustM4.ParserRoom.Blocks.Sound.indices
#print axioms RustM4.ParserRoom.Blocks.Sound.pending
#print axioms RustM4.ParserRoom.Blocks.Sound.fresh
#print axioms RustM4.ParserRoom.Blocks.Sound.passive
#print axioms RustM4.ParserRoom.Blocks.Available.move
#print axioms RustM4.ParserRoom.Blocks.Available.bound
#print axioms RustM4.ParserRoom.Blocks.Available.direct_free
#print axioms RustM4.ParserRoom.Blocks.Available.simple
#print axioms RustM4.ParserRoom.Blocks.rearrange
#print axioms RustM4.ParserRoom.Blocks.Growth.waiting_eq
#print axioms RustM4.ParserRoom.Blocks.Preserves.refl
#print axioms RustM4.ParserRoom.Blocks.Preserves.trans
#print axioms RustM4.ParserRoom.Blocks.Preserves.last
#print axioms RustM4.ParserRoom.Blocks.Growth.preserved
#print axioms RustM4.ParserRoom.Blocks.Stable.refl
#print axioms RustM4.ParserRoom.Blocks.Stable.trans
#print axioms RustM4.ParserRoom.Blocks.Stable.same
#print axioms RustM4.ParserRoom.Registry.output_body
#print axioms RustM4.ParserRoom.Registry.property
#print axioms RustM4.ParserRoom.Registry.family_mut
#print axioms RustM4.ParserRoom.Registry.finish_clause
#print axioms RustM4.ParserRoom.Registry.bundle
#print axioms RustM4.ParserRoom.Registry.put
#print axioms RustM4.ParserRoom.Registry.chain
#print axioms RustM4.ParserRoom.Registry.link
#print axioms RustM4.ParserRoom.Registry.push_expr
#print axioms RustM4.ParserRoom.Registry.emit
#print axioms RustM4.ParserRoom.Registry.extend
#print axioms RustM4.ParserRoom.Registry.group
#print axioms RustM4.ParserRoom.Registry.Pass.assignment_target
#print axioms RustM4.ParserRoom.Registry.Pass.assignment
#print axioms RustM4.ParserRoom.Registry.Pass.reserved
#print axioms RustM4.ParserRoom.Registry.Pass.row
#print axioms RustM4.ParserRoom.Registry.Pass.bodies
#print axioms RustM4.ParserRoom.Registry.mem_touched
#print axioms RustM4.ParserRoom.Registry.separate
#print axioms RustM4.ParserRoom.Registry.storage
#print axioms RustM4.ParserRoom.Registry.Pass.chained
#print axioms RustM4.ParserRoom.Registry.Pass.complete_call
#print axioms RustM4.ParserRoom.Registry.Pass.close_brackets
#print axioms RustM4.ParserRoom.Registry.Pass.close_body
#print axioms RustM4.ParserRoom.Registry.Pass.retired
#print axioms RustM4.ParserRoom.Registry.Pass.reject_grace
#print axioms RustM4.ParserRoom.Registry.Pass.dot_name
#print axioms RustM4.ParserRoom.Registry.Pass.postfix_spread
#print axioms RustM4.ParserRoom.Registry.Pass.arguments
#print axioms RustM4.ParserRoom.Registry.Pass.dot
#print axioms RustM4.ParserRoom.Registry.Pass.postfix_step
#print axioms RustM4.ParserRoom.Registry.clauses
#print axioms RustM4.ParserRoom.Registry.Contents.conditional
#print axioms RustM4.ParserRoom.Registry.complete_group
#print axioms RustM4.ParserRoom.Registry.Keeps.same
#print axioms RustM4.ParserRoom.Registry.Keeps.refl
#print axioms RustM4.ParserRoom.Registry.Keeps.trans
#print axioms RustM4.ParserRoom.Registry.State.keep
#print axioms RustM4.ParserRoom.Registry.allocate
#print axioms RustM4.ParserRoom.Registry.shift
#print axioms RustM4.ParserRoom.Registry.inserted
#print axioms RustM4.ParserRoom.Registry.Transfer.refl
#print axioms RustM4.ParserRoom.Registry.Transfer.trans
#print axioms RustM4.ParserRoom.Registry.Transfer.move
#print axioms RustM4.ParserRoom.Registry.State.tables
#print axioms RustM4.ParserRoom.Registry.Before.tables
#print axioms RustM4.ParserRoom.Registry.Insert.preserve
#print axioms RustM4.ParserRoom.Registry.Insert.permute
#print axioms RustM4.ParserRoom.Registry.Insert.reserve
#print axioms RustM4.ParserRoom.Registry.Pass.comparison
#print axioms RustM4.ParserRoom.Registry.Pass.binary
#print axioms RustM4.ParserRoom.Registry.Pass.expressions
#print axioms RustM4.ParserRoom.Registry.find_family
#print axioms RustM4.ParserRoom.Registry.Account.before_scope
#print axioms RustM4.ParserRoom.Registry.Account.skip
#print axioms RustM4.ParserRoom.Registry.Pass.finish_head
#print axioms RustM4.ParserRoom.Registry.Pass.Flow.refl
#print axioms RustM4.ParserRoom.Registry.Pass.Flow.trans
#print axioms RustM4.ParserRoom.Registry.Pass.sequence
#print axioms RustM4.ParserRoom.Registry.Pass.discard
#print axioms RustM4.ParserRoom.Registry.Pass.finish
#print axioms RustM4.ParserRoom.Registry.Pass.impossible
#print axioms RustM4.ParserRoom.Registry.Pass.onTree
#print axioms RustM4.ParserRoom.Registry.Pass.newSlot
#print axioms RustM4.ParserRoom.Registry.Pass.expr
#print axioms RustM4.ParserRoom.Registry.Pass.plan
#print axioms RustM4.ParserRoom.Registry.Pass.output_marker
#print axioms RustM4.ParserRoom.Registry.Pass.signature
#print axioms RustM4.ParserRoom.Registry.Pass.begin_head
#print axioms RustM4.ParserRoom.Registry.Contents.add
#print axioms RustM4.ParserRoom.Registry.Contents.publish
#print axioms RustM4.ParserRoom.Registry.Contents.take
#print axioms RustM4.ParserRoom.Registry.Contents.change
#print axioms RustM4.ParserRoom.Registry.Contents.newGroup
#print axioms RustM4.ParserRoom.Registry.changed
#print axioms RustM4.ParserRoom.Registry.Contents.append
#print axioms RustM4.ParserRoom.Registry.Contents.ordinary
#print axioms RustM4.ParserRoom.Registry.Pass.named
#print axioms RustM4.ParserRoom.Registry.Pass.atom
#print axioms RustM4.ParserRoom.Registry.Pass.patterns
#print axioms RustM4.ParserRoom.Registry.Pass.open_error
#print axioms RustM4.ParserRoom.Registry.Pass.ungrace
#print axioms RustM4.ParserRoom.Registry.Pass.normalize_open
#print axioms RustM4.ParserRoom.Registry.Pass.check_target
#print axioms RustM4.ParserRoom.Registry.Pass.open_target
#print axioms RustM4.ParserRoom.Registry.Pass.reissue
#print axioms RustM4.ParserRoom.Registry.Pass.begin_open
#print axioms RustM4.ParserRoom.Registry.Pass.more_targets
#print axioms RustM4.ParserRoom.Registry.Pass.copied_targets
#print axioms RustM4.ParserRoom.Registry.Pass.checked_targets
#print axioms RustM4.ParserRoom.Registry.Pass.recover_operand
#print axioms RustM4.ParserRoom.Registry.Pass.level
#print axioms RustM4.ParserRoom.Registry.Pass.power
#print axioms RustM4.ParserRoom.Registry.Pass.operand
#print axioms RustM4.ParserRoom.Registry.Pass.negate
#print axioms RustM4.ParserRoom.Registry.Pass.unary
#print axioms RustM4.ParserRoom.Registry.Pass.operators
#print axioms RustM4.ParserRoom.Registry.Pass.begin_expression
#print axioms RustM4.ParserRoom.Registry.Pass.more
#print axioms RustM4.ParserRoom.Registry.ordered
#print axioms RustM4.ParserRoom.Registry.complete_groups
#print axioms RustM4.ParserRoom.Registry.selected
#print axioms RustM4.ParserRoom.Registry.enter
#print axioms RustM4.ParserRoom.Registry.record
#print axioms RustM4.ParserRoom.Registry.Pass.pattern_vector
#print axioms RustM4.ParserRoom.Registry.Pass.push_pattern
#print axioms RustM4.ParserRoom.Registry.Pass.rebind
#print axioms RustM4.ParserRoom.Registry.Pass.rebind_pattern
#print axioms RustM4.ParserRoom.Registry.Pass.schedule
#print axioms RustM4.ParserRoom.Registry.Pass.consume
#print axioms RustM4.ParserRoom.Registry.Pass.bind_name
#print axioms RustM4.ParserRoom.Registry.Pass.hole
#print axioms RustM4.ParserRoom.Registry.Pass.pattern_item
#print axioms RustM4.ParserRoom.Registry.Pass.missing
#print axioms RustM4.ParserRoom.Registry.Pass.negative
#print axioms RustM4.ParserRoom.Registry.Pass.identifier_binder
#print axioms RustM4.ParserRoom.Registry.Pass.graced
#print axioms RustM4.ParserRoom.Registry.Pass.collecting
#print axioms RustM4.ParserRoom.Registry.Pass.close_pattern
#print axioms RustM4.ParserRoom.Registry.Pass.primary
#print axioms RustM4.ParserRoom.Registry.Pass.finish_assignment
#print axioms RustM4.ParserRoom.Registry.reached
#print axioms RustM4.ParserRoom.Registry.records
#print axioms RustM4.ParserRoom.Registry.written
#print axioms RustM4.ParserRoom.Registry.requirements
#print axioms RustM4.ParserRoom.Registry.Pass.recover_targets
#print axioms RustM4.ParserRoom.Registry.Pass.add_targets
#print axioms RustM4.ParserRoom.Registry.Pass.begin_block
#print axioms RustM4.ParserRoom.Registry.Pass.begin_group
#print axioms RustM4.ParserRoom.Registry.State.pop
#print axioms RustM4.ParserRoom.Registry.State.push
#print axioms RustM4.ParserRoom.Registry.Before.rest
#print axioms RustM4.ParserRoom.Registry.Before.restore
#print axioms RustM4.ParserRoom.Registry.Scheduled.indices
#print axioms RustM4.ParserRoom.Registry.Scheduled.lift
#print axioms RustM4.ParserRoom.Registry.Contents.reorder
#print axioms RustM4.ParserRoom.Registry.Transfer.fresh
#print axioms RustM4.ParserRoom.Registry.Account.scope
#print axioms RustM4.ParserRoom.Registry.scope
#print axioms RustM4.ParserRoom.Registry.mutation
#print axioms RustM4.ParserRoom.Registry.slot
#print axioms RustM4.ParserRoom.Registry.replace_table
#print axioms RustM4.ParserRoom.Registry.symbol
#print axioms RustM4.ParserRoom.Registry.mark
#print axioms RustM4.ParserRoom.Registry.Pass.tildes
#print axioms RustM4.ParserRoom.Registry.Pass.yield_node
#print axioms RustM4.ParserRoom.Registry.Pass.placeholder
#print axioms RustM4.ParserRoom.Registry.Pass.reference
#print axioms RustM4.ParserRoom.Registry.Pass.after_token
#print axioms RustM4.ParserRoom.Registry.Pass.delimited
#print axioms RustM4.ParserRoom.Registry.Pass.brackets
#print axioms RustM4.ParserRoom.Registry.Pass.prefix_not
#print axioms RustM4.ParserRoom.Registry.Pass.junk
#print axioms RustM4.ParserRoom.Registry.Pass.unexpected
#print axioms RustM4.ParserRoom.Registry.Pass.initial_star
#print axioms RustM4.ParserRoom.Registry.Pass.identifier
#print axioms RustM4.ParserRoom.Registry.touched_in
#print axioms RustM4.ParserRoom.Registry.distinct
#print axioms RustM4.ParserRoom.Registry.covered
#print axioms RustM4.ParserRoom.Registry.arm_pool
#print axioms RustM4.ParserRoom.Shells.Ready.root
#print axioms RustM4.ParserRoom.Shells.Links.assign
#print axioms RustM4.ParserRoom.Shells.Links.writer
#print axioms RustM4.ParserRoom.Shells.Carries.form
#print axioms RustM4.ParserRoom.Shells.Carries.member
#print axioms RustM4.ParserRoom.Shells.Advance.refl
#print axioms RustM4.ParserRoom.Shells.Advance.trans
#print axioms RustM4.ParserRoom.Shells.Advance.same
#print axioms RustM4.ParserRoom.Shells.Advance.rebind
#print axioms RustM4.ParserRoom.Shells.Pass.row
#print axioms RustM4.ParserRoom.Shells.Pass.bodies
#print axioms RustM4.ParserRoom.Shells.Links.edited
#print axioms RustM4.ParserRoom.Shells.valid
#print axioms RustM4.ParserRoom.Shells.requirements
#print axioms RustM4.ParserRoom.Shells.Pass.chained
#print axioms RustM4.ParserRoom.Shells.Pass.complete_call
#print axioms RustM4.ParserRoom.Shells.Pass.close_brackets
#print axioms RustM4.ParserRoom.Shells.Pass.close_body
#print axioms RustM4.ParserRoom.Shells.Pass.retired
#print axioms RustM4.ParserRoom.Shells.Pass.reject_grace
#print axioms RustM4.ParserRoom.Shells.Pass.dot_name
#print axioms RustM4.ParserRoom.Shells.Pass.postfix_spread
#print axioms RustM4.ParserRoom.Shells.Pass.arguments
#print axioms RustM4.ParserRoom.Shells.Pass.dot
#print axioms RustM4.ParserRoom.Shells.Pass.postfix_step
#print axioms RustM4.ParserRoom.Shells.Pass.comparison
#print axioms RustM4.ParserRoom.Shells.Pass.binary
#print axioms RustM4.ParserRoom.Shells.Pass.expressions
#print axioms RustM4.ParserRoom.Shells.Pass.sequence
#print axioms RustM4.ParserRoom.Shells.Pass.discard
#print axioms RustM4.ParserRoom.Shells.Pass.finish
#print axioms RustM4.ParserRoom.Shells.Pass.impossible
#print axioms RustM4.ParserRoom.Shells.Pass.onTree
#print axioms RustM4.ParserRoom.Shells.Pass.newSlot
#print axioms RustM4.ParserRoom.Shells.Pass.expr
#print axioms RustM4.ParserRoom.Shells.Pass.plan
#print axioms RustM4.ParserRoom.Shells.Pass.scope
#print axioms RustM4.ParserRoom.Shells.Pass.begin_block
#print axioms RustM4.ParserRoom.Shells.Pass.begin_group
#print axioms RustM4.ParserRoom.Shells.Fresh.free
#print axioms RustM4.ParserRoom.Shells.allocate
#print axioms RustM4.ParserRoom.Shells.Pass.family_ref
#print axioms RustM4.ParserRoom.Shells.Pass.finish_clause
#print axioms RustM4.ParserRoom.Shells.Pass.check_arities
#print axioms RustM4.ParserRoom.Shells.Pass.complete_group
#print axioms RustM4.ParserRoom.Shells.Pass.complete_groups
#print axioms RustM4.ParserRoom.Shells.Pass.output_marker
#print axioms RustM4.ParserRoom.Shells.Pass.signature
#print axioms RustM4.ParserRoom.Shells.Pass.finish_head
#print axioms RustM4.ParserRoom.Shells.Pass.begin_head
#print axioms RustM4.ParserRoom.Shells.Pass.named
#print axioms RustM4.ParserRoom.Shells.Pass.reserved_literal
#print axioms RustM4.ParserRoom.Shells.Pass.output_body
#print axioms RustM4.ParserRoom.Shells.Pass.property
#print axioms RustM4.ParserRoom.Shells.Pass.update_group
#print axioms RustM4.ParserRoom.Shells.Pass.find_family
#print axioms RustM4.ParserRoom.Shells.Pass.atom
#print axioms RustM4.ParserRoom.Shells.Pass.patterns
#print axioms RustM4.ParserRoom.Shells.Pass.open_error
#print axioms RustM4.ParserRoom.Shells.Pass.ungrace
#print axioms RustM4.ParserRoom.Shells.Pass.normalize_open
#print axioms RustM4.ParserRoom.Shells.Pass.check_target
#print axioms RustM4.ParserRoom.Shells.Pass.open_target
#print axioms RustM4.ParserRoom.Shells.Pass.begin_open
#print axioms RustM4.ParserRoom.Shells.Pass.more_targets
#print axioms RustM4.ParserRoom.Shells.Pass.copied_targets
#print axioms RustM4.ParserRoom.Shells.Pass.checked_targets
#print axioms RustM4.ParserRoom.Shells.Pass.recover_operand
#print axioms RustM4.ParserRoom.Shells.Pass.level
#print axioms RustM4.ParserRoom.Shells.Pass.power
#print axioms RustM4.ParserRoom.Shells.Pass.operand
#print axioms RustM4.ParserRoom.Shells.Pass.negate
#print axioms RustM4.ParserRoom.Shells.Pass.unary
#print axioms RustM4.ParserRoom.Shells.Pass.operators
#print axioms RustM4.ParserRoom.Shells.Pass.begin_expression
#print axioms RustM4.ParserRoom.Shells.Pass.more
#print axioms RustM4.ParserRoom.Shells.Pass.pattern_vector
#print axioms RustM4.ParserRoom.Shells.Pass.push_pattern
#print axioms RustM4.ParserRoom.Shells.Pass.rebind_pattern
#print axioms RustM4.ParserRoom.Shells.Pass.schedule
#print axioms RustM4.ParserRoom.Shells.Pass.consume
#print axioms RustM4.ParserRoom.Shells.Pass.bind_name
#print axioms RustM4.ParserRoom.Shells.Pass.hole
#print axioms RustM4.ParserRoom.Shells.Pass.pattern_item
#print axioms RustM4.ParserRoom.Shells.Pass.missing
#print axioms RustM4.ParserRoom.Shells.Pass.negative
#print axioms RustM4.ParserRoom.Shells.Pass.identifier_binder
#print axioms RustM4.ParserRoom.Shells.Pass.graced
#print axioms RustM4.ParserRoom.Shells.Pass.collecting
#print axioms RustM4.ParserRoom.Shells.Pass.close_pattern
#print axioms RustM4.ParserRoom.Shells.placed
#print axioms RustM4.ParserRoom.Shells.Placed.prior
#print axioms RustM4.ParserRoom.Shells.Pass.literal
#print axioms RustM4.ParserRoom.Shells.Pass.plain_at
#print axioms RustM4.ParserRoom.Shells.Pass.primary
#print axioms RustM4.ParserRoom.Shells.Pass.finish_assignment
#print axioms RustM4.ParserRoom.Shells.reached
#print axioms RustM4.ParserRoom.Shells.links
#print axioms RustM4.ParserRoom.Shells.Pass.recover_targets
#print axioms RustM4.ParserRoom.Shells.Pass.add_targets
#print axioms RustM4.ParserRoom.Shells.Pass.assignment_target
#print axioms RustM4.ParserRoom.Shells.Pass.assignment
#print axioms RustM4.ParserRoom.Shells.Carries.saved
#print axioms RustM4.ParserRoom.Shells.State.push
#print axioms RustM4.ParserRoom.Shells.State.pop
#print axioms RustM4.ParserRoom.Shells.Moves.refl
#print axioms RustM4.ParserRoom.Shells.Moves.trans
#print axioms RustM4.ParserRoom.Shells.Advance.moves
#print axioms RustM4.ParserRoom.Shells.Moves.push
#print axioms RustM4.ParserRoom.Shells.Moves.old
#print axioms RustM4.ParserRoom.Shells.Pass.tildes
#print axioms RustM4.ParserRoom.Shells.Pass.yield_node
#print axioms RustM4.ParserRoom.Shells.Pass.plain
#print axioms RustM4.ParserRoom.Shells.Pass.placeholder
#print axioms RustM4.ParserRoom.Shells.Pass.reference
#print axioms RustM4.ParserRoom.Shells.Pass.after_token
#print axioms RustM4.ParserRoom.Shells.Pass.delimited
#print axioms RustM4.ParserRoom.Shells.Pass.brackets
#print axioms RustM4.ParserRoom.Shells.Pass.prefix_not
#print axioms RustM4.ParserRoom.Shells.Pass.junk
#print axioms RustM4.ParserRoom.Shells.Pass.unexpected
#print axioms RustM4.ParserRoom.Shells.Pass.initial_star
#print axioms RustM4.ParserRoom.Shells.Pass.identifier
#print axioms RustM4.ParserRoom.Shells.bundle
#print axioms RustM4.ParserRoom.Shells.put
#print axioms RustM4.ParserRoom.Shells.chain
#print axioms RustM4.ParserRoom.Shells.link
#print axioms RustM4.ParserRoom.Shells.read_form
#print axioms RustM4.ParserRoom.Shells.push_expr
#print axioms RustM4.ParserRoom.Shells.emit
#print axioms RustM4.ParserRoom.Shells.extend
#print axioms RustM4.ParserRoom.Shells.group
#print axioms RustM4.ParserRoom.Shells.Placed.pass
#print axioms RustM4.ParserRoom.Shells.Fresh.assign
#print axioms RustM4.ParserRoom.Targets.declare
#print axioms RustM4.ParserRoom.Targets.Guarded.reserve
#print axioms RustM4.ParserRoom.Targets.Guarded.attach
#print axioms RustM4.ParserRoom.Targets.Pass.reserved_literal
#print axioms RustM4.ParserRoom.Targets.Pass.consume_postfix
#print axioms RustM4.ParserRoom.Targets.Pass.row
#print axioms RustM4.ParserRoom.Targets.Pass.Held.release
#print axioms RustM4.ParserRoom.Targets.Pass.bodies
#print axioms RustM4.ParserRoom.Targets.Names.bound
#print axioms RustM4.ParserRoom.Targets.Names.flat
#print axioms RustM4.ParserRoom.Targets.Keeps.refl
#print axioms RustM4.ParserRoom.Targets.Keeps.same
#print axioms RustM4.ParserRoom.Targets.Keeps.trans
#print axioms RustM4.ParserRoom.Targets.Writable.keep
#print axioms RustM4.ParserRoom.Targets.Guarded.keep
#print axioms RustM4.ParserRoom.Targets.Guarded.idle
#print axioms RustM4.ParserRoom.Targets.Guarded.pattern
#print axioms RustM4.ParserRoom.Targets.Guarded.fresh
#print axioms RustM4.ParserRoom.Targets.Guarded.cost
#print axioms RustM4.ParserRoom.Targets.Pass.chained
#print axioms RustM4.ParserRoom.Targets.Pass.complete_call
#print axioms RustM4.ParserRoom.Targets.Pass.close_brackets
#print axioms RustM4.ParserRoom.Targets.Pass.close_body
#print axioms RustM4.ParserRoom.Targets.Pass.retired
#print axioms RustM4.ParserRoom.Targets.Pass.reject_grace
#print axioms RustM4.ParserRoom.Targets.Pass.dot_name
#print axioms RustM4.ParserRoom.Targets.Pass.postfix_spread
#print axioms RustM4.ParserRoom.Targets.Pass.arguments
#print axioms RustM4.ParserRoom.Targets.Pass.dot
#print axioms RustM4.ParserRoom.Targets.Pass.postfix_step
#print axioms RustM4.ParserRoom.Targets.parameters
#print axioms RustM4.ParserRoom.Targets.rebind
#print axioms RustM4.ParserRoom.Targets.push_bind
#print axioms RustM4.ParserRoom.Targets.Guarded.push
#print axioms RustM4.ParserRoom.Targets.assignment_cost
#print axioms RustM4.ParserRoom.Targets.allowance
#print axioms RustM4.ParserRoom.Targets.Pass.comparison
#print axioms RustM4.ParserRoom.Targets.Pass.binary
#print axioms RustM4.ParserRoom.Targets.Pass.expressions
#print axioms RustM4.ParserRoom.Targets.Pass.member
#print axioms RustM4.ParserRoom.Targets.Pass.output_body
#print axioms RustM4.ParserRoom.Targets.Pass.property
#print axioms RustM4.ParserRoom.Targets.Pass.finish_clause
#print axioms RustM4.ParserRoom.Targets.Pass.check_arities
#print axioms RustM4.ParserRoom.Targets.Pass.complete_group
#print axioms RustM4.ParserRoom.Targets.Pass.complete_groups
#print axioms RustM4.ParserRoom.Targets.Pass.sequence
#print axioms RustM4.ParserRoom.Targets.Pass.discard
#print axioms RustM4.ParserRoom.Targets.Pass.finish
#print axioms RustM4.ParserRoom.Targets.Pass.impossible
#print axioms RustM4.ParserRoom.Targets.Pass.onTree
#print axioms RustM4.ParserRoom.Targets.Pass.newSlot
#print axioms RustM4.ParserRoom.Targets.Pass.expr
#print axioms RustM4.ParserRoom.Targets.Pass.plan
#print axioms RustM4.ParserRoom.Targets.Pass.scope
#print axioms RustM4.ParserRoom.Targets.Pass.begin_block
#print axioms RustM4.ParserRoom.Targets.Pass.begin_group
#print axioms RustM4.ParserRoom.Targets.Pass.output_marker
#print axioms RustM4.ParserRoom.Targets.Pass.signature
#print axioms RustM4.ParserRoom.Targets.Pass.find_family
#print axioms RustM4.ParserRoom.Targets.Pass.finish_head
#print axioms RustM4.ParserRoom.Targets.Pass.begin_head
#print axioms RustM4.ParserRoom.Targets.Pass.named
#print axioms RustM4.ParserRoom.Targets.Pass.Held.advance
#print axioms RustM4.ParserRoom.Targets.Pass.recover_targets
#print axioms RustM4.ParserRoom.Targets.Pass.add_targets
#print axioms RustM4.ParserRoom.Targets.Pass.atom
#print axioms RustM4.ParserRoom.Targets.Pass.patterns
#print axioms RustM4.ParserRoom.Targets.Pass.open_error
#print axioms RustM4.ParserRoom.Targets.Pass.ungrace
#print axioms RustM4.ParserRoom.Targets.Pass.normalize_open
#print axioms RustM4.ParserRoom.Targets.Pass.check_target
#print axioms RustM4.ParserRoom.Targets.Pass.open_target
#print axioms RustM4.ParserRoom.Targets.Pass.begin_open
#print axioms RustM4.ParserRoom.Targets.Pass.more_targets
#print axioms RustM4.ParserRoom.Targets.Pass.copied_targets
#print axioms RustM4.ParserRoom.Targets.Pass.checked_targets
#print axioms RustM4.ParserRoom.Targets.Pass.recover_operand
#print axioms RustM4.ParserRoom.Targets.Pass.level
#print axioms RustM4.ParserRoom.Targets.Pass.power
#print axioms RustM4.ParserRoom.Targets.Pass.operand
#print axioms RustM4.ParserRoom.Targets.Pass.negate
#print axioms RustM4.ParserRoom.Targets.Pass.unary
#print axioms RustM4.ParserRoom.Targets.Pass.operators
#print axioms RustM4.ParserRoom.Targets.Pass.begin_expression
#print axioms RustM4.ParserRoom.Targets.Pass.more
#print axioms RustM4.ParserRoom.Targets.Pass.consume
#print axioms RustM4.ParserRoom.Targets.Pass.bind_name
#print axioms RustM4.ParserRoom.Targets.Pass.hole
#print axioms RustM4.ParserRoom.Targets.Pass.pattern_item
#print axioms RustM4.ParserRoom.Targets.Pass.missing
#print axioms RustM4.ParserRoom.Targets.Pass.negative
#print axioms RustM4.ParserRoom.Targets.Pass.identifier_binder
#print axioms RustM4.ParserRoom.Targets.Pass.graced
#print axioms RustM4.ParserRoom.Targets.Pass.collecting
#print axioms RustM4.ParserRoom.Targets.Pass.close_pattern
#print axioms RustM4.ParserRoom.Targets.Pass.Active.keep
#print axioms RustM4.ParserRoom.Targets.Pass.Active.exit
#print axioms RustM4.ParserRoom.Targets.Pass.Active.done
#print axioms RustM4.ParserRoom.Targets.Pass.Active.nested
#print axioms RustM4.ParserRoom.Targets.Pass.editNext
#print axioms RustM4.ParserRoom.Targets.Pass.ignoreEdit
#print axioms RustM4.ParserRoom.Targets.Pass.finishEdit
#print axioms RustM4.ParserRoom.Targets.Pass.appendPattern
#print axioms RustM4.ParserRoom.Targets.Pass.rebindPattern
#print axioms RustM4.ParserRoom.Targets.Pass.schedule
#print axioms RustM4.ParserRoom.Targets.Pass.primary
#print axioms RustM4.ParserRoom.Targets.Pass.finish_assignment
#print axioms RustM4.ParserRoom.Targets.Repair.signature
#print axioms RustM4.ParserRoom.Targets.Pass.assignment_target
#print axioms RustM4.ParserRoom.Targets.Pass.assignment
#print axioms RustM4.ParserRoom.Targets.reached
#print axioms RustM4.ParserRoom.Targets.targets
#print axioms RustM4.ParserRoom.Targets.allocation
#print axioms RustM4.ParserRoom.Targets.assignment_member
#print axioms RustM4.ParserRoom.Targets.Pass.tildes
#print axioms RustM4.ParserRoom.Targets.Pass.yield_node
#print axioms RustM4.ParserRoom.Targets.Pass.placeholder
#print axioms RustM4.ParserRoom.Targets.Pass.reference
#print axioms RustM4.ParserRoom.Targets.Pass.after_token
#print axioms RustM4.ParserRoom.Targets.Pass.delimited
#print axioms RustM4.ParserRoom.Targets.Pass.brackets
#print axioms RustM4.ParserRoom.Targets.Pass.prefix_not
#print axioms RustM4.ParserRoom.Targets.Pass.junk
#print axioms RustM4.ParserRoom.Targets.Pass.unexpected
#print axioms RustM4.ParserRoom.Targets.Pass.initial_star
#print axioms RustM4.ParserRoom.Targets.Pass.identifier
#print axioms RustM4.ParserRoom.Targets.bundle
#print axioms RustM4.ParserRoom.Targets.body
#print axioms RustM4.ParserRoom.Targets.put
#print axioms RustM4.ParserRoom.Targets.chain
#print axioms RustM4.ParserRoom.Targets.link
#print axioms RustM4.ParserRoom.Targets.push_expr
#print axioms RustM4.ParserRoom.Targets.emit
#print axioms RustM4.ParserRoom.Targets.extend
#print axioms RustM4.ParserRoom.Targets.group
#print axioms RustM4.ParserRoom.Targets.pushed
#print axioms RustM4.ParserRoom.Targets.Passive.refl
#print axioms RustM4.ParserRoom.Targets.Passive.trans
#print axioms RustM4.ParserRoom.Targets.Passive.push
#print axioms RustM4.ParserRoom.Targets.Guarded.exchange
#print axioms RustM4.ParserRoom.Targets.Flow.refl
#print axioms RustM4.ParserRoom.Targets.Flow.trans
#print axioms RustM4.ParserRoom.Targets.Flow.carry
#print axioms RustM4.ParserRoom.Targets.Flow.apply
#print axioms RustM4.ParserRoom.Safe.recover_targets
#print axioms RustM4.ParserRoom.Safe.add_targets
#print axioms RustM4.ParserRoom.Safe.finish_assignment
#print axioms RustM4.ParserRoom.Safe.assignment_target
#print axioms RustM4.ParserRoom.Safe.assignment
#print axioms RustM4.ParserRoom.Safe.row
#print axioms RustM4.ParserRoom.Safe.bodies
#print axioms RustM4.ParserRoom.Safe.declarations
#print axioms RustM4.ParserRoom.Safe.plan
#print axioms RustM4.ParserRoom.Safe.advance_kind
#print axioms RustM4.ParserRoom.Safe.output_body
#print axioms RustM4.ParserRoom.Safe.property
#print axioms RustM4.ParserRoom.Safe.edit_clauses
#print axioms RustM4.ParserRoom.Safe.finish_clause
#print axioms RustM4.ParserRoom.Safe.find_family
#print axioms RustM4.ParserRoom.Safe.finish_head
#print axioms RustM4.ParserRoom.Safe.reject_grace
#print axioms RustM4.ParserRoom.Safe.dot_name
#print axioms RustM4.ParserRoom.Safe.complete_call
#print axioms RustM4.ParserRoom.Safe.close_body
#print axioms RustM4.ParserRoom.Safe.close_brackets
#print axioms RustM4.ParserRoom.Safe.retired
#print axioms RustM4.ParserRoom.Safe.dot
#print axioms RustM4.ParserRoom.Safe.junk
#print axioms RustM4.ParserRoom.Safe.initial_star
#print axioms RustM4.ParserRoom.Safe.unexpected
#print axioms RustM4.ParserRoom.Safe.result
#print axioms RustM4.ParserRoom.Safe.reference
#print axioms RustM4.ParserRoom.Safe.tildes
#print axioms RustM4.ParserRoom.Safe.identifier_expr
#print axioms RustM4.ParserRoom.Safe.comparison
#print axioms RustM4.ParserRoom.Safe.binary
#print axioms RustM4.ParserRoom.Safe.operators
#print axioms RustM4.ParserRoom.Safe.more
#print axioms RustM4.ParserRoom.Safe.expressions
#print axioms RustM4.ParserRoom.Safe.spread
#print axioms RustM4.ParserRoom.Safe.postfix_step
#print axioms RustM4.ParserRoom.Safe.text_payload
#print axioms RustM4.ParserRoom.Safe.primary
#print axioms RustM4.ParserRoom.Safe.arena
#print axioms RustM4.ParserRoom.Safe.emit
#print axioms RustM4.ParserRoom.Safe.placeholder
#print axioms RustM4.ParserRoom.Safe.after_token
#print axioms RustM4.ParserRoom.Safe.chained
#print axioms RustM4.ParserRoom.Safe.scope
#print axioms RustM4.ParserRoom.Safe.delimited
#print axioms RustM4.ParserRoom.Safe.arguments
#print axioms RustM4.ParserRoom.Safe.brackets
#print axioms RustM4.ParserRoom.Safe.prefix_not
#print axioms RustM4.ParserRoom.Safe.push
#print axioms RustM4.ParserRoom.Safe.level
#print axioms RustM4.ParserRoom.Safe.begin_expression
#print axioms RustM4.ParserRoom.Safe.power
#print axioms RustM4.ParserRoom.Safe.operand
#print axioms RustM4.ParserRoom.Safe.negate
#print axioms RustM4.ParserRoom.Safe.unary
#print axioms RustM4.ParserRoom.Safe.complete_group
#print axioms RustM4.ParserRoom.Safe.complete_groups
#print axioms RustM4.ParserRoom.Safe.check_arities
#print axioms RustM4.ParserRoom.Safe.family_markers
#print axioms RustM4.ParserRoom.Safe.output_marker
#print axioms RustM4.ParserRoom.Safe.begin_head
#print axioms RustM4.ParserRoom.Safe.named
#print axioms RustM4.ParserRoom.Safe.check_target
#print axioms RustM4.ParserRoom.Safe.open_target
#print axioms RustM4.ParserRoom.Safe.begin_open
#print axioms RustM4.ParserRoom.Safe.copied_targets
#print axioms RustM4.ParserRoom.Safe.checked_targets
#print axioms RustM4.ParserRoom.Safe.open_stars
#print axioms RustM4.ParserRoom.Safe.more_targets
#print axioms RustM4.ParserRoom.Safe.open_error
#print axioms RustM4.ParserRoom.Safe.ungrace
#print axioms RustM4.ParserRoom.Safe.normalize_open
#print axioms RustM4.ParserRoom.Safe.recover_operand
#print axioms RustM4.ParserRoom.Entries.expr
#print axioms RustM4.ParserRoom.Entries.scope
#print axioms RustM4.ParserRoom.Entries.pattern_list
#print axioms RustM4.ParserRoom.Entries.pattern
#print axioms RustM4.ParserRoom.Entries.declare
#print axioms RustM4.ParserRoom.Entries.parameters
#print axioms RustM4.ParserRoom.Entries.push_pattern
#print axioms RustM4.ParserRoom.Entries.rebind
#print axioms RustM4.ParserRoom.Entries.put
#print axioms RustM4.ParserRoom.Entries.chain
#print axioms RustM4.ParserRoom.Entries.link
#print axioms RustM4.ParserRoom.Entries.extend
#print axioms RustM4.ParserRoom.Entries.group
#print axioms RustM4.ParserRoom.Entries.tables
#print axioms RustM4.ParserRoom.Entries.start
#print axioms RustM4.ParserRoom.push_slot
#print axioms RustM4.ParserRoom.slot_update
#print axioms RustM4.ParserRoom.Entries.push_expr
#print axioms RustM4.ParserRoom.Entries.emit
#print axioms RustM4.ParserRoom.Entries.bundle
#print axioms RustM4.ParserRoom.Entries.body
#print axioms RustM4.ParserRoom.Handlers.reached
#print axioms RustM4.ParserRoom.partial_tables
#print axioms RustM4.ParserRoom.Safe.expression
#print axioms RustM4.ParserRoom.Safe.body
#print axioms RustM4.ParserRoom.Safe.number_index
#print axioms RustM4.ParserRoom.handlers
#print axioms RustM4.ParserRoom.entries
#print axioms RustM4.ParserRoom.requirements
#print axioms RustM4.ParserRoom.ReadyStack.start
#print axioms RustM4.ParserRoom.ReadyStack.push
#print axioms RustM4.ParserRoom.ReadyStack.pop
#print axioms RustM4.ParserRoom.final_tree
#print axioms RustM4.ParserRoom.actual
#print axioms RustM4.ParserRoom.on_tape
#print axioms RustM4.ParserRoom.SameTape.at_index
#print axioms RustM4.ParserRoom.SameTape.current
#print axioms RustM4.ParserRoom.SameTape.previous
#print axioms RustM4.ParserRoom.SameTape.advance
#print axioms RustM4.ParserRoom.SameTape.skip
#print axioms RustM4.ParserRoom.Safe.input
#print axioms RustM4.ParserRoom.Safe.hole
#print axioms RustM4.ParserRoom.Safe.binding
#print axioms RustM4.ParserRoom.Safe.schedule
#print axioms RustM4.ParserRoom.Safe.item
#print axioms RustM4.ParserRoom.Safe.suffix
#print axioms RustM4.ParserRoom.Safe.close_pattern
#print axioms RustM4.ParserRoom.Safe.pattern_number
#print axioms RustM4.ParserRoom.Safe.negative
#print axioms RustM4.ParserRoom.Safe.identifier
#print axioms RustM4.ParserRoom.SameTape.collect
#print axioms RustM4.ParserRoom.SameTape.grace
#print axioms RustM4.ParserRoom.SameTape.suffix_loop
#print axioms RustM4.ParserRoom.SameTape.missing
#print axioms RustM4.ParserRoom.Safe.atom
#print axioms RustM4.ParserRoom.Safe.patterns
#print axioms RustM4.ParserRoom.Entries.level
#print axioms RustM4.ParserRoom.Safe.signature
#print axioms RustM4.ParserRoom.Safe.missing
#print axioms RustM4.ParserRoom.Safe.graced
#print axioms RustM4.ParserRoom.Safe.collecting
#print axioms RustM4.ParserRoom.SameTape.enter
#print axioms RustM4.ParserRoom.SameTape.exit
#print axioms RustM4.ParserRoom.SameTape.begin
#print axioms RustM4.ParserRoom.SameTape.finish
#print axioms RustM4.ParserRoom.SameTape.binding
#print axioms RustM4.ParserRoom.SameTape.unseparated
#print axioms RustM4.ParserRoom.SameTape.next
#print axioms RustM4.ParserRoom.SameTape.before
#print axioms RustM4.ParserRoom.SameTape.stand_in
#print axioms RustM4.ParserRoom.SameTape.error
#print axioms RustM4.ParserRoom.SameTape.warn
#print axioms RustM4.ParserRoom.SameTape.here
#print axioms RustM4.ParserRoom.SameTape.own
#print axioms RustM4.ParserRoom.SameTape.expect
#print axioms RustM4.ParserRoom.SameTape.reject
#print axioms RustM4.ParserRoom.Safe.reserved_literal
#print axioms RustM4.SourceImage.clause_names
#print axioms RustM4.SourceImage.loader_fields
#print axioms RustM4.SourceImage.quiet_load
#print axioms RustM4.SourceImage.Flags.join
#print axioms RustM4.SourceImage.Flags.history
#print axioms RustM4.SourceImage.Flags.fields
#print axioms RustM4.SourceImage.flag_write
#print axioms RustM4.SourceImage.inactive_source
#print axioms RustM4.SourceImage.inactive_analysis
#print axioms RustM4.SourceImage.Changes.join
#print axioms RustM4.SourceImage.visit_flags
#print axioms RustM4.SourceImage.quiet_walk
#print axioms RustM4.SourceImage.Rowless.from_names
#print axioms RustM4.SourceImage.NoLoads.Ready.add
#print axioms RustM4.SourceImage.NoLoads.body
#print axioms RustM4.SourceImage.Native.rowless
#print axioms RustM4.SourceImage.Catalogue.rowless
#print axioms RustM4.SourceImage.Unfetched.native_body
#print axioms RustM4.SourceImage.Unfetched.natives
#print axioms RustM4.SourceImage.NoLoads.writable
#print axioms RustM4.Loading.ScanProof.row_frame
#print axioms RustM4.Loading.ScanProof.arm_frame
#print axioms RustM4.Loading.ScanProof.member_frame
#print axioms RustM4.SourceImage.Unfetched.history
#print axioms RustM4.SourceImage.Unfetched.after
#print axioms RustM4.SourceImage.Unfetched.imports
#print axioms RustM4.SourceImage.Initial.skipped
#print axioms RustM4.Loading.postponed
#print axioms RustM4.Loading.blocked_graph
#print axioms RustM4.Configured.deferred_address
#print axioms RustM4.SourceImage.Resources.sufficient
#print axioms RustM4.SourceImage.Resources.idle
#print axioms RustM4.SourceImage.Resources.Idle.image
#print axioms RustM4.SourceImage.Initial.no_root
#print axioms RustM4.SourceImage.rootless
#print axioms RustM4.SourceImage.initial_more
#print axioms RustM4.ParserRoom.empty_with_cost
#print axioms RustM4.SourceImage.Resources.Adding.aliases
#print axioms RustM4.SourceImage.Resources.Complete.choose
#print axioms RustM4.SourceImage.Resources.Adding.later
#print axioms RustM4.SourceImage.Resources.Adding.publish
#print axioms RustM4.SourceImage.Resources.Match.later
#print axioms RustM4.SourceImage.Resources.Match.extend
#print axioms RustM4.SourceImage.Resources.Entries.later
#print axioms RustM4.SourceImage.Resources.Complete.later
#print axioms RustM4.SourceImage.Resources.Entries.read
#print axioms RustM4.SourceImage.Resources.absent
#print axioms RustM4.SourceImage.Resources.advertised
#print axioms RustM4.SourceImage.Resources.Complete.answer
#print axioms RustM4.SourceImage.Resources.Complete.next
#print axioms RustM4.SourceImage.Resources.limits
#print axioms RustM4.SourceImage.Resources.start
#print axioms RustM4.SourceImage.Resources.populate
#print axioms RustM4.SourceImage.tokenless
#print axioms RustM4.SourceImage.overlong
#print axioms RustM4.Configured.aggregate
#print axioms RustM4.Configured.refused
#print axioms RustM4.Configured.regular
#print axioms RustM4.Configured.recovery
#print axioms RustM4.Configured.inactive
#print axioms RustM4.Configured.inactive_begin
#print axioms RustM4.Configured.report
#print axioms RustM4.SourceImage.sufficient
#print axioms RustM4.SourceImage.initial
#print axioms RustM4.Lowering.append_room
#print axioms RustM4.Configured.prepared
#print axioms RustM4.Configured.append_empty
#print axioms RustM4.Lowering.owners_room
#print axioms RustM4.SourceImage.Initial.no_table
#print axioms RustM4.SourceImage.standalone
#print axioms RustM4.Configured.directive
#print axioms RustM4.Configured.absent
#print axioms RustM4.SourceImage.Allocation.Ready.standard
#print axioms RustM4.SourceImage.Allocation.signature_items
#print axioms RustM4.SourceImage.Allocation.CoreMembers.start
#print axioms RustM4.SourceImage.Allocation.CoreMembers.math
#print axioms RustM4.SourceImage.Allocation.catalogue
#print axioms RustM4.SourceImage.Allocation.WithMath.finish
#print axioms RustM4.SourceImage.Allocation.Ready.extend
#print axioms RustM4.SourceImage.Allocation.Ready.named
#print axioms RustM4.SourceImage.Allocation.appendParameter
#print axioms RustM4.SourceImage.Allocation.Ready.pairs
#print axioms RustM4.SourceImage.Allocation.AddedTo.initial
#print axioms RustM4.SourceImage.Allocation.AddedTo.trans
#print axioms RustM4.SourceImage.Allocation.AddedTo.keeps
#print axioms RustM4.SourceImage.Allocation.AddedTo.still
#print axioms RustM4.SourceImage.Allocation.Ready.published
#print axioms RustM4.SourceImage.Allocation.Ready.externalEntry
#print axioms RustM4.SourceImage.Allocation.Ready.extensions
#print axioms RustM4.SourceImage.Allocation.Both.step
#print axioms RustM4.SourceImage.Allocation.Both.trans
#print axioms RustM4.SourceImage.Allocation.Both.keeps
#print axioms RustM4.SourceImage.Allocation.Both.still
#print axioms RustM4.SourceImage.Allocation.Pairs.empty
#print axioms RustM4.SourceImage.Allocation.Pairs.cons
#print axioms RustM4.SourceImage.Allocation.Ready.offered
#print axioms RustM4.SourceImage.Allocation.Ready.dual
#print axioms RustM4.SourceImage.Allocation.Roster.append
#print axioms RustM4.SourceImage.Allocation.Roster.insert
#print axioms RustM4.SourceImage.Allocation.transfer
#print axioms RustM4.SourceImage.Allocation.namespace_slot
#print axioms RustM4.SourceImage.Allocation.visible
#print axioms RustM4.SourceImage.Allocation.Fresh.cons
#print axioms RustM4.SourceImage.Allocation.Series.empty
#print axioms RustM4.SourceImage.Allocation.Series.cons
#print axioms RustM4.SourceImage.Allocation.Ready.builtins
#print axioms RustM4.SourceImage.Allocation.Ready.mathematics
#print axioms RustM4.Configured.meter
#print axioms RustM4.SourceImage.Allocation.Ready.ascii
#print axioms RustM4.SourceImage.Allocation.Ready.signature
#print axioms RustM4.SourceImage.Allocation.incoming
#print axioms RustM4.SourceImage.Allocation.numbered
#print axioms RustM4.SourceImage.Allocation.stage_mismatch
#print axioms RustM4.SourceImage.Positioned.count
#print axioms RustM4.SourceImage.Positioned.input
#print axioms RustM4.SourceImage.Positioned.read
#print axioms RustM4.SourceImage.Positioned.record
#print axioms RustM4.SourceImage.Allocation.install
#print axioms RustM4.SourceImage.Allocation.caller
#print axioms RustM4.SourceImage.Allocation.Ready.operation
#print axioms RustM4.SourceImage.Allocation.Ready.operations
#print axioms RustM4.SourceImage.Allocation.positions
#print axioms RustM4.SourceImage.Allocation.registered
#print axioms RustM4.SourceImage.Formal.later
#print axioms RustM4.SourceImage.Native.later
#print axioms RustM4.SourceImage.Declares.later
#print axioms RustM4.SourceImage.Offers.later
#print axioms RustM4.SourceImage.Catalogue.later
#print axioms RustM4.SourceImage.Allocation.Ready.register
#print axioms RustM4.SourceImage.Allocation.Ready.math
#print axioms RustM4.SourceImage.Allocation.native_slot
#print axioms RustM4.SourceImage.Allocation.Owner.later
#print axioms RustM4.SourceImage.Allocation.Ready.initial
#print axioms RustM4.SourceImage.Allocation.Ready.less
#print axioms RustM4.SourceImage.Allocation.Ready.grow
#print axioms RustM4.SourceImage.Allocation.Ready.word
#print axioms RustM4.SourceImage.Allocation.Ready.body
#print axioms RustM4.SourceImage.Allocation.Ready.publish
#print axioms RustM4.SourceImage.Allocation.Ready.sign
#print axioms RustM4.Host.Input.allocatePatterns
#print axioms RustM4.Reporting.Forward.Flow.bodyLoop
#print axioms RustM4.Reporting.Forward.Flow.body
#print axioms RustM4.Reporting.Forward.Flow.ignoreResult
#print axioms RustM4.Reporting.Forward.Flow.sequence
#print axioms RustM4.Reporting.Forward.Flow.finish
#print axioms RustM4.Reporting.Forward.Flow.family
#print axioms RustM4.Reporting.Forward.Flow.installLoop
#print axioms RustM4.Reporting.Forward.Flow.install
#print axioms RustM4.Reporting.Forward.Flow.register
#print axioms RustM4.Reporting.Forward.Heads.after
#print axioms RustM4.Reporting.Forward.Backed.empty
#print axioms RustM4.Reporting.Forward.Flow.examine
#print axioms RustM4.Reporting.Forward.Flow.forward
#print axioms RustM4.Reporting.Forward.Flow.occurrence
#print axioms RustM4.Reporting.Forward.Flow.preparedLoop
#print axioms RustM4.Reporting.Forward.Flow.prepared
#print axioms RustM4.Reporting.Forward.Flow.applied
#print axioms RustM4.Reporting.Forward.resolved
#print axioms RustM4.Reporting.Forward.counted
#print axioms RustM4.Reporting.census
#print axioms RustM4.Reporting.observed
#print axioms RustM4.Access.Placement.Keep.stable
#print axioms RustM4.Access.Placement.Keep.ignoreResult
#print axioms RustM4.Access.Placement.Keep.sequence
#print axioms RustM4.Access.Placement.Keep.editing
#print axioms RustM4.Access.Placement.Keep.continuing
#print axioms RustM4.Access.Placement.Keep.finish
#print axioms RustM4.Access.Placement.Keep.rows
#print axioms RustM4.Access.Placement.Keep.node
#print axioms RustM4.Access.Placement.Frame.refl
#print axioms RustM4.Access.Placement.Frame.trans
#print axioms RustM4.Access.Placement.Frame.edit
#print axioms RustM4.Access.Placement.Keep.bundle
#print axioms RustM4.Access.Placement.Keep.copied
#print axioms RustM4.Access.Placement.Keep.children
#print axioms RustM4.Access.Placement.Keep.spread
#print axioms RustM4.Access.Placement.Keep.publish
#print axioms RustM4.Access.Placement.Keep.install
#print axioms RustM4.Access.Placement.Keep.earlierRows
#print axioms RustM4.Access.Placement.Keep.putNode
#print axioms RustM4.Access.Placement.Keep.part
#print axioms RustM4.Access.Placement.Keep.build
#print axioms RustM4.Access.Placement.Keep.invoke
#print axioms RustM4.Access.Placement.Keep.forward
#print axioms RustM4.Access.Placement.Keep.occurrence
#print axioms RustM4.Access.Placement.Keep.rewritten
#print axioms RustM4.Access.Placement.Keep.aliasBody
#print axioms RustM4.Reporting.Forward.Direct.refl
#print axioms RustM4.Reporting.Forward.Direct.trans
#print axioms RustM4.Reporting.Forward.argumentsLoop
#print axioms RustM4.Reporting.Forward.arguments
#print axioms RustM4.Reporting.Forward.compressed
#print axioms RustM4.Reporting.Forward.Cached.extend
#print axioms RustM4.Reporting.Forward.Cached.get
#print axioms RustM4.Reporting.Forward.Cached.store
#print axioms RustM4.Reporting.Forward.Collected.empty
#print axioms RustM4.Reporting.Forward.Collected.next
#print axioms RustM4.Reporting.Forward.Collected.shared
#print axioms RustM4.Reporting.Pass.ignoreResult
#print axioms RustM4.Reporting.Pass.sequence
#print axioms RustM4.Reporting.Pass.failed
#print axioms RustM4.Reporting.Pass.same
#print axioms RustM4.Reporting.Pass.finish
#print axioms RustM4.Reporting.Pass.recorded
#print axioms RustM4.Reporting.Pass.error
#print axioms RustM4.Reporting.Pass.pair
#print axioms RustM4.Reporting.Pass.imported
#print axioms RustM4.Reporting.Pass.anchored
#print axioms RustM4.Reporting.Pass.anchor
#print axioms RustM4.Reporting.Pass.detect
#print axioms RustM4.Reporting.Pass.read
#print axioms RustM4.Reporting.Pass.grace
#print axioms RustM4.Reporting.Pass.expression
#print axioms RustM4.Reporting.Pass.closedLoop
#print axioms RustM4.Reporting.Pass.closed
#print axioms RustM4.Reporting.Pass.targetsLoop
#print axioms RustM4.Reporting.Pass.targets
#print axioms RustM4.Reporting.Pass.step
#print axioms RustM4.Reporting.Pass.detectionLoop
#print axioms RustM4.Reporting.Pass.detection
#print axioms RustM4.Reporting.limits
#print axioms RustM4.Reporting.structure_report
#print axioms RustM4.Reporting.closing
#print axioms RustM4.Reporting.published
#print axioms RustM4.Reporting.limit_written
#print axioms RustM4.Reporting.Forward.accounts
#print axioms RustM4.Reporting.Pass.forwards
#print axioms RustM4.Reporting.Pass.lifting
#print axioms RustM4.Reporting.Pass.slot
#print axioms RustM4.Reporting.Pass.marked
#print axioms RustM4.Reporting.Pass.signature
#print axioms RustM4.Reporting.Pass.clause
#print axioms RustM4.Reporting.Pass.handle
#print axioms RustM4.Reporting.Pass.rewriteLoop
#print axioms RustM4.Reporting.Pass.rewrite
#print axioms RustM4.Reporting.Adds.refl
#print axioms RustM4.Reporting.Adds.trans
#print axioms RustM4.Reporting.Writes.count
#print axioms RustM4.Reporting.Writes.summary
#print axioms RustM4.Reporting.Writes.unsaturated
#print axioms RustM4.Reporting.Forward.Tracks.change
#print axioms RustM4.Reporting.Forward.Tracks.empty
#print axioms RustM4.Reporting.Forward.Tracks.get
#print axioms RustM4.Reporting.Forward.Tracks.store
#print axioms RustM4.Reporting.Forward.one_less
#print axioms RustM4.Reporting.Pass.absentLoop
#print axioms RustM4.Reporting.Pass.unavailable
#print axioms RustM4.Reporting.Pass.refuse
#print axioms RustM4.Reporting.Pass.warnings
#print axioms RustM4.Reporting.Pass.parsed
#print axioms RustM4.Reporting.Pass.charge
#print axioms RustM4.Reporting.Pass.accept
#print axioms RustM4.Reporting.Pass.fetch
#print axioms RustM4.Reporting.Pass.spelling
#print axioms RustM4.Reporting.Pass.hit
#print axioms RustM4.Reporting.Pass.visit
#print axioms RustM4.Reporting.Pass.loaderStep
#print axioms RustM4.Reporting.Pass.loaderLoop
#print axioms RustM4.Reporting.Pass.execute
#print axioms RustM4.Reporting.Pass.load
#print axioms RustM4.Reporting.Forward.ordinaryLoop
#print axioms RustM4.Reporting.Forward.ordinary
#print axioms RustM4.Reporting.Pass.visible
#print axioms RustM4.Reporting.Forward.range
#print axioms RustM4.Reporting.Forward.unshared
#print axioms RustM4.Reporting.Forward.Indexed.census
#print axioms RustM4.Reporting.Forward.Indexed.empty
#print axioms RustM4.Reporting.Forward.Indexed.extend
#print axioms RustM4.Reporting.Forward.Indexed.family
#print axioms RustM4.Reporting.Forward.Indexed.add
#print axioms RustM4.Reporting.Forward.Indexed.direct
#print axioms RustM4.Reporting.Forward.remainingLoop
#print axioms RustM4.Reporting.Forward.remaining
#print axioms RustM4.Reporting.Pass.resolution
#print axioms RustM4.Reporting.Pass.checks
#print axioms RustM4.Reporting.Pass.classified
#print axioms RustM4.Reporting.Forward.refused
#print axioms RustM4.Reporting.Forward.built
#print axioms RustM4.Reporting.Forward.scanned
#print axioms RustM4.Reporting.Pass.denialsLoop
#print axioms RustM4.Reporting.Pass.denials
#print axioms RustM4.Reporting.Pass.rejectedLoop
#print axioms RustM4.Reporting.Pass.rejected
#print axioms RustM4.Reporting.Pass.refusalsLoop
#print axioms RustM4.Reporting.Pass.refusals
#print axioms RustM4.Reporting.Pass.selectionLoop
#print axioms RustM4.Reporting.Pass.selection
#print axioms RustM4.Reporting.Forward.Indexed.shared
#print axioms RustM4.Reporting.acquired
#print axioms RustM4.Reporting.recorded
#print axioms RustM4.Reporting.blocked
#print axioms RustM4.Reporting.history
#print axioms RustM4.Reporting.Forward.supplied
#print axioms RustM4.Reporting.Pass.invalid
#print axioms RustM4.Reporting.Pass.outputsLoop
#print axioms RustM4.Reporting.Pass.outputs
#print axioms RustM4.Reporting.Pass.targetLoop
#print axioms RustM4.Reporting.Pass.providersLoop
#print axioms RustM4.Reporting.Pass.providers
#print axioms RustM4.Reporting.Pass.collisionLoop
#print axioms RustM4.Reporting.Pass.collision
#print axioms RustM4.Reporting.Pass.collidingLoop
#print axioms RustM4.Reporting.Pass.colliding
#print axioms RustM4.Reporting.Pass.collisionsLoop
#print axioms RustM4.Reporting.Pass.collisions
#print axioms RustM4.Reporting.Pass.enteredLoop
#print axioms RustM4.Reporting.Pass.entered
#print axioms RustM4.Reporting.Pass.validate
#print axioms RustM4.Access.Placement.native_roots
#print axioms RustM4.Access.Placement.source_records
#print axioms RustM4.SourceAdmission.retain_tour
#print axioms RustM4.SourceAdmission.network
#print axioms RustM4.SourceAdmission.Wrapper.preflight
#print axioms RustM4.SourceAdmission.Wrapper.decision
#print axioms RustM4.SourceAdmission.coverage
#print axioms RustM4.SourceAdmission.wrapped
#print axioms RustM4.SourceAdmission.no_parents
#print axioms RustM4.SourceAdmission.Stages.duplicate
#print axioms RustM4.SourceAdmission.Stages.verdict
#print axioms RustM4.SourceAdmission.entrance
#print axioms RustM4.Access.Placement.Pass.selected
#print axioms RustM4.HostRules.Data.size
#print axioms RustM4.HostRules.Data.small_decision
#print axioms RustM4.HostRules.data_seen
#print axioms RustM4.HostRules.data_allowance
#print axioms RustM4.HostRules.data_decision
#print axioms RustM4.HostRules.charged_limit
#print axioms RustM4.Access.Placement.Pass.bundle
#print axioms RustM4.Access.Placement.Pass.copied
#print axioms RustM4.Access.Placement.Pass.children
#print axioms RustM4.Access.Placement.Pass.spread
#print axioms RustM4.Access.Placement.Pass.publish
#print axioms RustM4.Access.Placement.Pass.detected
#print axioms RustM4.Access.Placement.Pass.component
#print axioms RustM4.Access.Placement.Pass.classify
#print axioms RustM4.Access.Placement.Pass.solve
#print axioms RustM4.Host.Input.Dotted.Batch.nil
#print axioms RustM4.Host.Input.Dotted.Batch.cons
#print axioms RustM4.Host.Input.Dotted.Batch.single
#print axioms RustM4.Host.Input.Dotted.Batch.append
#print axioms RustM4.Host.Input.Dotted.Batch.flat
#print axioms RustM4.Host.Input.Dotted.Batch.map
#print axioms RustM4.Host.Input.Dotted.inputs
#print axioms RustM4.Host.Input.Dotted.start
#print axioms RustM4.Host.Input.Dotted.word
#print axioms RustM4.Host.Input.Dotted.numbered
#print axioms RustM4.Host.Input.Dotted.read_key
#print axioms RustM4.Host.Input.Dotted.dot
#print axioms RustM4.Host.Input.Dotted.block
#print axioms RustM4.Host.Input.Dotted.literal
#print axioms RustM4.Host.Input.Dotted.rows
#print axioms RustM4.Host.Input.Dotted.alias_item
#print axioms RustM4.Host.Input.Dotted.user
#print axioms RustM4.HostRules.submitted
#print axioms RustM4.HostRules.decisions
#print axioms RustM4.Host.Input.Call.unique
#print axioms RustM4.Host.Input.Calls.unique
#print axioms RustM4.Host.Input.Dotted.unique
#print axioms RustM4.Host.Input.Dotted.entry_unique
#print axioms RustM4.Access.Placement.Pass.analyze
#print axioms RustM4.Sheet.projected_head
#print axioms RustM4.Sheet.prepared_gate
#print axioms RustM4.Sheet.deliver_program
#print axioms RustM4.Sheet.agreement
#print axioms RustM4.Access.admission_frame
#print axioms RustM4.Host.Storage.Addressed.declarations
#print axioms RustM4.Host.Storage.Addressed.arm_inside
#print axioms RustM4.Host.Storage.Addressed.payload_inside
#print axioms RustM4.Host.Storage.Addressed.parent_inside
#print axioms RustM4.HostRules.requests
#print axioms RustM4.Host.Storage.Addressed.algorithm
#print axioms RustM4.Host.Storage.Addressed.edges
#print axioms RustM4.Host.Storage.Addressed.describe
#print axioms RustM4.Host.Storage.Tables.addressed
#print axioms RustM4.Host.Storage.Addressed.row
#print axioms RustM4.Host.Storage.Addressed.subgroup_ok
#print axioms RustM4.Host.Storage.Addressed.patterns
#print axioms RustM4.Host.Storage.Addressed.atom_edges
#print axioms RustM4.Host.Storage.Addressed.source_edges
#print axioms RustM4.Host.Storage.Addressed.terms
#print axioms RustM4.Access.Placement.identity_frame
#print axioms RustM4.SourceImage.PropertyOwners.empty
#print axioms RustM4.SourceImage.PropertyOwners.slot
#print axioms RustM4.SourceImage.PropertyOwners.declare
#print axioms RustM4.SourceImage.PropertyOwners.skip
#print axioms RustM4.SourceImage.PropertyOwners.carry
#print axioms RustM4.SourceImage.PropertyOwners.modify
#print axioms RustM4.SourceImage.PropertyOwners.finish
#print axioms RustM4.SourceImage.PropertyOwners.failed
#print axioms RustM4.Access.Placement.Pass.lifts
#print axioms RustM4.Access.Placement.Pass.completedList
#print axioms RustM4.SourceImage.PropertyOwners.append
#print axioms RustM4.SourceImage.PropertyOwners.load
#print axioms RustM4.SourceImage.PropertyOwners.install
#print axioms RustM4.Access.Placement.Stable.listed
#print axioms RustM4.Access.Placement.member_owner
#print axioms RustM4.Access.Placement.published_fields
#print axioms RustM4.Access.Placement.published_owners
#print axioms RustM4.SourceImage.PropertyOwners.acquired
#print axioms RustM4.SourceImage.PropertyOwners.splice
#print axioms RustM4.SourceImage.PropertyOwners.rowLoop
#print axioms RustM4.SourceImage.PropertyOwners.linkLoop
#print axioms RustM4.SourceImage.PropertyOwners.addPatterns
#print axioms RustM4.SourceImage.PropertyOwners.allPatterns
#print axioms RustM4.SourceImage.PropertyOwners.bodySlots
#print axioms RustM4.SourceImage.PropertyOwners.unpack
#print axioms RustM4.SourceImage.PropertyOwners.addExpression
#print axioms RustM4.SourceImage.PropertyOwners.addRows
#print axioms RustM4.SourceImage.PropertyOwners.single
#print axioms RustM4.ParserRoom.program
#print axioms RustM4.ParserRoom.finite
#print axioms RustM4.ParserRoom.offsets
#print axioms RustM4.ParserRoom.storage
#print axioms RustM4.ParserRoom.arena
#print axioms RustM4.ParserRoom.clean_root
#print axioms RustM4.ParserRoom.measured
#print axioms RustM4.ParserRoom.receipt
#print axioms RustM4.Access.Placement.Pass.ignoreResult
#print axioms RustM4.Access.Placement.Pass.sequence
#print axioms RustM4.Access.Placement.Pass.editing
#print axioms RustM4.Access.Placement.Pass.continuing
#print axioms RustM4.Access.Placement.Pass.uncurryPair
#print axioms RustM4.Access.Placement.Pass.finish
#print axioms RustM4.Access.Placement.Pass.patternVector
#print axioms RustM4.Access.Placement.Pass.rows
#print axioms RustM4.Access.Placement.Pass.node
#print axioms RustM4.Access.Placement.Stable.refl
#print axioms RustM4.Access.Placement.Stable.trans
#print axioms RustM4.Access.Placement.Stable.fixed
#print axioms RustM4.Access.Placement.Stable.edit
#print axioms RustM4.Access.Placement.Pass.prepared
#print axioms RustM4.Access.Placement.resolved
#print axioms RustM4.Access.Placement.checked
#print axioms RustM4.Access.Placement.admitted
#print axioms RustM4.Access.Placement.source
#print axioms RustM4.Access.Placement.Pass.install
#print axioms RustM4.Access.Placement.Pass.earlierRows
#print axioms RustM4.Access.Placement.Pass.putNode
#print axioms RustM4.Access.Placement.Pass.part
#print axioms RustM4.Access.Placement.Pass.build
#print axioms RustM4.Access.Placement.Pass.invoke
#print axioms RustM4.Access.Placement.Pass.forward
#print axioms RustM4.Access.Placement.Pass.rewritten
#print axioms RustM4.Access.Placement.Pass.aliasBody
#print axioms RustM4.Access.Placement.Pass.initialShape
#print axioms RustM4.Access.Placement.Pass.mergeShape
#print axioms RustM4.Access.Placement.Pass.replacePattern
#print axioms RustM4.Access.Placement.Pass.recoverShape
#print axioms RustM4.Access.Placement.Pass.composeShape
#print axioms RustM4.Access.Placement.Pass.completed
#print axioms RustM4.SourceImage.splice
#print axioms RustM4.Lowering.target
#print axioms RustM4.Lowering.assignment
#print axioms RustM4.Support.choose_position
#print axioms RustM4.Loading.pending_offer
#print axioms RustM4.Loading.request
#print axioms RustM4.Reporting.record
#print axioms RustM4.Reporting.display
#print axioms RustM3.integrated_observation

#print axioms RustM2.supply_binding
#print axioms RustM2.invalid_layout
#print axioms RustM2.coordinates
#print axioms RustM2.source_positions
example : RustM3.ByteMap := RustM3.byte_map
#print axioms RustM3.byte_map
#print axioms RustM3.byte_boundary
#print axioms RustM3.interior
#print axioms RustM3.half_open
#print axioms RustM3.adjacency
#print axioms RustM3.Lex.tokenize
#print axioms RustM3.Lex.unique
#print axioms RustM3.Decimal.conversion
#print axioms RustM3.Decimal.equality
#print axioms RustM3.Layout.prepared
#print axioms RustM3.Names.intern
#print axioms RustM3.Recovery.expect
#print axioms RustM3.Recovery.finish
#print axioms RustM3.no_execution
#print axioms RustM3.omitted
#print axioms RustM3.Fragment.prepared
#print axioms RustM3.Fragment.readApplication
#print axioms RustM3.Fragment.admittedCall
#print axioms RustM3.Fragment.preservation
#print axioms RustM3.Fragment.retired_dichotomy
#print axioms RustM3.Fragment.overSourceLimit
#print axioms RustM3.Projection.exact_view
#print axioms RustM3.Projection.sound
#print axioms RustM3.Projection.classification
#print axioms RustM3.source_limit
#print axioms RustM3.accepts_iff
#print axioms RustM3.rejection
#print axioms RustM3.source_parser
#print axioms RustM3.source_complete
#print axioms RustM3.source_acceptance
#print axioms RustM3.source_rejection
#print axioms RustM3.source_refusal
#print axioms RustM3.source_execution
#print axioms RustM3.Grammar.sameOut
#print axioms RustM3.Clauses.authority
#print axioms RustM3.Clauses.production
#print axioms RustM3.Clauses.fromSource
#print axioms RustM3.Location.aligned
#print axioms RustM3.Location.lexical
#print axioms RustM3.Location.source_positions
#print axioms RustM3.Location.exact_location
#print axioms RustM3.Location.at_eof
#print axioms RustM3.Location.partitioned
#print axioms RustM3.Provenance.report_positions
#print axioms RustM3.Depth.preflight
#print axioms RustM3.Driver.capturedCount
#print axioms RustM3.Driver.metaThenDuplicate
#print axioms RustM3.Witness.acceptedList
#print axioms RustM3.Witness.multipliedFirst
#print axioms RustM3.Witness.closerAndRefusal
#print axioms RustM3.Witness.starPair
#print axioms RustM3.Witness.carriagePair
#print axioms RustM3.Witness.explicitZero
#print axioms RustM3.Witness.oneEmptyPattern
#print axioms RustM3.Witness.emptyStringPattern
#print axioms RustM3.Witness.commentedExecution
#print axioms RustM3.Witness.pendingExecution
#print axioms RustM3.run_coverage
#print axioms RustM3.Host.reports
#print axioms RustM3.Host.terminal
#print axioms RustM3.Origin.origins
#print axioms RustM3.Origin.recovered
#print axioms RustM3.Projection.project_total
#print axioms RustM3.Safety.paidRoot
#print axioms RustM3.Safety.enterTotal
#print axioms RustM3.Safety.executionTotal
#print axioms RustM2.Front.front
#print axioms RustM2.Front.refused
#print axioms RustM2.execution
#print axioms RustM2.source_observation
#print axioms RustM2.integrated
#print axioms RustM2.limit_outside
#print axioms RustM2.malformed_source
#print axioms RustM2.admitted_source
#print axioms RustM2.literal_source
#print axioms RustM2.Application.minimum
#print axioms RustM2.Application.once
#print axioms RustM2.Application.early_rejection
#print axioms RustM2.Application.successful
#print axioms RustM2.Application.ordinary_rejection
#print axioms RustM2.Application.failed_spread
#print axioms RustM2.Application.failed_demand
#print axioms RustM2.Locations.reported
#print axioms RustM2.Encoding.overlength
#print axioms RustM2.Encoding.worksheet
#print axioms RustM2.Encoding.spelling_roundtrip
#print axioms RustM2.Encoding.beyond_source
#print axioms RustM2.Encoding.limit_outside

/-! Use the same transitive dependency computation as #print axioms on
every imported declaration in the three local libraries, private proofs
included. Report each named public claim with its source line for the
independent discovery check in Verify.ps1. -/

open Lean in
run_cmd do
  let env ← getEnv
  -- Keep the two incoming-token outcomes even if both the source and
  -- compiled inventories shrink in tandem.
  for claim in [`RustM4.Host.Witness.unmarked,`RustM4.Host.Witness.lost] do
    unless (env.find? claim).any (·.isTheorem) do
      throwError "Missing nonvacuity witness {claim}"
  let mut count : Nat := 0
  let mut audited : Nat := 0
  let mut obligations : Array Name := #[]
  let mut witnesses : NameMap Name := {}
  let mut specifications : Array Name := #[]
  let mut independent : Array Name := #[]
  let mut production : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless [`Proofs,`Relations,`Generated].any (·.isPrefixOf mod) do continue
    for ci in data.constants do
      let n := ci.name
      let axs ← collectAxioms n
      audited := audited + 1
      for ax in axs do
        unless [`propext,`Classical.choice,`Quot.sound].contains ax do
          throwError "Unreviewed axiom {ax} in {n}"
      -- Follow both the actual entry points and the declarative vocabulary,
      -- including relations that are parameterized by a grammar or a tree.
      if isPrivateName n || n.isInternal then continue
      if (`Relations).isPrefixOf mod then specifications := specifications.push n
      -- Audit parameterized definitions in every specification module.
      -- Compiler eliminators are reached from their users. Constructor
      -- premises are reached from the owning inductive.
      if (`Relations.M4).isPrefixOf mod then
        unless env.isProjectionFn n || isAuxRecursor env n || (ci matches .recInfo _) do
          independent := independent.push n
      if (`Generated).isPrefixOf mod && (`katlang_kernel).isPrefixOf n then
        if let .defnInfo _ := ci then production := production.push n
      if ci.type == .sort .zero && (`Relations).isPrefixOf mod then
        obligations := obligations.push n
      if !ci.isTheorem || env.isProjectionFn n then continue
      let some loc ← findDeclarationRanges? n | continue
      if let .const goal _ := ci.type then
        if (`Proofs).isPrefixOf mod then witnesses := witnesses.insert goal n
      if n == ``RustM3.Fragment.retired_dichotomy then
        unless ci.type.isAppOf ``Not && ci.type.appArg!.isConstOf ``RustM2.ExactDomain do
          throwError "Changed counterexample conclusion"
        witnesses := witnesses.insert ``RustM2.ExactDomain n
      count := count + 1
      let names := String.intercalate "," (axs.toList.map Name.toString)
      logInfo m!"Claim {mod} {n} at {loc.selectionRange.pos.line} axioms [{names}]"
  -- Explicit end-to-end goals are visible even during development.
  -- Missing ordinary proof obligations still stop the library build.
  let required : List Name := [
    ``RustM4.Completion.ProductionCoverage,
    ``RustM4.Completion.FragmentAgreement,
    ``RustM4.Completion.SourceProgress,
    ``RustM4.Completion.ParserStorage,
    ``RustM4.Completion.SourceLookup,
    ``RustM4.Completion.SignatureConstruction,
    ``RustM4.Completion.AccessConstruction,
    ``RustM4.Completion.ReportHistory,
    ``RustM4.Completion.SourceVerdict,
    ``RustM4.Completion.HostDecisionBound,
    ``RustM4.HostTree.StructuralAgreement]
  for goal in required do
    unless obligations.contains goal do throwError "Missing completion goal {goal}"
  for goal in obligations do
    if required.contains goal && (witnesses.find? goal).isNone then
      logInfo m!"Open M4 obligation {goal}"
      continue
    let some witness := witnesses.find? goal | throwError "No public theorem for {goal}"
    if goal == ``RustM2.ExactDomain then
      logInfo m!"Historical proposition {goal} refuted by {witness}"
    else
      logInfo m!"Observation {goal} proved by {witness}"
  logInfo m!"Public claims {count}, declarations audited {audited}"

  -- These judgements describe inputs and observations. Every local
  -- dependency must be a relation or data. In particular also inspect
  -- constructor premises of inductive judgements, which are absent from
  -- the type of the inductive declaration itself. ProofInventory checks
  -- the resulting names against the pinned file of generated definitions.
  if independent.isEmpty || production.isEmpty then throwError "Missing M4 audit roots"
  logInfo m!"M4 independent roots {independent.size}, generated roots {production.size}"
  let mut inspect := independent ++ #[
    ``RustM2.Input, ``RustM3.BoundaryAt, ``RustM3.Lex.Document, ``RustM3.Spec,
    ``RustM3.Grammar.language, ``RustM3.Grammar.syntaxRules, ``RustM3.Accepts,
    ``RustM3.Storage.Corresponds, ``RustM3.Storage.History, ``RustM3.Projection.View,
    ``RustM3.Host.Decision, ``RustM3.Clauses.Branch, ``RustM3.Decimal.literal]
  -- Exceptions are measured *heads* on the left of equality at a named
  -- contract. Both the arguments and the full expected side remain under
  -- inspection. An auxiliary function in the same file has no exception.
  let measured : List (Name × List Name) := [
    (`RustM4.Completion.ProductionCoverage, [`katlang_kernel.parser.parse, `katlang_kernel.run]),
    (`RustM4.Completion.FragmentAgreement, [`katlang_kernel.run]),
    (`RustM4.Completion.SourceProgress, [`katlang_kernel.with_modules, `katlang_kernel.deliver]),
    (`RustM4.Completion.ParserStorage, [`katlang_kernel.parser.parse, `katlang_kernel.graph.Graph.empty]),
    (`RustM4.SourceImage.Acquired, [`katlang_kernel.graph.Graph.empty, `katlang_kernel.lower.append, `katlang_kernel.prelude.install, `katlang_kernel.graph.Graph.slot]),
    (`RustM4.SourceImage.Parsed, [`katlang_kernel.parser.parse]),
    (`RustM4.SourceImage.Appended, [`katlang_kernel.lower.append, `katlang_kernel.lower.root]),
    (`RustM4.Completion.SourceLookup, [`katlang_kernel.run, `katlang_kernel.parser.parse, `katlang_kernel.acquire, `katlang_kernel.with_modules, `katlang_kernel.scope.build, `katlang_kernel.scope.Scopes.select]),
    (`RustM4.Completion.SignatureConstruction, [`katlang_kernel.run, `katlang_kernel.parser.parse, `katlang_kernel.acquire, `katlang_kernel.begin, `katlang_kernel.resolve, `katlang_kernel.with_modules]),
    (`RustM4.Completion.Settled, [`katlang_kernel.«structure».queries.Facts.dot, `katlang_kernel.«structure».queries.Facts.resolve, `katlang_kernel.«structure».solve.Changes.new]),
    (`RustM4.Completion.SelectedBody, [`katlang_kernel.materialization.select_clause, `katlang_kernel.admission.joining.submit, `katlang_kernel.admission.joining.Submitted.join, `katlang_kernel.materialization.select_for]),
    (`RustM4.Completion.SavedRows, [`katlang_kernel.with_modules, `katlang_kernel.exposure.rows.Exposure.gate]),
    (`RustM4.Completion.AccessConstruction, [`katlang_kernel.run, `katlang_kernel.exposure.rows.Exposure.gate, `katlang_kernel.with_modules]),
    (`RustM4.Completion.ReportHistory, [`katlang_kernel.analyze, `katlang_kernel.with_modules, `katlang_kernel.materialization.select_clause]),
    (`RustM4.Completion.SourceVerdict, [`katlang_kernel.with_modules, `katlang_kernel.deliver]),
    (`RustM4.Completion.HostDecisionBound, [`katlang_kernel.host.submit]),
    (`RustM4.IntrinsicMiss, [`katlang_kernel.«structure».queries.Facts.miss_route, `katlang_kernel.exposure.collect.reads_fallback]),
    (`RustM4.SourceGuards, [`katlang_kernel.parser.parse, `katlang_kernel.with_modules, `katlang_kernel.deliver]),
    (`RustM4.AdmissionErrors, [`katlang_kernel.admission.translate]),
    (`RustM4.RegisteredLevels, [`katlang_kernel.host.submit_loop]),
    (`RustM4.ParentOrder, [`katlang_kernel.admission.order.parents, `katlang_kernel.admission.provenance.incoming]),
    (`RustM4.ValidatedSubmission, [`katlang_kernel.host.submit]),
    (`RustM4.ComparedSubmission, [`katlang_kernel.host.submit]),
    (`RustM4.HostRoute, [`katlang_kernel.host.submit, `katlang_kernel.admission.provenance.verify, `katlang_kernel.admission.order.declarations]),
    (`RustM4.HostAnswer.mk, [`katlang_kernel.host.submit]),
    (`RustM4.HostAnswer.verdict, [`katlang_kernel.host.submit]),
    (`RustM4.HostResult, [`katlang_kernel.host.submit]),
    (`RustM4.Host.Input.Calls.start, [`katlang_kernel.host.submission]),
    (`RustM4.Host.Input.Call.word, [`katlang_kernel.host.Submission.name]),
    (`RustM4.Host.Input.Call.expression, [`katlang_kernel.host.Submission.expression]),
    (`RustM4.Host.Input.Call.rows, [`katlang_kernel.host.Submission.rows]),
    (`RustM4.Host.Input.Call.patterns, [`katlang_kernel.host.Submission.patterns]),
    (`RustM4.Host.Input.Call.level, [`katlang_kernel.host.Submission.level]),
    (`RustM4.Host.Input.Call.named, [`katlang_kernel.host.Submission.level_with_parameters]),
    (`RustM4.Host.Input.Call.builtin, [`katlang_kernel.host.Submission.builtin]),
    (`RustM4.Host.Input.Call.algorithm, [`katlang_kernel.host.Submission.algorithm]),
    (`RustM4.HostBounds, [`katlang_kernel.host.bounds.valid]),
    (`RustM4.IncomingTokens, [`katlang_kernel.admission.provenance.incoming]),
    (`RustM4.ZeroSupply, [`katlang_kernel.signature.shapes.requires]),
    (`RustM4.HostLiteral, [`katlang_kernel.host.literal]),
    (`RustM4.LiteralRecords, [`katlang_kernel.lower.number]),
    (`RustM4.AdmittedExecution, [`katlang_kernel.run, `katlang_kernel.exposure.rows.Exposure.gate, `katlang_kernel.elaboration.elaborate, `katlang_kernel.evaluation.execute]),
    (`RustM4.SourcedGroups, [`katlang_kernel.parser.parse, `katlang_kernel.graph.Graph.empty, `katlang_kernel.lower.append, `katlang_kernel.lower.root, `katlang_kernel.with_modules, `katlang_kernel.prelude.install, `katlang_kernel.acquire, `katlang_kernel.complete]),
    (`RustM4.StoredRepresentations, [`katlang_kernel.admission.written.Shapes.new, `katlang_kernel.admission.written.Shapes.visit, `katlang_kernel.admission.written.Shapes.node]),
    (`RustM4.SelectionRule, [`katlang_kernel.signature.search.Rule.failure]),
    (`RustM4.LiftingPlans, [`katlang_kernel.signature.seal.Selection.seal]),
    (`RustM4.PhysicalOwners, [`katlang_kernel.exposure.levels.Levels.new, `katlang_kernel.exposure.levels.Levels.depth]),
    (`RustM4.OuterLookup, [`katlang_kernel.scope.build, `katlang_kernel.scope.Scopes.select]),
    (`RustM4.EagerLookup, [`katlang_kernel.scope.build, `katlang_kernel.scope.Scopes.select]),
    (`RustM4.SignatureReads, [`katlang_kernel.scope.build, `katlang_kernel.signature.equations.Selection.references]),
    (`RustM4.ProviderOrder, [`katlang_kernel.scope.build, `katlang_kernel.«structure».Facts.empty, `katlang_kernel.«structure».Facts.extend, `katlang_kernel.«structure».opens.Facts.providers]),
    (`RustM4.GroundedSelection, [`katlang_kernel.signature.rounds.Reading.classify, `katlang_kernel.signature.search.Domain.solve]),
    (`RustM4.LinkDomain, [`katlang_kernel.signature.components.Domain.of]),
    (`RustM4.StructuralBudget, [`katlang_kernel.preflight.check]),
    (`RustM4.StructuralChildren, [`katlang_kernel.preflight.edges.child]),
    (`RustM4.RowOwnership, [`katlang_kernel.scope.Level.rows]),
    (`RustM4.ExposureSetup, [`katlang_kernel.exposure.Flow.new]),
    (`RustM4.AccessReports, [`katlang_kernel.reports.Reports.denials]),
    (`RustM4.Host.Built.start, [`katlang_kernel.host.submission]),
    (`RustM4.Host.Built.name, [`katlang_kernel.host.Submission.name]),
    (`RustM4.Host.Built.expr, [`katlang_kernel.host.Submission.expression]),
    (`RustM4.Host.Built.rows, [`katlang_kernel.host.Submission.rows]),
    (`RustM4.Host.Built.patterns, [`katlang_kernel.host.Submission.patterns]),
    (`RustM4.Host.Built.level, [`katlang_kernel.host.Submission.level]),
    (`RustM4.Host.Built.named, [`katlang_kernel.host.Submission.level_with_parameters]),
    (`RustM4.Host.Built.builtin, [`katlang_kernel.host.Submission.builtin]),
    (`RustM4.Host.Built.algorithm, [`katlang_kernel.host.Submission.algorithm]),
    -- ProductionCoverage reaches this M3 constructor through Case. Measure
    -- its execution call just as in Projected.ran. The program, report,
    -- View, Ran and Live remain inside the independence traversal.
    (`RustM3.Projection.Case.execution, [`katlang_kernel.evaluation.execute]),
    (`RustM2.FragmentPlan.outside, [`katlang_kernel.syntax.project]),
    (`RustM2.FragmentPlan.literal, [`katlang_kernel.syntax.project]),
    (`RustM2.FragmentPlan.call, [`katlang_kernel.syntax.project, `katlang_kernel.elaboration.application]),
    (`RustM2.Projected.diagnosed, [`katlang_kernel.parser.parse, `katlang_kernel.elaboration.refusal]),
    (`RustM2.Projected.large, [`katlang_kernel.parser.parse]),
    (`RustM2.Projected.outside, [`katlang_kernel.parser.parse]),
    (`RustM2.Projected.ran, [`katlang_kernel.parser.parse, `katlang_kernel.evaluation.execute])]
  let dependencies (key : Name) (body : Expr) : Lean.Elab.Command.CommandElabM (Array Name) := do
    -- Lean repeats a recursive constructor's premises in its generated
    -- below constructor. Inspect both, with exactly the same measured
    -- head on the left. Never grant the exception to a helper definition.
    let contract := match key, env.find? key with
      | .str (.str family "below") label, some (.ctorInfo _) =>
        if family == `RustM4.Host.Built || family == `RustM4.Host.Input.Calls then
          Name.str family label
        else key
      | _, _ => key
    let some (_,heads) := measured.find? (fun p => p.1 == contract) | return body.getUsedConstants
    let mut remaining := #[body]
    let mut found : Array Name := #[]
    while !remaining.isEmpty do
      let sub := remaining.back!
      remaining := remaining.pop
      if sub.isAppOfArity ``Eq 3 then
        let actual := sub.appFn!.appArg!
        if let some op := actual.getAppFn.constName? then
          if heads.contains op then
            let expected := sub.appArg!
            remaining := remaining.push sub.appFn!.appFn!.appArg! ++ actual.getAppArgs
            -- The post-identification continuation is also a measured
            -- call. Its arguments and the wrapper are still inspected.
            if key == `RustM4.HostRoute && op == `katlang_kernel.host.submit &&
                expected.isAppOf ``Aeneas.Std.bind &&
                expected.appFn!.appArg!.isAppOf ``katlang_kernel.admission.identified then
              remaining := remaining.push expected.appFn!.appFn! ++
                expected.appFn!.appArg!.getAppArgs
              remaining := remaining.push expected.appArg!
            else
              remaining := remaining.push expected
            logInfo m!"Measured dependency {key} {op}"
            continue
      match sub with
      | .const n _ => found := found.push n
      | .app f x => remaining := (remaining.push f).push x
      | .lam _ t b _ | .forallE _ t b _ => remaining := (remaining.push t).push b
      | .letE _ t v b _ => remaining := ((remaining.push t).push v).push b
      | .mdata _ e | .proj _ _ e => remaining := remaining.push e
      | _ => pure ()
    return found
  let mut localSeen : NameSet := {}
  let mut generation : Nat := 0
  while !inspect.isEmpty do
    let key := inspect.back!
    inspect := inspect.pop
    if localSeen.contains key then continue
    localSeen := localSeen.insert key
    let some idx := env.getModuleIdxFor? key | continue
    let origin := env.header.moduleNames[idx.toNat]!
    if (`Proofs).isPrefixOf origin then throwError "Specification depends on proof module at {key}"
    let model := (`Generated).isPrefixOf origin
    unless model || (`Relations).isPrefixOf origin do continue
    let some info := env.find? key | throwError "Missing specification dependency {key}"
    if model && (info matches .defnInfo _) then
      generation := generation + 1
      logInfo m!"Specification data dependency {key}"
    inspect := inspect ++ (← dependencies key info.type)
    match info with
    | .defnInfo d => inspect := inspect ++ (← dependencies key d.value)
    | .opaqueInfo d => inspect := inspect ++ (← dependencies key d.value)
    | .inductInfo d => inspect := inspect ++ d.ctors.toArray
    | _ => pure ()
  logInfo m!"Specification model definitions {generation}"

  -- Walk computational definitions, types and opaque values separately.
  -- Include every obligation, the generated code and the live admission
  -- and evaluator. This is conservative. For example, the dictionary for
  -- get? also carries the panic-message path of get!. Check the compiler
  -- replacements separately. The proofs do not use native evaluation.
  let mut work := obligations ++ specifications ++ production ++ #[
    ``katlang_kernel.with_modules, ``katlang_kernel.materialization.select_clause,
    ``katlang_kernel.materialization.select_for, ``katlang_kernel.admission.joining.submit,
    ``katlang_kernel.host.submission, ``katlang_kernel.host.submit, ``katlang_kernel.host.literal,
    ``katlang_kernel.host.Submission.level_with_parameters, ``katlang_kernel.host.Submission.algorithm,
    ``katlang_kernel.host.Decision.parent_token, ``katlang_kernel.admission.check_program,
    ``katlang_kernel.lower.append, ``katlang_kernel.scope.build, ``katlang_kernel.structure.settle,
    ``katlang_kernel.signature.complete, ``katlang_kernel.rewrite.apply, ``katlang_kernel.exposure.derive,
    ``KatLang.checkIncomingProgram, ``KatLang.checkAlgorithmAdmission,
    ``KatLang.checkProgramAdmission, ``KatLang.hostTokenViolation?, ``KatLang.sameBlockWiring,
    ``KatLang.declarationDifference?, ``KatLang.selectOwnedDeclaration, ``KatLang.rootRowGate?,
    ``KatLang.missingRootInputsWith, ``KatLang.deriveExposure, ``KatLang.neverPassingReads,
    ``katlang_kernel.parser.parse, ``katlang_kernel.lexer.tokenize,
    ``katlang_kernel.source.byte_offset, ``katlang_kernel.syntax.project,
    ``RustM3.Lex.Document, ``RustM3.Spec, ``RustM3.Total, ``RustM3.Complete,
    ``RustM3.Grammar.language, ``RustM3.Clauses.Branch, ``KatLang.Algorithm.elaborateClauseGroup,
    ``RustM3.Fragment.Preservation, ``RustM3.Fragment.Image, ``RustM3.Fragment.ParsedRoot,
    ``katlang_kernel.run, ``katlang_kernel.source.position,
    ``katlang_kernel.evaluation.enter, ``katlang_kernel.elaboration.elaborate,
    ``RustM2.Input, ``RustM2.Locations.Safe,
    ``RustM2.Encoding.read, ``RustM2.Encoding.Source, ``RustM2.Trace, ``RustM2.Live,
    ``KatLang.withAdmittedProgram, ``KatLang.runResultM, ``RustM2.countedRoot,
    ``katlang_kernel.binder.Layout.new, ``katlang_kernel.binder.Layout.minimum,
    ``katlang_kernel.binder.Layout.accepts, ``katlang_kernel.binder.Layout.allocate,
    ``katlang_kernel.binder.plan_level, ``katlang_kernel.binder.Plan.source,
    ``RustBinder.classify, ``RustBinder.signatureKind, ``RustBinder.interpret,
    ``RustBinder.observe, ``RustBinder.withSources,
    ``KatLang.NeedPattern.ofParameter, ``KatLang.needClauseHead,
    ``KatLang.CallableSignature.acceptsItemCount, ``KatLang.needCardinalityGate,
    ``KatLang.needLevelSources, ``RustBinder.Located, ``RustBinder.Ordered,
    ``RustBinder.Decides, ``RustBinder.Validation, ``KatLang.ParameterPattern.minimumSuppliedSlots]
  let reviewed := [`Nat.add, `Nat.sub, `Nat.pred, `Nat.decLt, `Nat.decLe, `Nat.ble, `Nat.decEq,
    `Nat.beq, `Nat.div, `Nat.mod, `Nat.modCore, `Nat.pow, `Nat.mul, `Nat.shiftRight, `Nat.land,
    `UInt32.ofBitVec, `UInt32.toNat, `UInt32.toBitVec, `Char.ofNatAux, `String.ofList,
    `UInt8.ofNat, `UInt8.ofBitVec, `ByteArray.emptyWithCapacity, `Array.emptyWithCapacity,
    `Array.mk, `ByteArray.mk, `ByteArray.push, `Array.push, `Array.toList, `String.ofByteArray,
    `String.Internal.append, `panicCore, `System.Platform.getNumBits,
    `Int.negSucc, `Int.ofNat, `Int.decLt, `Int.add, `Int.sub, `Int.neg, `Int.decNonneg,
    `Int.decLe, `Int.decEq, `Int.mul, `Int.tmod, `Int.tdiv, `Int.emod, `Int.natAbs,
    `Nat.shiftLeft, `Nat.lor, `Array.set, `Array.get!Internal, `Array.getInternal, `Array.size,
    `ByteArray.size, `ByteArray.get, `ByteArray.compare, `ByteArray.data, `ByteArray.decidableLT,
    `String.append, `String.push, `String.compare, `String.decidableLT, `String.decEq,
    `String.toByteArray, `String.utf8ByteSize, `String.Internal.length, `String.Internal.foldl,
    `String.Internal.isEmpty, `String.Internal.pushn, `UInt8.decEq, `UInt8.toBitVec, `UInt8.decLt,
    `UInt8.toNat, `UInt8.toUInt32, `UInt8.land, `UInt32.decEq, `UInt32.decLe, `UInt32.decLt,
    `UInt32.ofNatLT, `UInt32.ofNat, `UInt32.shiftLeft, `UInt32.mod, `UInt32.lor,
    -- The canonical exposure keys compare a name's first byte. Both have an ordinary
    -- Lean body, which is what every proof reads.
    `String.getUTF8Byte, `String.Slice.Pattern.Internal.memcmpStr]
  -- Pinned Aeneas uses irreducible_def for the width and bound of each used scalar.
  -- Follow their equality wrappers, including the opaque values themselves.
  let mut wrappers : NameSet := {}
  for key in [``Aeneas.Std.UScalar.max, ``Aeneas.Std.Usize.max, ``Aeneas.Std.Usize.numBits,
              ``Aeneas.Std.U8.max, ``Aeneas.Std.U8.numBits,
              ``Aeneas.Std.U16.max, ``Aeneas.Std.U16.numBits,
              ``Aeneas.Std.U32.max, ``Aeneas.Std.U32.numBits,
              ``Aeneas.Std.U128.max, ``Aeneas.Std.U128.numBits] do
    let some (.defnInfo d) := env.find? key | throwError "Missing scalar constant {key}"
    for dep in d.value.getUsedConstants do
      if dep.eraseMacroScopes == `Aeneas.Std.wrapped then
        wrappers := wrappers.insert dep
        logInfo m!"Reviewed scalar {key} via {dep}"
  let mut seen : NameSet := {}
  let mut stepCount : Nat := 0
  while !work.isEmpty do
    let decl := work.back!
    work := work.pop
    if seen.contains decl then continue
    seen := seen.insert decl
    let some info := env.find? decl | throwError "Unresolved {decl}"
    work := work ++ info.type.getUsedConstants
    if let some origin := Compiler.getImplementedBy? env decl then
      let ctor := decl.toString.endsWith ".ctorIdx" && origin == decl ++ `_impl
      unless ctor || [(`Nat.repr, `Nat.reprFast), (`Array.modifyM, `Array.modifyMUnsafe),
          (`List.attachWith, `List.attachWithImpl), (`Lean.Name.str, `Lean.Name.str._override),
          (`Lean.Name.anonymous, `Lean.Name.anonymous._override)].contains
          (decl, privateToUserName origin) do
        throwError "Unreviewed implementation of {decl} by {origin}"
    if isExtern env decl && !reviewed.contains decl then throwError "Unreviewed extern {decl}"
    if info.isUnsafe then throwError "Unsafe definition {decl}"
    match info with
    | .defnInfo d =>
      stepCount := stepCount + 1
      work := work ++ d.value.getUsedConstants
    | .opaqueInfo d =>
      work := work ++ d.value.getUsedConstants
      unless wrappers.contains decl || [`System.Platform.getNumBits, `String.Internal.append,
          `String.Internal.length, `String.Internal.foldl, `String.Internal.isEmpty,
          `String.Internal.pushn, `Std.Format.be].contains (privateToUserName decl) do
        throwError "Unreviewed opaque definition {decl}"
      logInfo m!"Reviewed opaque declaration {decl}"
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains decl do
        throwError "Unreviewed axiom {decl}"
    | _ => pure ()
  logInfo m!"Definition bodies visited {stepCount}"
